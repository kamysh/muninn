"""Linux diagnostic workload. Run only through test-persistence.sh."""

import os
import json
import subprocess as sp
import time
import threading
import uuid
import shutil
import re
import tempfile
from pathlib import Path
from search_quality import Quality

cfg = json.loads(Path(os.environ["MUNINN_PERSISTENCE_TEST_CONFIG"]).read_text())
if not __debug__:
    raise RuntimeError("fixture assertions required")
assert (cfg["host"], cfg["port"], cfg["database"], cfg["user"]) == (
    "127.0.0.1",
    5451,
    "muninn_persistence_test",
    "muninn_persistence_test",
)
data = Path(cfg["fixture_root"])
out = Path(
    tempfile.mkdtemp(prefix="muninn-measure-", dir=os.environ["MUNINN_REPORT_DIR"])
)
print(out, flush=True)
bin = Path(__file__).resolve().parents[1] / "target/release"
ledger = out / "observations.jsonl"


def record(**event):
    with ledger.open("a") as stream:
        print(json.dumps(event), file=stream)


env = os.environ.copy()
# Only the guarded fixture credentials are visible at this path.
home = data / "home"
home.mkdir()
shutil.copyfile(Path.home() / ".pgpass", home / ".pgpass")
(home / ".pgpass").chmod(0o600)
env.update(
    HOME=str(home),
    HF_HOME=str(Path.home() / ".cache/huggingface"),
    HF_HUB_CACHE=str(Path.home() / ".cache/huggingface/hub"),
)
env.update(
    RUST_LOG="info",
    HF_HUB_OFFLINE="1",
    GIT_CONFIG_GLOBAL="/dev/null",
    GIT_CONFIG_NOSYSTEM="1",
    GIT_TERMINAL_PROMPT="0",
)
for k in [
    "PGHOST",
    "PGPORT",
    "PGDATABASE",
    "PGUSER",
    "PGPASSWORD",
    "PGSERVICE",
    "PGPASSFILE",
    "DATABASE_URL",
    "TEST_DATABASE_URL",
]:
    env.pop(k, None)
procs = []
stage = "setup"
end = threading.Event()


def sample():
    with open(out / "memory.tsv", "w") as f:
        while not end.is_set():
            group = watch = 0
            phase = stage
            for proc in procs[:]:
                if proc.poll() is not None:
                    continue
                try:
                    r = Path("/proc") / str(proc.pid)
                    stats = {}
                    for p in ("status", "smaps_rollup"):
                        for line in (r / p).read_text().splitlines():
                            if line.startswith(("Pss:", "VmRSS:", "VmHWM:")):
                                stats[line.split(":")[0]] = int(line.split()[1])
                    group += stats["Pss"]
                    if Path(proc.args[0]).name == "muninn-index":
                        watch += stats["Pss"]
                    print(
                        time.monotonic(),
                        phase,
                        proc.pid,
                        Path(proc.args[0]).name,
                        stats["Pss"],
                        stats["VmRSS"],
                        stats["VmHWM"],
                        file=f,
                        flush=True,
                    )
                except (OSError, KeyError):
                    pass
            if (
                group
                and phase == stage
                and phase in ("rebuilding", "settled", "serving", "incremental")
            ):
                record(event="memory", watcher_kib=watch, group_kib=group, load=phase)
            end.wait(0.1)


sampler = threading.Thread(target=sample, daemon=True)
sampler.start()
calls = 0


def run(*cmd, input=None, work=None):
    global calls
    calls += 1
    log = out / f"run-{calls}"
    with open(str(log) + ".err", "w") as f:
        p = sp.Popen(
            [str(x) for x in cmd],
            text=True,
            env=env,
            cwd=work,
            stdin=sp.PIPE,
            stdout=sp.PIPE,
            stderr=f,
        )
        if str(cmd[0]).startswith(str(bin)):
            procs.append(p)
        output = p.communicate(input)[0]
    log.write_text(output)
    Path(str(log) + ".exit").write_text(str(p.returncode))
    if p.returncode:
        raise RuntimeError(cmd[0], log, p.returncode, output[-480:])
    return output


def sql(s):
    return run(
        "psql",
        "-XAtw",
        "-v",
        "ON_ERROR_STOP=1",
        "-h",
        "127.0.0.1",
        "-p",
        "5451",
        "-U",
        cfg["user"],
        "-d",
        cfg["database"],
        "-c",
        s,
    ).strip()


assert sql("select run_id from public.muninn_persistence_test_run") == cfg["run_id"]
main = data / "main"
linked = data / "linked"
main.mkdir()


def git(*args):
    run("git", *args, work=main)


def generate(root, i, delta=0):
    path = root / f"g{i // 100}" / f"item{i}.rs"
    path.parent.mkdir(exist_ok=True)
    prefix = f"renew{delta}x" if delta else "orbit"
    path.write_text(
        "".join(
            f"pub fn {prefix}{'scopeprobe' if i in (202, 204) and j == 0 else str(i) + 'code' + str(j)}() -> usize {{ {i * 10 + j} }}\n"
            for j in range(10)
        )
    )


def cli(cmd, arg=None):
    args = [bin / "muninn", cmd, main, "--json"]
    if arg is not None:
        args += ["--input", "-"]
    d = json.loads(run(*args, input=json.dumps(arg) if arg else None))
    if not d.get("ok"):
        raise ValueError(str(d)[:300])
    return d["data"]


def background(name):
    p = sp.Popen(
        [str(bin / name)],
        env=env,
        cwd=main,
        stdin=sp.PIPE,
        stdout=sp.PIPE
        if name.endswith("mcp")
        else open(out / (name + stage + ".out"), "w"),
        stderr=open(out / (name + stage + ".err"), "w"),
        text=True,
    )
    procs.append(p)
    return p


def status(*a):
    print(*a, flush=True)


def totals():
    return sql(
        f"select count(distinct file_version),count(*),count(embedding) from {schema}.chunks"
    )


def wait_total(expected, timeout):
    start = time.monotonic()
    while True:
        observed = totals()
        if observed != expected:
            status("coverage", round(time.monotonic() - start, 1), observed)
        if observed == expected:
            return
        if time.monotonic() - start > timeout:
            raise RuntimeError("coverage", observed, expected)
        time.sleep(3)


def stop(p):
    if p.poll() is None:
        p.terminate()
        try:
            p.wait(10)
        except sp.TimeoutExpired:
            p.kill()
            p.wait()
    print("exit", p.pid, p.returncode)


def request(method, params, num=None):
    msg = {"jsonrpc": "2.0", "method": method, "params": params}
    if num is not None:
        msg["id"] = num
    mcp.stdin.write(json.dumps(msg) + "\n")
    mcp.stdin.flush()
    if num is None:
        return
    line = mcp.stdout.readline()
    received = time.monotonic_ns()
    with (out / "wire.jsonl").open("a") as f:
        f.write(line)
    res = json.loads(line)
    if res.get("id") != num:
        raise RuntimeError("response ID mismatch")
    if "error" in res:
        raise ValueError(res["error"])
    return res["result"], received


serial = 10


def query(mode, path, i, cold=False):
    global serial
    serial += 1
    ticket = str(uuid.uuid4())
    args = dict(repo=str(path), operation_id=ticket)
    name = {
        "words": "fulltext",
        "exact": "semantic",
        "approximate": "semantic",
        "notes": "knowledge",
    }.get(mode, mode)
    q = (
        "absentphrase"
        if i % 20 == 19
        else f"nextcode{i % 5}"
        if i % 20 == 18
        else f"orbit{100 + i}code{i % 10}"
        if i % 20
        else "orbitscopeprobe"
    )
    if mode == "structural":
        args.update(symbol=q, relation="definition")
    else:
        args.update(query=q, limit=10)
        if name == "semantic":
            args["exact"] = mode == "exact"
    start = time.monotonic_ns()
    res, finish = request(
        "tools/call", dict(name="search_" + name, arguments=args), serial
    )
    content = res["content"][0]["text"]
    if res.get("isError"):
        raise ValueError(content[:300])
    d = json.loads(content)
    if "status" in d:
        raise ValueError(mode, d["status"])
    # The clock starts outside the server. Use its monotonic save duration
    # to place the admission within the observed repair interval.
    while line := admissions.readline():
        if ticket in line and "search admitted" in line:
            elapsed = int(
                re.search(r"save_ns=(\d+)", re.sub(r"\x1b\[[0-9;]*m", "", line)).group(
                    1
                )
            )
            break
    else:
        raise RuntimeError("No admission event for " + ticket)
    record(
        event="search",
        id=ticket,
        mode=mode,
        checkout=path.name,
        cold=cold,
        decision="accepted",
        arrival_ns=start,
        admitted_ns=start + elapsed,
        reply_ns=finish,
    )
    cost = (finish - start) / 1e6
    with (out / "samples.tsv").open("a") as f:
        print(stage, path.name, mode, i, cost, file=f)
    return cost, d


modes = ["words", "exact", "approximate", "hybrid", "structural", "notes"]


def sweep(count):
    quality = Quality()
    for path in (main, linked):
        for i in range(count):
            for mode in modes:
                _, d = query(mode, path, i)
                if mode == "hybrid":
                    quality.hybrid(i, d["results"], files)
                if mode in ("exact", "approximate"):
                    coverage = d["coverage"]
                    assert coverage["complete"] and coverage["total"] == files * 10
                    assert coverage["exact"] == (mode == "exact")
                    assert len(d["results"]) <= coverage["candidate_count"] <= coverage["usable"]
                    hits = [(v["file_path"], v["start_line"]) for v in d["results"]]
                    if mode == "exact":
                        assert coverage["candidate_count"] == coverage["usable"]
                        reference = hits
                    else:
                        quality.semantic(reference, hits)
    report = quality.report()
    (out / "stationary-quality.json").write_text(json.dumps(report, indent=2))
    if not report["recall_pass"]:
        raise ValueError("stationary mean recall@10 below 95% or unmeasured", report)


try:
    files = int(os.environ.get("FILES", "10000"))
    if files < 210:
        raise ValueError("need at least 210 files")
    git("init", "-b", "main")
    for i in range(files):
        generate(main, i)
    git("add", ".")
    git(
        "-c",
        "user.name=Fixture",
        "-c",
        "user.email=fixture@example.invalid",
        "commit",
        "-m",
        "baseline",
    )
    git("worktree", "add", "-b", "linked", linked)
    status("generated", files)
    run(
        bin / "muninn",
        "init",
        "database.host=127.0.0.1",
        "database.port=5451",
        "database.dbname=" + cfg["database"],
        "database.user=" + cfg["user"],
        "embeddings.backend=local",
    )
    policy = cli("preflight")["policy"]
    policy["embeddings"].update(backend="local", model=None)
    cli("add", dict(api_version=1, policy=policy))
    ready = cli("preflight")
    schema = "repo_" + uuid.UUID(ready["family_id"]).hex
    stage = "rebuilding"
    t = time.monotonic()
    cli(
        "start",
        dict(
            api_version=1,
            expected_family_id=ready["family_id"],
            expected_revision=ready["revision"],
        ),
    )
    status("first publication seconds", time.monotonic() - t, totals())
    watcher = background("muninn-index")
    wait_total(f"{files}|{files * 10}|{files * 10}", max(150, files * 2))
    status("complete seconds", time.monotonic() - t, totals())
    inventories = sql(f"""select count(distinct m.version),count(*),count(c.embedding)
    from {schema}.checkout_file_versions m
    join {schema}.chunks c on m.version=c.file_version group by m.checkout""").splitlines()
    assert inventories == [f"{files}|{files * 10}|{files * 10}"] * 2, inventories
    base_count, base_passages, base_ready = map(int, inventories[0].split("|"))
    assert sql(f"select count(*) from {schema}.vector_revision") != "0"
    record(
        event="baseline",
        files=base_count,
        passages=base_passages,
        ready=base_ready,
        linked_files=int(inventories[1].split("|")[0]),
    )
    stage = "settling"
    time.sleep(60)
    stage = "settled"
    time.sleep(2)
    assert watcher.poll() is None
    stage = "serving"
    mcp = background("muninn-mcp")
    admissions = (out / "muninn-mcpserving.err").open()
    request(
        "initialize",
        dict(
            protocolVersion="2025-11-25",
            capabilities={},
            clientInfo=dict(name="benchmark", version="1"),
        ),
        1,
    )
    request("notifications/initialized", {})
    status("cold ms", query("approximate", main, 0, True)[0])
    samples = int(os.environ.get("SAMPLES", "100"))
    sweep(samples)
    status("warm complete")
    next_mode = 0
    for cycle in range(1, 1 + int(os.environ.get("DELTAS", "1"))):
        stage = "incremental"
        for i in range(100):
            generate(linked, i, cycle)
        deadline = time.monotonic() + 360
        while True:
            state = totals()
            count = int(
                sql(
                    f"select count(*) from {schema}.chunks where content like '%renew{cycle}x%'"
                )
            )
            if count == 1000:
                break
            if time.monotonic() > deadline:
                raise RuntimeError("delta not published", state)
            time.sleep(0.1)
        start = time.monotonic_ns()

        def debt():
            return int(
                sql(
                    f"select count(*) from {schema}.chunks where content like '%renew{cycle}x%' and embedding is null"
                )
            )

        missing = debt()
        status("published", cycle, "pending", missing)
        i = 0
        while debt():
            if time.monotonic() > deadline:
                raise RuntimeError("recovery stalled")
            mode = modes[(next_mode // 2) % len(modes)]
            query(mode, (main, linked)[next_mode % 2], (next_mode // 12) % 100)
            next_mode += 1
            i += 1
        finish = time.monotonic_ns()
        record(
            event="repair", start_ns=start, end_ns=finish, missing=missing, remaining=0
        )
        status("delta", cycle, "calls", i, "recovered", totals())
    stop(watcher)
    stage = "missed"
    old = linked / "g0" / "item0.rs"
    old.rename(old.with_name("moved.rs"))
    watcher = background("muninn-index")
    begin = time.monotonic()
    while True:
        if (
            sql(
                f"select count(*) from {schema}.chunks where file_path like '%moved.rs'"
            )
            == "10"
        ):
            break
        if time.monotonic() - begin > 360:
            raise RuntimeError("missed rename")
        time.sleep(1)
    status("rename recovered seconds", time.monotonic() - begin)

finally:
    end.set()
    sampler.join()
    for p in procs:
        if p.poll() is None:
            stop(p)

record(event="finished", offered=serial - 10)
