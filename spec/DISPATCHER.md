# Proof-carrying dispatcher

The dispatcher is the only executable entry into the closed catalog. A request
can execute only by carrying the proof instance its operation requires; there
is no constructor that accepts a raw script, and local editing has no
executable state at all.

## Required instance

A local `Operation` supplies its result, outcome goal, frame and database
recovery proofs. These alone cannot authorize dispatch. The
[literate dispatcher](Muninn/Dispatcher.lagda.md) fixes a registry and
constructs raw paths from its actual scripts before applying any service
obligations. Availability determines whether an invocation must finish or
can be interrupted at a committed prefix. Idle ticks preserve storage.

Every admitted system must supply `Certified.account` for all raw paths,
an independent [source binding](Muninn/SourceInventory.lagda.md) and a
correspondence between observed replies and completed scripts. The
[service proof](Muninn/Service.lagda.md) then derives the eight
[application guarantees](Muninn/Purpose.lagda.md). A release additionally
needs populated witnesses on the same machine. Type checking these
implications alone does not certify a particular system or release.

`OperationOf` maps every request constructor to the instance family its intent
requires. User requests require an instance over the canonical intent's input
family; background jobs over their job input; control events over their event
input.

## Total coverage and exclusions

`OperationRequest` covers every executable request constructor: user,
background and control. Local editing is explicitly not an operation — its
effectful Save, Check, Start and Refresh actions use their shared public
intents — and `localUiCannotExecute` proves it has no executable state.

`executesRegistered` proves that every executable state carries both its
registration and its full proof instance; nothing else is constructible.
`Contract` exposes the accepted operation's script, preservation, convergence,
termination and registration-retention laws.

## Coverage gates

Catalog and coverage consistency are enforced mechanically by the
`check_mcp_catalog.py`, `check_cli_catalog.py` and `check_daemon_catalog.py`
gates plus their negative tests (#48, #49, #50). The dispatcher requires the
instances those gates bind; matching names alone is not refinement. Rust
record/effect correspondence remains #52, crash injection #53, and the final
coverage audit #54.

## Search and continuation

[Admission](Muninn/Admission.lagda.md) schedules each offered batch in
transport order. A busy reply carries a retry delay. An accepted search
with no published index receives an indexing reply with its ticket.
[Service](Muninn/Service.lagda.md) retains its original input and requires
a result after publication. Both replies require a live, completed
operation. A read interrupted before delivery cannot satisfy this check
merely by leaving the database unchanged.

The [capacity proof](Muninn/Capacity.lagda.md) identifies impossible
workloads. [Local release evaluation](Muninn.lagda.md#local-release-evaluation)
fixes the reference inventory, ranking, pool and resource targets before
checking a candidate. The aggregate still requires a witness for the
specific registry and driver.
