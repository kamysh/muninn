"""Quality accounting for the stationary generated corpus in measure-search."""

from dataclasses import asdict, dataclass


@dataclass
class Quality:
    scored: int = 0
    empty: int = 0
    units: int = 0
    judged: int = 0
    successes: int = 0

    def semantic(self, reference, actual):
        # The generator emits one distinct declaration per source line.
        if len(reference) > 10 or len(actual) > len(reference):
            raise ValueError("invalid semantic page size")
        if len(set(actual)) != len(actual) or len(set(reference)) != len(reference):
            raise ValueError("duplicate semantic identity")
        if not reference:
            self.empty += 1
            return
        if not actual:
            raise ValueError("missing semantic page")
        self.scored += 1
        self.units += 2520 * len(set(reference).intersection(actual)) // len(reference)

    def hybrid(self, i, results, files):
        # Independent labels from generate(), before any edit. No positive
        # judgment for absent phrases or a function outside the fixture.
        if i % 20 in (18, 19) or (i % 20 and 100 + i >= files):
            return
        names = {f"orbit{100+i}code{i%10}"} if i % 20 else {"orbitscopeprobe"}
        self.judged += 1
        self.successes += int(any(
            f"fn {name}(" in row["content"] for name in names for row in results[:10]
        ))

    def report(self):
        return dict(asdict(self), recall_pass=bool(self.scored)
                    and 100 * self.units >= 95 * 2520 * self.scored)
