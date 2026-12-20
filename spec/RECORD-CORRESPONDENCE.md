# Record and effect correspondence

[The manifest](RECORD-CORRESPONDENCE.json) links each constructor of
`OwnedState.Body` to its representation. A write belongs to exactly one
physical target. The reverse list for each category must contain precisely
those source locations, including writes that clear a family during removal.

The old moving-base tables were dropped by
[the checkout migration](../migrations/repo/checkout_file_versions.sql).
[CheckoutProjection](Muninn/CheckoutProjection.lagda.md) explains the
derived base and overlay, the migration rules for retired checkouts and
the distinct Git observation required to reconstruct a logical entry.
A membership is a reference to an immutable version. It cannot establish
an ignored-path decision on its own.

Run `python3 scripts/check_record_correspondence.py` from the repository root.
It compares the formal categories with literal insert, update and delete
targets in Rust source strings. It checks the known schema templates,
table constructors, reverse lists and selected migration predicates for
checkout resolution, slot release, vector invalidation and the
[public mutation receipts](../migrations/public/mutation_receipts.sql). Unknown source
locations, stale entries and mismatched targets fail verification.

The checker does not parse arbitrary generated SQL, infer cascade effects,
or establish transaction ordering. A declared site can belong to a library
helper without a production caller. The [audit](AUDIT.md) distinguishes
these from exercised runtime paths.
