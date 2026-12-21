# Eligible text and semantic retrieval

Retrieval uses the actual selected checkout, current stored policy and repository
embedding profile. A result must identify a stored chunk with the same version
as the selected visible file. Retained records from another checkout or older
view are not eligible merely because they remain in the database.

The catalog keeps search content opaque; the retrieval boundary binds the query
text, the requested page limit (at most the existing maximum of 1000) and the
exact/approximate precision flag for the selected checkout. Binding an actual
request to these inputs is adapter evidence, not a parsed request inside the
dispatcher.

## Complete candidates and coverage

`RetrievalCorpus.Inventory` enumerates every actual eligible chunk/path identity
exactly once. Its completeness obligation quantifies over `CodeHit`, which
requires a real chunk lookup and current file-map evidence from the selected
visible view. An adapter cannot substitute an already truncated SQL result as
this inventory.

Semantic readiness requires an actual completed vector association for that
chunk, text and full current profile. Stored vector rows carry uninterpreted
payloads; the adapter supplies the typed decode together with a consistency
obligation that prevents two stored rows for one chunk/text from decoding to
conflicting states. The exact payload-byte correspondence remains #52 evidence.
A compatible vector cached elsewhere is not coverage until the association is
published. Usable coordinates retain the existing positive-dimension,
exact-length, finite and nonzero requirements. A stored usable vector cannot be
hidden by scan order or another row; a missing association cannot be presented
as usable.

The logical coverage report includes every eligible identity. The response uses
a fixed-size summary: total, usable, pending and waiting counts plus a complete
flag, all tied to that inventory. It does not return an unbounded list of chunk
diagnostics. A general law proves that a complete summary cannot hide an
unfinished member. Text matching has no vector premise.

## Word matching

The independent `RetrievalText.Engine` represents the actual versioned
PostgreSQL English dictionary and `ts_rank` environment. It is fixed outside
the execution handler. Matching requires a nonempty normalized query and every
remaining query word in the normalized document. Search is not substring
matching. A query containing only discarded words cannot produce a match.

`Fulltext.Candidate` also requires a stored posting for the exact chunk text,
read from the actual posting row. The complete full-text universe requires
every eligible chunk's posting and every matching chunk's measured rank. A
non-finite rank cannot silently remove an otherwise matching chunk. Ranks must
equal the actual provider result; neither handlers nor result adapters may
choose replacement scores.

The Agda model does not reproduce PostgreSQL's English dictionaries or parser.
The existing #52 source-adapter obligation must bind `Engine` to actual query
and document analysis and rank observations, including dictionary version.
Until the closed dispatcher and that correspondence are complete, the type
alone does not establish that Rust uses the real provider.

## Storage precision and numerical scores

`RetrievalNumerics.Binary32` describes sign, finite exponent and fraction bits.
`Stored32` requires that the logical coordinates are the exact binary64 widening
of those stored values, including subnormals and signed zero. A merely finite
binary64 vector is insufficient evidence of a valid storage representation.
Query vectors use the same representation and the actual repository profile.

Use the [pgvector distance contract](Muninn/RetrievalNumerics.lagda.md).
Calculate one minus the native cosine distance. Only positive, finite
scores up to one are matches. Keep the double precision score through
ordering. Ties use immutable chunk identity followed by the path's
character order. Compare against the same database operator and snapshot.

## Exact and approximate lookup

Exact mode examines the complete matching eligible universe of stored vectors.
It cannot omit a nearer match, must fill available page space, and must avoid
duplicate identities. Exactness refers to stored coordinates and the stated
score calculation; it does not restore precision lost before storage or
guarantee that embedding meaning agrees with a person's intent.

An omitted or false `exact` flag permits approximate semantic search.
The [saved input](Muninn/CatalogInputs.lagda.md) also fixes the page limit,
which defaults to ten. An approximate page is the prefix of its observed
candidate stream. Every candidate must be eligible and ordered by the
same score and tie rules as exact search. If there are matches, an empty
pool requires further work. An exhaustive plan remains valid.

Coverage concerns the entire visible inventory. The number of examined
candidates may be smaller than the number of usable vectors. They measure
different things. Never divide recall by the size of the returned page.

[Workload quality](Muninn/SearchQuality.lagda.md) gives each nonempty
semantic reference the same weight. The release threshold is 95% mean
recall@10. Compute the exact top ten at the same read snapshot. A short
reference reduces the denominator for that query. A short answer does
not. Measure hybrid success@10 against independent judgments and publish
both breakdowns by repository size and filter selectivity.

Hybrid search combines ranked vector and lexical candidate streams. The
two streams can be shorter than their complete rankings. Keep every
retrieved contribution, apply the vendor discount and file cap, and
then take the requested page. See [the application contract](Muninn/Purpose.lagda.md).

`RetrievalSelection` supplies executable ordering and page construction, with
general membership and size laws. A successful response additionally requires
the explicit `Top` outcome certificate over its proper universe. The present
slice does not claim a general theorem deriving every `Top` field from sorting;
the final operation assembler must supply those obligations rather than accept
a raw list or weaken the goal.

Both modes obey the requested page size and the existing maximum of 1000.
There is no tier filter in eligible matching. Exact completeness and filling
apply to every matching candidate, including vendor code; the vacuous
`Tier2Reachable : Tier → unit` declaration is removed.

## Remaining existing work

The application contract defines default hybrid fusion, vendor weighting
and per-file diversity. Binding the actual runtime result to it remains #40. Pagination
and saved view lifetimes remain #41. The closed proof-requiring dispatcher,
provider correspondence and implementation harness remain #51–#54. This slice
changes only the authoritative Agda specification and documentation, with no
Rust, SQL, provider, live database, installation or deployment changes.
