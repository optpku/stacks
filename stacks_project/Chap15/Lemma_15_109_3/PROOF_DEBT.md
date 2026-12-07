# API Rationale: Lemma 15.109.3

| Recalled API | Design reason |
|---|---|
| `RingHom.IsIdempotentLocalization.existsQuotientComplement` | Local idempotent-localization data on finitely many basic opens produce one existential global quotient complement. |
| `RingHom.IsIdempotentLocalization` | The map-level predicate is the canonical owner for localization at an idempotent, independent of a chosen idempotent presentation. |
| `RingHom.isIdempotentLocalization_iff` | The characterization translates the predicate to the explicit algebraic condition used in proofs. |

The global complement is existential because it is not canonical.  The map predicate and its
characterization remain reusable outside the descent theorem, avoiding a chapter-specific structure
for the finite cover.
