# API Rationale: Lemma 15.113.2

| Recalled API | Design reason |
|---|---|
| `integralClosure.Ramification.ramificationIdx_eq_ramificationIdxIn` | This bridge identifies the ideal-theoretic ramification index with the tower-relative invariant used in global formulas. |
| `integralClosure.Ramification.inertiaDeg_eq_inertiaDegIn` | The analogous residue-degree bridge keeps the numerical theorem independent of the chosen presentation of the residue extension. |
| `integralClosure.Ramification.one_le_ramificationIdxIn` | Positivity of the ramification index is exposed atomically for divisibility and arithmetic arguments. |
| `integralClosure.Ramification.one_le_inertiaDegIn` | Positivity of the inertia degree is a separate atomic fact because callers often need it without the full fundamental identity. |
| `integralClosure.Ramification.fundamentalIdentity` | The fundamental identity packages the degree as ramification index times inertia degree under the canonical local hypotheses. |

The two comparison lemmas normalize notation, the two positivity lemmas support arithmetic reuse,
and the final theorem records the numerical structure.  No local enumeration of primes or ad hoc
choice of residue-field equivalence enters the public API.
