# API Rationale: Lemma 15.111.8

| Recalled API | Design reason |
|---|---|
| `typed specialization of Algebra.IsInvariant.exists_smul_of_under_eq` | The source check orients the generic transitivity result so one prime is explicitly the translate of the other. |
| `Algebra.IsInvariant.exists_smul_of_under_eq` | The invariant-extension theorem existentially supplies a group element between primes with equal contraction. |
| `Algebra.IsInvariant.orbit_eq_primesOver` | The set equality packages full orbit transitivity for set-level arguments. |
| `FixedPoints.subring_isInvariant` | Fixed-subring inclusion provides the canonical invariant-extension instance used by the specialization. |

Existence does not select a group element globally.  The elementwise and set-level forms support
different proof styles, and equality symmetry in the facade only matches the source orientation.
