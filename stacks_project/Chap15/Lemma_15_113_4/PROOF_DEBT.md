# API Rationale: Lemma 15.113.4

| Recalled API | Design reason |
|---|---|
| `integralClosure.ResidueField.normal (typed)` | The typed check confirms normality for the concrete residue extension attached to a maximal ideal of the integral closure. |
| `integralClosure.ResidueField.stabilizerHom_surjective (typed)` | The specialization records that every residue automorphism lifts to the decomposition group in the chapter's setting. |
| `integralClosure.ResidueField.isSeparable_iff_of_under_eq (typed)` | The typed equivalence compares separability at conjugate primes without adding a chapter-local transport lemma. |
| `integralClosure.ResidueField.isGalois_of_separable (typed)` | The concrete result combines owner-level normality and separability into the expected Galois residue extension. |
| `integralClosure.ResidueField.normal` | Normality is owned generically by the residue-field API because it depends on the integral-closure/Galois setup, not on this lemma's notation. |
| `integralClosure.ResidueField.stabilizerHom_surjective` | The owner theorem exposes the decomposition-to-residue Galois map as the canonical surjective comparison. |
| `integralClosure.ResidueField.isSeparable_iff_of_under_eq` | Separability is transported using equality of contractions, the weakest invariant shared by conjugate primes. |
| `integralClosure.ResidueField.isSeparable_iff_of_maximal` | The maximal-ideal convenience theorem removes routine contraction bookkeeping in the common local-base case. |
| `integralClosure.ResidueField.isGalois_of_separable` | This theorem packages normal plus separable into a Galois instance without making callers install intermediate instances manually. |

Typed checks verify the source theorem's exact residue fields; untyped checks expose the reusable
owner surface.  The API distinguishes normality, automorphism lifting, separability transport, and
the final Galois package because each is independently useful.
