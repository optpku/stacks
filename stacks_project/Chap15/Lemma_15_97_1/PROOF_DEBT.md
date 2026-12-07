# API Rationale: Lemma 15.97.1

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.DeterminantalIdeal.pow_mul_eq_of_isIsomorphic_of_bounded` | For explicitly bounded complexes, derived isomorphism changes the determinant ideal only by controlled power factors; the bounds stay explicit inputs. |
| `CochainComplex.BerthelotOgus.Int.DeterminantalIdeal.pow_mul_eq_of_isIsomorphic` | The general owner infers the relevant bounded presentation and gives the reusable derived-invariance statement. |

The bounded theorem is the fine-grained core and the unqualified theorem is its ergonomic view.
Equality is stated with power factors because determinant ideals are invariant in that precise
localized sense, not by an unjustified literal equality.
