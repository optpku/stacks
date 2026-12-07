# API Rationale: Lemma 15.97.8

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.degreeIdeal` | The integer-indexed degree ideal packages the kernel obstruction in each eta-reduction degree. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.degreeIdeal_le_ker_iff` | The membership criterion ties that ideal exactly to annihilation of the canonical degree map. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.degreeIdeal_fg` | Finite generation is exposed as structural evidence needed for localization and openness arguments. |
| `CochainComplex.BerthelotOgus.Int.Reduction.Decomposition.degreeIdeal_eq_of_isIsomorphic` | The ideal is invariant under derived isomorphism, proving it belongs to the object rather than a chosen model. |
| `CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition.degreeIdeal` | The natural-indexed companion preserves literal degree conventions for nonnegative complexes. |
| `CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition.degreeIdeal_le_ker_iff` | The natural-indexed kernel criterion avoids casts through the integer implementation. |
| `CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition.degreeIdeal_fg` | Finite generation is provided directly in the natural-indexed API. |
| `CochainComplex.BerthelotOgus.Nat.Reduction.Decomposition.degreeIdeal_eq_of_isIsomorphic` | Derived invariance is mirrored without requiring downstream reindexing proofs. |

Integer and natural index surfaces are intentionally parallel because degree casts would dominate
applications. Each ideal is concrete data; kernel characterization, finite generation, and
isomorphism invariance are separate theorem layers.
