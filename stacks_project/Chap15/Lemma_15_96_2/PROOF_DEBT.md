# API Rationale: Lemma 15.96.2

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.comparison_bijective_of_nonZeroDivisor` | The integer-indexed comparison is stated under the explicit regularity witness that makes division by `f` well behaved. |
| `CochainComplex.BerthelotOgus.Int.comparison_bijective` | The convenience theorem uses the owner domain assumptions to discharge regularity and exposes the direct source result. |
| `CochainComplex.BerthelotOgus.Nat.comparison_bijective_of_nonZeroDivisor` | The natural-indexed companion is kept because both indexing conventions occur and transport between them would obscure degrees. |

Bijectivity is a property of the canonical homology comparison map; no inverse function is selected.
Regularity remains explicit when it is not already encoded by the admissible eta-domain object.
