# API Rationale: Lemma 15.104.1

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex₂.CoaugmentedResolution.ProductTotal.isZero_homology_zero_of_diagonal` | The owner theorem is stated in an arbitrary abelian category with exact countable products, because diagonal acyclicity depends only on those categorical properties. |
| `AddCommGrpCat specialization of HomologicalComplex₂.CoaugmentedResolution.ProductTotal.isZero_homology_zero_of_diagonal` | The source check instantiates the generic result for complexes of abelian groups without creating a duplicate specialized theorem. |

The product-total construction and diagonal vanishing remain category-generic.  `AddCommGrpCat` is
only the textbook model, so it appears as an explicit specialization rather than being fixed in the
owner API.
