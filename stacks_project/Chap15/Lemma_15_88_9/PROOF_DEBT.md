# API Rationale: Lemma 15.88.9

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.hasDerivedTensor` | Canonical existence instance for the varying-ring unbounded derived tensor product. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.derivedEvaluationTensor_isomorphic` | Stage-evaluation compatibility stated as an isomorphism proposition. |
| `CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right.comm` | Shared symmetry isomorphism for the derived tensor bifunctor. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.derivedTensorRight_isTriangulated` | Triangulatedness after fixing the right tensor factor. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.derivedTensorLeft_isTriangulated` | Symmetric fixed-left triangulatedness companion. |

The derived tensor instance is canonical ambient structure.  Evaluation, symmetry, and the two
fixed-factor exactness properties are independent interfaces rather than inferred local models.
