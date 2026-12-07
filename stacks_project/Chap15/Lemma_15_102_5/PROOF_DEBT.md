# API Rationale: Lemma 15.102.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.Koszul.Fin.existsProIsomorphism` | The `Fin r` theorem exactly matches the source's ordered finite family and returns existence without selecting a pro-isomorphism. |
| `typed Fin specialization of CategoryTheory.DerivedCategory.IdealPower.Koszul.Fin.existsProIsomorphism` | This check pins the Noetherian source-ring assumptions and confirms that no extra family data are required. |
| `typed finite-index specialization of CategoryTheory.DerivedCategory.IdealPower.Koszul.existsProIsomorphism` | The generalized owner works for any same-universe finite index type, showing that `Fin` is a source presentation rather than a mathematical restriction. |

The owner keeps the exact `Fin` facade and the more reusable finite-index theorem.  Both conclusions
are existential so no arbitrary pro-isomorphism is installed as concrete data.
