# API Rationale: Lemma 15.125.10

| Recalled API | Design reason |
|---|---|
| `Matrix.IsUnimodularRow.exists_generalLinearGroup` | A unimodular row can be completed to an invertible matrix, with the completion kept existential. |
| `Matrix.IsUnimodularRow.iff_surjective_linearCombination` | Unimodularity is characterized by surjectivity of the associated linear-combination map. |
| `Matrix.IsUnimodularRow.exists_generalLinearGroup_of_surjective` | The surjective-map entry point constructs an invertible completion without requiring a separately packaged unimodularity proof. |
| `Matrix.IsUnimodularRow.of_generalLinearGroup` | Being a row of an invertible matrix implies unimodularity, supplying the converse structural direction. |

The property, surjectivity criterion, existence of a completion, and converse are separate APIs.
Invertible completions are nonunique and therefore never chosen globally.
