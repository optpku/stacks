# API Rationale: Lemma 15.123.3

| Recalled API | Design reason |
|---|---|
| `CochainComplex.Determinant.map_comp` | Determinant maps respect composition, making the construction functorial on admissible morphisms. |
| `CochainComplex.Determinant.IsAdmissible.comp` | Admissibility is closed under composition, supplying the exact premise required by functoriality. |
| `CochainComplex.Determinant.line` | Each complex contributes its canonical determinant line, the source and target of the functorial maps. |
| `CochainComplex.Determinant.map` | The bundled map remains the primitive data whose composition law is stated. |

Closure of the admissible class is separate from the map composition law.  This organization makes
the determinant construction compositional without installing admissibility proofs as global
instances.
