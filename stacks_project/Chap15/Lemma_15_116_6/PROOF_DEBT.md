# API Rationale: Lemma 15.116.6

| Recalled API | Design reason |
|---|---|
| `FieldExtension.TensorProduct.RightGalois.nilradicalStable` | The nilradical is stable under the right Galois action, allowing that action to descend to the reduced tensor product. |
| `FieldExtension.TensorProduct.RightGalois.quotientSMulCommClass` | The descended action is packaged with scalar commutation so quotient and algebra APIs infer the correct compatible action. |
| `DVR.Field.BaseChange.Galois.exists_smul_eq_of_isMaximal` | Maximal normalization branches over a Galois extension are conjugate, stated existentially rather than by choosing a transporter. |

Stability is the proof that descent is legal; the quotient action is the resulting structure; and
branch conjugacy is its geometric consequence.  The transporter is noncanonical and therefore
remains an existential witness.
