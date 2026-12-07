# API Rationale: Lemma 15.74.1

| Recalled API | Design reason |
|---|---|
| `InternalHom.TensorSource.isoOf` | The canonical iterated internal-Hom currying isomorphism for a fixed tensor source. |
| `InternalHom.TensorSource.isoOf_natural_left` | Supplies naturality in the first source variable. |
| `InternalHom.TensorSource.isoOf_natural_middle` | Supplies naturality in the middle variable. |
| `InternalHom.TensorSource.isoOf_natural_right` | Supplies naturality in the target variable. |

The owner keeps the derived tensor model explicit and packages the three naturality laws beside the
isomorphism.  The chapter is only a tagged recall and does not install a closed-category instance.
