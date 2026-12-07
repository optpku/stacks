# Lemma 15.32.5 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Ideal.IsH1RegularIdeal.inf_sq_eq_mul` | States the source intersection formula directly from regularity of the canonical quotient ideal `J.map (Ideal.Quotient.mk I)`. |

The source's containment `I <= J` remains explicit; no Noetherian assumption or
chosen quotient generators are added at the chapter layer.
