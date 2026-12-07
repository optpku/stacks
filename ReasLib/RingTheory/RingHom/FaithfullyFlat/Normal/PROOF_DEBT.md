# Faithfully flat descent of normality: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.FaithfullyFlat.isNormalRing` | States descent on an explicit ring homomorphism, so completion and other descent arguments do not need to choose an Algebra presentation. |

Faithful flatness is an explicit proof tied to the selected map. Normality of
the target remains a canonical instance. The theorem is deliberately general;
the maximal-ideal completion specialization belongs in a chapter recall, not in
this owner.

## Exact proof-unit manifest

The declaration `RingHom.FaithfullyFlat.isNormalRing` in
`ReasLib/RingTheory/RingHom/FaithfullyFlat/Normal.lean` has body exactly
`:= sorry`.
