# Lemma 15.29.3 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extendedIso` | Gives the complete module-valued base-change comparison by composing the ring, tensor, and reassociation owners. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.ringExtendedIso` | Isolates base change of the ring-valued extended Cech complex. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.tensorReassociationIso` | Owns tensor/scalar-extension reassociation, keeping instance and associativity bookkeeping out of consumers. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.familyLinearEquiv` | Exposes the explicit product of away-localization base-change equivalences. |

The owner requires only the two commutative rings and their algebra structure.
The chapter adds no flatness, finite-presentation, or local-ring hypothesis.

