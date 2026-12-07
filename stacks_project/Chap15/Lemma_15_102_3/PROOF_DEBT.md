# API Rationale: Lemma 15.102.3

| Recalled API | Design reason |
|---|---|
| `Module.IsAnnihilatedByPower` | Uniform annihilation by one ideal power is distinguished from elementwise ideal-power torsion because only the uniform form gives a common cutoff. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.EventuallyZero` | The predicate states vanishing at every sufficiently deep stage, stronger and more compositional than one existential zero map. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.existsUniformZeroCutoff` | The owner supplies a cutoff uniform across targets killed by the same exponent and across the relevant Ext restriction family. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.eventuallyZero_of_isAnnihilatedByPower` | This theorem connects the module annihilation hypothesis directly to eventual vanishing. |
| `typed specialization of CategoryTheory.DerivedCategory.IdealPower.ExtRestriction.existsZero_of_pos` | The source form extracts the weaker single-stage vanishing conclusion at a fixed positive Ext degree. |

The uniform annihilation hypothesis remains explicit ordinary evidence, not a typeclass.  The facade's
local standard Ext instance is solely a definitional-equality pin for the typed source check and does
not constrain the reusable owner theorem.
