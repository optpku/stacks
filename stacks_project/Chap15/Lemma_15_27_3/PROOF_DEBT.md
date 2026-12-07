# Lemma 15.27.3 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `CategoryTheory.DerivedCategory.IdealPower.torPowerMap_eq_zero_eventually` | Preserves the source map-level eventual-vanishing statement and keeps the positive offset existential. |
| `CategoryTheory.DerivedCategory.IdealPower.torSystem` | Names the canonical positive ideal-power Tor tower as transparent functor composition. |
| `CategoryTheory.DerivedCategory.IdealPower.torSystem_transitionMap_eq_zero_eventually` | Gives the pro-zero inverse-system view consumed by limit arguments. |

The Tor degree and its positivity proof remain explicit; module finiteness and
Noetherianity are canonical ambient propositions.
