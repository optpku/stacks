# API Rationale: Situation 15.7.1

| Recalled API | Design reason |
|---|---|
| `FiberProductBaseChangeSituation` | The ring maps and fiber-product compatibility are bundled once so all subsequent tensor and module functors use coherent algebra structures. |
| `FiberProductBaseChangeSituation.D` | The overlap algebra is a named projection of the situation. |
| `FiberProductBaseChangeSituation.CPrime` | The primed base-change algebra is named separately to prevent map ambiguity. |
| `FiberProductBaseChangeSituation.C` | The unprimed comparison algebra is the complementary canonical projection. |
| `FiberProductBaseChangeSituation.tensorSquare` | The tensor base-change maps are packaged as a commuting square. |
| `FiberProductBaseChangeSituation.tensorPullbackComparison` | The canonical map from the tensor model to the pullback is explicit comparison data. |
| `FiberProductBaseChangeSituation.relativeModuleFunctor` | Relative modules are transported by a named functor respecting the situation's fixed maps. |

The situation owns carriers, maps, and coherence.  Individual projections remain explicit while no
alternative local algebra instances are introduced.
