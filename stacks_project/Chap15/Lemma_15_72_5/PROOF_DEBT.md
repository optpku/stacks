# API Rationale: Lemma 15.72.5

| Recalled API | Design reason |
|---|---|
| `Module.tensorUnit` | Canonical module Hom-complex view of the tensor/internal-Hom unit. |
| `Module.tensorUnit_natural_left` | Naturality in the tensor factor. |
| `Module.tensorUnit_natural_right` | Contravariant naturality in the internal-Hom source. |
| `MonoidalClosed.tensorInternalHomUnit` | Generic closed-monoidal owner before module transport. |
| `tensorInternalHomUnit_spec` | Characterizes the generic map by coevaluation and the braiding. |
| `tensorInternalHomUnit_natural_left` | Generic left-factor naturality square. |
| `tensorInternalHomUnit_natural_right` | Generic internal-Hom-source naturality square. |

The module map is an explicit transport of the generic unit, not an independently chosen
coevaluation.
