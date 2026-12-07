# Lemma 15.46.3 recall audit

| Recalled API | Design reason |
| --- | --- |
| `Subfield.coordinateSubmodule` | Provides the explicit coordinatewise copy of a subfield for any coordinate type. |
| `Subfield.CoordinateSubmodule.mem_iff` | Gives its coordinatewise membership rule. |
| `Submodule.rationalPoints` | Intersects a `K`-submodule with that coordinate copy as explicit submodule data. |
| `Submodule.RationalPoints.ne_bot_iff_iInf` | Owns the reusable finite-coordinate directed-intersection core. |
| `Submodule.RationalPoints.ne_bot_iff_of_eq_iInf` | Adds a named intersection field for convenient rewriting. |
| `Submodule.RationalPoints.exists_ne_zero_iff_of_eq_iInf` | Presents the source's nonzero-vector formulation without changing the core owner. |

The owner is generalized from `Fin n` to an arbitrary `[Finite ι]`; the source
lambda pins `ι := Fin n` and therefore remains source-faithful. The owner
import is public. There are no `:= sorry` proof units in this facade.
