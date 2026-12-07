# Proof debt: rational-point carriers

This leaf introduces only deterministic submodule data.  Its deferred units are all
proposition-valued membership descriptions; no witness or map is hidden behind `sorry`.

| Declaration | Intended proof unit |
|---|---|
| `Subfield.CoordinateSubmodule.mem_iff` | Unfold `Subfield.coordinateSubmodule`, use `Submodule.mem_pi`, and identify the bottom subalgebra with the canonical copy of the subfield. |
| `Subfield.CoordinateSubmodule.mem_of_le` | Apply `mem_iff` coordinatewise and use the inclusion of subfields. |
| `Submodule.RationalPoints.mem_iff` | Unfold the intersection defining `rationalPoints` and combine lattice membership with `mem_iff`. |

The coordinate type is arbitrary and no finite enumeration or local instance is part of this
surface.  Finite-coordinate descent is owned by the sibling `DirectedIntersection` leaf.

## API design reasons and manifest

| Declaration | Design reason |
| --- | --- |
| `Subfield.coordinateSubmodule` | Constructs the coordinatewise copy for arbitrary `ι`, keeping finiteness out of the carrier layer. |
| `Subfield.CoordinateSubmodule.mem_iff` | Provides the expected coordinatewise simp characterization. |
| `Subfield.CoordinateSubmodule.mem_of_le` | Packages monotonicity under subfield enlargement. |
| `Submodule.rationalPoints` | Defines rational points by explicit submodule infimum rather than an existential carrier. |
| `Submodule.RationalPoints.mem_iff` | Exposes simultaneous ambient-submodule and coordinate-field membership. |

The two data declarations are explicit and have no `sorryAx`. The three
theorems in `ReasLib/FieldTheory/Subfield/RationalPoints.lean` have bodies
exactly `:= sorry`.
