module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.OppositeFiniteCharacterSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactModules

@[expose] public section
open CategoryTheory
noncomputable section
universe u

/-- Compact Hausdorff LEFT modules over an arbitrary ring, using the shared
compact-module category. Opposite coefficients are still specified explicitly. -/
abbrev NoncommCompactModule (R : Type u) [Ring R] := CompactModule R

namespace NoncommCompactModule

/- Compatibility names for the shared constructor and structure projections. -/
export CompactModule (mk topology compact t2 topologicalAdd scalarContinuous)

variable (R : Type u) [Ring R]

variable {R} in
/-- The underlying left module; keep the facade type visible for field notation. -/
abbrev toModule (M : NoncommCompactModule R) : ModuleCat.{u} R :=
  CompactModule.toModule M

/-- Forget topology without changing ring or handedness. -/
def forget : NoncommCompactModule R ⥤ ModuleCat.{u} R := CompactModule.forget R

instance forget_additive : (forget R).Additive :=
  inferInstanceAs (CompactModule.forget R).Additive

end NoncommCompactModule

namespace NoncommCompactRepresentation
variable (R G : Type u) [Ring R] [Group G] [TopologicalSpace G]

/-- Continuity of the actual group action, with no global open-kernel condition. -/
def continuousAction : ObjectProperty (Action (NoncommCompactModule R) G) :=
  CompactRepresentation.continuousAction R G

/-- All compact continuous representations, not only finite modules. -/
abbrev Cat := (continuousAction R G).FullSubcategory

end NoncommCompactRepresentation
