module

public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The spectrum of the residue field of a scheme point is universally catenary. -/
instance instUniversallyCatenary_specResidueField {X : Scheme.{u}} (x : X) :
    UniversallyCatenary (Spec (X.residueField x)) :=
  @instUniversallyCatenarySpec (X.residueField x) _
    (@instUniversallyCatenaryRingOfField.{u} (X.residueField x) _)

/-- The spectrum of a residue field is locally Noetherian. -/
theorem instIsLocallyNoetherian_specResidueField {X : Scheme.{u}} (x : X) :
    IsLocallyNoetherian (Spec (X.residueField x)) := by
  letI : IsNoetherianRing (X.residueField x) := IsSimpleModule.instIsNoetherian (X.residueField x)
  exact isLocallyNoetherian_Spec.mpr inferInstance

end AlgebraicGeometry
