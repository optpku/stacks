module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Normal

/-!
# Normal sheaves of effective Cartier divisors

The sheaf associated to an effective Cartier divisor restricts to the normal sheaf of its
canonical closed immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S : Scheme.{u}}

/-- Pulling the sheaf associated to an effective Cartier divisor back to its subscheme gives
the normal sheaf of the canonical closed immersion. -/
noncomputable def normalSheafIso
    (D : S.IdealSheafData)
    [AlgebraicGeometry.IsEffectiveCartierDivisor D.subschemeι] :
    (Scheme.Modules.pullback D.subschemeι).obj D.associatedSheaf ≅
      Scheme.Hom.normalSheaf D.subschemeι :=
  asIso (D.associatedSheafPullbackComparison D.subschemeι) ≪≫
    ((MonoidalClosed.internalHom.mapIso
      (Scheme.Hom.Conormal.pullbackIdealComparisonIso D.subschemeι).op).app
        (SheafOfModules.unit D.subscheme.ringCatSheaf)).symm

/-- The normal-sheaf comparison uses the explicit inverse of the conormal quotient map. -/
@[simp]
theorem normalSheafIso_hom
    (D : S.IdealSheafData)
    [AlgebraicGeometry.IsEffectiveCartierDivisor D.subschemeι] :
    (D.normalSheafIso).hom =
      D.associatedSheafPullbackComparison D.subschemeι ≫
        (MonoidalClosed.pre
          (Scheme.Hom.Conormal.pullbackIdealComparisonInv D.subschemeι)).app
            (SheafOfModules.unit D.subscheme.ringCatSheaf) := rfl

end AlgebraicGeometry.Scheme.IdealSheafData
