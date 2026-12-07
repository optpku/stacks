module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative module gluing comparisons

This leaf owns the explicit comparison morphism that occurs when a module on a
scheme over a base is identified locally with modules on a pair of nested open
subschemes of the base.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {S X X_U X_V : Scheme.{u}} {V : S.Opens}
variable (f : X ⟶ S) (ρ : X_V ⟶ X_U)
variable (𝓕_U : X_U.Modules) (𝓕_V : X_V.Modules) (𝓕 : X.Modules)
variable (i_V : (f ⁻¹ᵁ V).toScheme ≅ X_V)
variable {U : S.Opens} (hVU : V ≤ U)
variable (i_U : (f ⁻¹ᵁ U).toScheme ≅ X_U)
variable (hρ : i_V.inv ≫ X.homOfLE (f.preimage_mono hVU) ≫ i_U.hom = ρ)
variable (thetaU : (pullback i_U.hom).obj 𝓕_U ≅ 𝓕.restrict (f ⁻¹ᵁ U).ι)
variable (thetaV : (pullback i_V.hom).obj 𝓕_V ≅ 𝓕.restrict (f ⁻¹ᵁ V).ι)

/-- The source identification induced by the geometric transition equality. -/
def relativeGlueingSourceIdentification :
    (pullback ρ).obj 𝓕_U ≅
      (pullback i_V.inv).obj
        (((pullback i_U.hom).obj 𝓕_U).restrict (X.homOfLE (f.preimage_mono hVU))) :=
  ((pullbackCongr hρ.symm).app 𝓕_U) ≪≫
    ((pullbackComp i_V.inv
      (X.homOfLE (f.preimage_mono hVU) ≫ i_U.hom)).app 𝓕_U).symm ≪≫
      (pullback i_V.inv).mapIso
        (((pullbackComp (X.homOfLE (f.preimage_mono hVU)) i_U.hom).app 𝓕_U).symm) ≪≫
        (pullback i_V.inv).mapIso
          (((restrictFunctorIsoPullback
            (X.homOfLE (f.preimage_mono hVU))).app ((pullback i_U.hom).obj 𝓕_U)).symm)

/-- The actual restriction of `thetaU`, transported to the smaller local scheme. -/
def relativeGlueingThetaURestriction :
    (pullback i_V.inv).obj
        (((pullback i_U.hom).obj 𝓕_U).restrict (X.homOfLE (f.preimage_mono hVU))) ≅
      (pullback i_V.inv).obj (𝓕.restrict (f ⁻¹ᵁ V).ι) :=
  (pullback i_V.inv).mapIso
    ((restrictFunctor (X.homOfLE (f.preimage_mono hVU))).mapIso thetaU ≪≫
      ((restrictFunctorComp (X.homOfLE (f.preimage_mono hVU))
        (f ⁻¹ᵁ U).ι).app 𝓕).symm ≪≫
      (restrictFunctorCongr (X.homOfLE_ι (f.preimage_mono hVU))).app 𝓕)

/-- Reorient `thetaV` by the inverse of the smaller local scheme isomorphism. -/
def relativeGlueingThetaV :
    𝓕_V ≅ (pullback i_V.inv).obj (𝓕.restrict (f ⁻¹ᵁ V).ι) :=
  (((pullbackId X_V).app 𝓕_V).symm ≪≫
      ((pullbackCongr i_V.inv_hom_id).app 𝓕_V).symm ≪≫
        ((pullbackComp i_V.inv i_V.hom).app 𝓕_V).symm) ≪≫
    (pullback i_V.inv).mapIso thetaV

/-- The canonical relative gluing comparison: the source identification induced by `hρ`,
the restriction of `thetaU`, and the inverse identification induced by `thetaV`. -/
@[stacks 01LJ]
def relativeGlueingComparison : (pullback ρ).obj 𝓕_U ⟶ 𝓕_V :=
  (relativeGlueingSourceIdentification f ρ 𝓕_U i_V hVU i_U hρ).hom ≫
    (relativeGlueingThetaURestriction f 𝓕_U 𝓕 i_V hVU i_U thetaU).hom ≫
      (relativeGlueingThetaV f 𝓕_V 𝓕 i_V thetaV).inv

/-- The relative gluing comparison unfolds to its three canonical factors. -/
@[stacks 01LJ]
theorem relativeGlueingComparison_def :
    relativeGlueingComparison f ρ 𝓕_U 𝓕_V 𝓕 i_V hVU i_U hρ thetaU thetaV =
      (relativeGlueingSourceIdentification f ρ 𝓕_U i_V hVU i_U hρ).hom ≫
        (relativeGlueingThetaURestriction f 𝓕_U 𝓕 i_V hVU i_U thetaU).hom ≫
          (relativeGlueingThetaV f 𝓕_V 𝓕 i_V thetaV).inv := rfl

end

end AlgebraicGeometry.Scheme.Modules
