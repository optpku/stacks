module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology

/-!
# Higher Direct Images over an Affine Base

This module records the comparison between global cohomology and degree-zero cohomology of
higher direct images for quasi-compact, quasi-separated morphisms with affine target.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HigherDirectImage

variable {X S : Scheme.{u}}

/-- The affine-base comparison with its canonical `Γ(S, 𝒪_S)`-module structures. -/
theorem globalCohomology_iso_degreeZero_module
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    (q : ℕ) :
    IsIsomorphic
      ((ModuleCat.restrictScalars f.appTop.hom).obj
        (Scheme.Modules.cohomology ℱ q))
      (Scheme.Modules.cohomology
        (AlgebraicGeometry.RingedSpace.Hom.higherDirectImageModule f.toShHom ℱ q) 0) := sorry

/-- For a quasi-compact, quasi-separated morphism with affine target, global cohomology is
isomorphic to the degree-zero global cohomology of the corresponding higher direct image. -/
@[stacks 01XK]
theorem globalCohomology_iso_degreeZero
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    (q : ℕ) :
    IsIsomorphic
      (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' q (⊤ : Opens X))
      (((SheafOfModules.toSheaf S.ringCatSheaf).obj
        (AlgebraicGeometry.RingedSpace.Hom.higherDirectImageModule f.toShHom ℱ q)).H'
          0 (⊤ : Opens S)) := by
  rcases globalCohomology_iso_degreeZero_module f ℱ q with ⟨e⟩
  let F := (forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u})
  have hX : IsIsomorphic (F.obj ((ModuleCat.restrictScalars f.appTop.hom).obj
      (Scheme.Modules.cohomology ℱ q)))
      ((((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' q (⊤ : Opens X))) := by
    change IsIsomorphic
      ((forget₂ (ModuleCat Γ(X, ⊤)) AddCommGrpCat.{u}).obj
        (Scheme.Modules.cohomology ℱ q)) _
    exact Scheme.Modules.cohomologyForget_obj_eq ℱ q
  have hS : IsIsomorphic (F.obj (Scheme.Modules.cohomology
      (AlgebraicGeometry.RingedSpace.Hom.higherDirectImageModule f.toShHom ℱ q) 0))
      ((((SheafOfModules.toSheaf S.ringCatSheaf).obj
        (AlgebraicGeometry.RingedSpace.Hom.higherDirectImageModule f.toShHom ℱ q)).H'
          0 (⊤ : Opens S))) := by
    change IsIsomorphic
      ((forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}).obj
        (Scheme.Modules.cohomology
          (AlgebraicGeometry.RingedSpace.Hom.higherDirectImageModule f.toShHom ℱ q) 0)) _
    exact Scheme.Modules.cohomologyForget_obj_eq
      (AlgebraicGeometry.RingedSpace.Hom.higherDirectImageModule f.toShHom ℱ q) 0
  rcases hX with ⟨eX⟩
  rcases hS with ⟨eS⟩
  exact ⟨eX.symm ≪≫ F.mapIso e ≪≫ eS⟩

end AlgebraicGeometry.Scheme.HigherDirectImage
