module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.DifferentialGraded.Module.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.KInjective.RightDerived

/-!
# Derived direct image of DG module sheaves

Stacks 0FTP(2) is the right-derived extension of the concrete homotopy direct image,
followed by localization. The comparison used below is the explicit descent comparison,
not an unspecified isomorphism. This leaf only states the specialization of the existing
generic right-derived owner: it does not select additional derived data from a proof of
existence.
-/

@[expose] public section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace RingedSite.ToposHom

open SheafOfModules.RingedSite

section Pushforward

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget RingCat.{max u v})]
variable [J'.HasSheafCompose (forget RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasWeakSheafify J' AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [J'.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}} {𝒪' : Sheaf J' CommRingCat.{max u v}}
variable (f : ToposHom (ofCommRingSheaf J 𝒪) (ofCommRingSheaf J' 𝒪'))

variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J' AddCommGrpCat.{max u v}]

/-- The specific exact homotopy functor whose right-derived extension is `Rf_*`. -/
def dgModulePushforwardHomotopyToDerived {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) :
    K ℤ Mod(A, d) ⥤ DifferentialGradedModule.DerivedCategory B :=
  f.dgModulePushforwardHomotopy φ ⋙ DifferentialGradedModule.DerivedCategory.Qh B

/-- The canonical comparison from degreewise direct image to homotopy direct image
followed by localization. -/
def dgModulePushforwardToDerivedFactors {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) :
    f.dgModulePushforward φ ⋙ DifferentialGradedModule.DerivedCategory.Q B ≅
      DifferentialGradedModule.toK A ⋙ f.dgModulePushforwardHomotopyToDerived φ :=
  (Functor.associator (f.dgModulePushforward φ) (DifferentialGradedModule.toK B)
      (DifferentialGradedModule.DerivedCategory.Qh B)).symm ≪≫
    Functor.isoWhiskerRight (f.dgModulePushforwardHomotopyFactors φ)
      (DifferentialGradedModule.DerivedCategory.Qh B) ≪≫
    Functor.associator (DifferentialGradedModule.toK A)
      (f.dgModulePushforwardHomotopy φ) (DifferentialGradedModule.DerivedCategory.Qh B)

/-- Passing through the homotopy category preserves the right-derived universal property,
using the canonical descent comparison for direct image. -/
theorem dgModulePushforward_isRightDerived_iff {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A)
    (R : DifferentialGradedModule.DerivedCategory A ⥤
      DifferentialGradedModule.DerivedCategory B)
    (ηh : f.dgModulePushforwardHomotopyToDerived φ ⟶
      DifferentialGradedModule.DerivedCategory.Qh A ⋙ R) :
    R.IsRightDerivedFunctor (L := DifferentialGradedModule.DerivedCategory.Q A)
        ((f.dgModulePushforwardToDerivedFactors φ).hom ≫
          Functor.whiskerLeft (DifferentialGradedModule.toK A) ηh ≫
          (Functor.associator (DifferentialGradedModule.toK A)
            (DifferentialGradedModule.DerivedCategory.Qh A) R).inv)
        (DifferentialGradedModule.Module.quasiIso A) ↔
      R.IsRightDerivedFunctor ηh (DifferentialGradedModule.Homotopy.quasiIso A) := sorry

/-- Stacks 0FTP(2): specialize the generic right-derived owner to the explicitly constructed
homotopy direct image. The module-level unit uses the canonical descent comparison, and
is invertible on graded-injective K-injectives. Shift and exactness certificates are only
quantified in this proposition; no data is extracted from it. -/
@[stacks 0FTP "derived pushforward of DG module sheaves"]
theorem exists_dgModulePushforward_rightDerived {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) :
    ∃ (hT : (f.dgModulePushforwardHomotopyToDerived φ).CommShift ℤ),
      letI := hT
      ∃ (h_exact : (f.dgModulePushforwardHomotopyToDerived φ).IsTriangulated),
        letI := h_exact
        let T := f.dgModulePushforwardHomotopyToDerived φ
        let η : f.dgModulePushforward φ ⋙ DifferentialGradedModule.DerivedCategory.Q B ⟶
            DifferentialGradedModule.DerivedCategory.Q A ⋙
              DifferentialGradedModule.Functor.RightDerived.functor A T :=
          (f.dgModulePushforwardToDerivedFactors φ).hom ≫
            Functor.whiskerLeft (DifferentialGradedModule.toK A)
              (DifferentialGradedModule.Functor.RightDerived.unit A T) ≫
            (Functor.associator (DifferentialGradedModule.toK A)
              (DifferentialGradedModule.DerivedCategory.Qh A)
              (DifferentialGradedModule.Functor.RightDerived.functor A T)).inv
        (DifferentialGradedModule.Functor.RightDerived.functor A T).IsRightDerivedFunctor
            η (DifferentialGradedModule.Module.quasiIso A) ∧
          ∀ (I : Mod(A, d))
            (_ : DifferentialGradedModule.Module.IsKInjective.GradedInjective I),
            IsIso (η.app I) := sorry

end Pushforward

end RingedSite.ToposHom
