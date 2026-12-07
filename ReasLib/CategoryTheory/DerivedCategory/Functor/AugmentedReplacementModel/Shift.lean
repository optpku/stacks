module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.AugmentedReplacementModel.Adjunction
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.Localization

/-! # Integer shifts for the localized right adjoint on cochains

The right derived functor in `Cochain.Adjunction` is the native localization of
the degreewise right adjoint.  Its shift comparison is therefore the canonical
one supplied by `Functor.commShiftOfLocalization`, with the existing
`rightFac` as its lifting isomorphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₁ v₁ u₂ v₂ w₁ w₂

namespace CategoryTheory.Functor.AugmentedReplacementModel.Cochain.Adjunction

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive]
  (hG : ∀ {K M : CochainComplex B ℤ} (f : K ⟶ M),
    HomologicalComplex.quasiIso B (ComplexShape.up ℤ) f →
      HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f))

/-- The native factorization is the lifting data used by the localization shift theorem. -/
noncomputable instance rightFacLifting :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
      (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (derivedRight G hG) :=
  ⟨rightFac G hG⟩

/-- The localized right adjoint commutes with every integer shift. -/
noncomputable instance commShift : (derivedRight G hG).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) ℤ
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) (derivedRight G hG)

/-- The native `rightFac` comparison commutes with integer shifts. -/
noncomputable instance rightFac_hom_commShift :
    NatTrans.CommShift (rightFac G hG).hom ℤ := by
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
      (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (derivedRight G hG) := ⟨rightFac G hG⟩
  exact NatTrans.commShift_iso_hom_of_localization
    DerivedCategory.Q (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) ℤ
      (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (derivedRight G hG)

/-- Component form of the shift compatibility of the native factorization. -/
lemma rightFac_shift_app_comm (n : ℤ) (K : CochainComplex B ℤ) :
    ((DerivedCategory.Q ⋙ derivedRight G hG).commShiftIso n).hom.app K ≫
        ((rightFac G hG).hom.app K)⟦n⟧' =
      (rightFac G hG).hom.app (K⟦n⟧) ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).commShiftIso n).hom.app K := by
  exact NatTrans.shift_app_comm (rightFac G hG).hom n K

/-- The hom component of the canonical localized shift comparison on `Q K`. -/
lemma commShiftIso_hom_app (n : ℤ) (K : CochainComplex B ℤ) :
    ((derivedRight G hG).commShiftIso n).hom.app (DerivedCategory.Q.obj K) =
      (derivedRight G hG).map ((DerivedCategory.Q.commShiftIso n).inv.app K) ≫
        (rightFac G hG).hom.app (K⟦n⟧) ≫
          ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).commShiftIso n).hom.app K ≫
            (shiftFunctor (DerivedCategory A) n).map ((rightFac G hG).inv.app K) := by
  exact Functor.commShiftOfLocalization_iso_hom_app DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) (derivedRight G hG) n K

/-- The inverse component of the canonical localized shift comparison on `Q K`. -/
lemma commShiftIso_inv_app (n : ℤ) (K : CochainComplex B ℤ) :
    ((derivedRight G hG).commShiftIso n).inv.app (DerivedCategory.Q.obj K) =
      (shiftFunctor (DerivedCategory A) n).map ((rightFac G hG).hom.app K) ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).commShiftIso n).inv.app K ≫
          (rightFac G hG).inv.app (K⟦n⟧) ≫
            (derivedRight G hG).map ((DerivedCategory.Q.commShiftIso n).hom.app K) := by
  exact Functor.commShiftOfLocalization_iso_inv_app DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) (derivedRight G hG) n K

end CategoryTheory.Functor.AugmentedReplacementModel.Cochain.Adjunction
