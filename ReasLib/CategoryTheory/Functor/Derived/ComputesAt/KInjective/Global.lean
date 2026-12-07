module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Replacement
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Global Right Derived Functors from K-Injective Resolutions

This leaf globalizes the existing pointwise computation API for K-injective cochain complexes.
The resolution hypothesis is expressed through the canonical `KInjectiveResolution` data owner,
not through a repeated raw existential and not as a global typeclass instance.
-/

open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.KInjective

variable {𝒜 : Type u₁} {𝒟' : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} 𝒟']
  [Abelian 𝒜]

/-- Stacks 070K: if every cochain complex has a K-injective resolution, the right-derived
indexing diagrams are essentially constant everywhere. -/
@[stacks 070K]
theorem RightDerived.EverywhereDefined.of_kInjective_resolutions
    (F : HomotopyCategory 𝒜 (up ℤ) ⥤ 𝒟')
    (h_resolution :
      ∀ K : CochainComplex 𝒜 ℤ, Nonempty (CochainComplex.KInjectiveResolution K)) :
    RightDerived.EverywhereDefined F (HomotopyCategory.quasiIso 𝒜 (up ℤ)) := sorry

/-- Stacks 070K: the everywhere-definedness criterion produces a total right derived functor
at quasi-isomorphisms. -/
@[stacks 070K]
theorem RightDerived.hasFunctor_of_kInjective_resolutions
    (F : HomotopyCategory 𝒜 (up ℤ) ⥤ 𝒟')
    (h_resolution :
      ∀ K : CochainComplex 𝒜 ℤ, Nonempty (CochainComplex.KInjectiveResolution K)) :
    F.HasRightDerivedFunctor (HomotopyCategory.quasiIso 𝒜 (up ℤ)) := sorry

end CategoryTheory.Functor.KInjective

namespace CategoryTheory.Functor.RightDerived.Homotopy

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

universe w wA wB vA vB uA uB

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]

/-- The specified K-injective model unit is invertible on a K-injective input: its augmentation
is a quasi-isomorphism between K-injectives, hence a homotopy equivalence. -/
theorem modelUnit_isIso (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((Functor.KInjectiveModel.unit F).app I) := by
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{w} A
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{w} A
  letI : (R.obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A I
  let j : I ⟶ R.obj I := η.app I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff j).mp
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A I)
  letI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map (η.app I)) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  letI : IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map (η.app I)) := by
    change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map (η.app I)))
    infer_instance
  change IsIso (𝟙 _ ≫ (Functor.KInjectiveModel.ordinaryCochain F).map (η.app I) ≫
    (Functor.KInjectiveModel.fac F).inv.app I)
  infer_instance

variable [HasDerivedFunctor : (Functor.Homotopy.toDerived F).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso A (up ℤ))]

/-- The actual total-derived cochain unit is invertible on K-injectives. This is proved by
uniqueness against the specified K-injective model, without choosing a computation witness. -/
theorem cochainUnit_isIso (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((cochainUnit F).app I) := by
  letI hNative : (functor F).IsRightDerivedFunctor (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived F) (DerivedCategory.Qh (C := A))
      (HomotopyCategory.quasiIso A (up ℤ))
  let q := HomotopyCategory.quotient A (up ℤ)
  let T := Functor.KInjectiveModel.derived F
  let α := Functor.KInjectiveModel.Homotopy.unit F
  let e := Functor.rightDerivedUnique (RF := T) (RF' := functor F)
    (α := α) (α'₂ := unit F) (W := HomotopyCategory.quasiIso A (up ℤ))
  letI : IsIso ((Functor.KInjectiveModel.unit F).app I) := modelUnit_isIso F I
  haveI : IsIso (α.app (q.obj I)) := by
    change IsIso ((Functor.KInjectiveModel.Homotopy.unitOnCochains F).app I)
    dsimp only [Functor.KInjectiveModel.Homotopy.unitOnCochains,
      NatTrans.comp_app, Functor.associator_hom_app]
    infer_instance
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac T (functor F) α (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) (𝟙 _)) (q.obj I)
  have he : α.app (q.obj I) ≫ e.hom.app (DerivedCategory.Qh.obj (q.obj I)) =
      (unit F).app (q.obj I) := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using h
  haveI : IsIso ((unit F).app (q.obj I)) := by
    rw [← he]
    infer_instance
  haveI : IsIso ((Functor.whiskerLeft q (unit F)).app I) :=
    inferInstanceAs (IsIso ((unit F).app (q.obj I)))
  dsimp only [cochainUnit, NatTrans.comp_app]
  infer_instance

/-- Cohomology of the actual cochain unit is invertible on every K-injective view. -/
theorem cochainUnitHomology_isIso (I : CochainComplex A ℤ) [I.IsKInjective] (n : ℤ) :
    IsIso (cochainUnitHomology F I n) := by
  letI := cochainUnit_isIso F I
  dsimp only [cochainUnitHomology]
  infer_instance

end CategoryTheory.Functor.RightDerived.Homotopy
