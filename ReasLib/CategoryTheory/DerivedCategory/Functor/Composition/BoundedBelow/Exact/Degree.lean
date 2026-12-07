module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.RightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded right-derived degrees after an exact functor

An exact second functor does not contribute higher right-derived information.  This file packages
that principle first at the bounded-below derived-functor level and then degreewise.  The degree
comparison is assembled from the canonical composition comparison and the canonical homology
comparison for an exact functor; it does not choose an isomorphism from an `IsIsomorphic` witness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wA wBC vA vB vC uA uB uC

namespace CategoryTheory.Functor.RightDerived.Composition.BoundedBelow

-- Select Mathlib's proved injective derivability structure when forming the derived functors.
attribute [local instance 2000] Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wBC} B] [HasDerivedCategory.{wBC} C]
variable (F : A ⥤ B) [F.Additive] (G : B ⥤ₑ C)
variable [EnoughInjectives A] [EnoughInjectives B]

namespace ExactSecond

-- Pin pointwise existence to Mathlib's proved injective derivability structure as well.
local instance (priority := 3000) injectivePointwise
    {D : Type*} [Category* D] (H : HomotopyCategory.Plus A ⥤ D) :
    H.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A) :=
  (HomotopyCategory.Plus.localizerMorphism_derives H).hasPointwiseRightDerivedFunctor

set_option backward.isDefEq.respectTransparency false in
/-- The exact-second comparison is invertible using the injective derivability witnesses.
This specialization keeps its inverse certificate independent of deferred acyclic existence. -/
theorem comparison_isIso : IsIso (comparison F G.obj) := by
  have hG : (HomotopyCategory.Plus.quasiIso B).IsInvertedBy
      G.obj.toBoundedBelowDerived := by
    intro K L f hf
    have : IsIso (DerivedCategory.Plus.ι.map (G.obj.toBoundedBelowDerived.map f)) := by
      change IsIso ((Functor.Homotopy.toDerived G.obj).map f.hom)
      exact (Functor.RightDerived.Exact.isInvertedBy G.obj) _ hf
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  letI hunitG : IsIso (Functor.RightDerived.Bounded.unit G.obj) :=
    Functor.isIso_of_isRightDerivedFunctor_of_inverts
      (Functor.RightDerived.Bounded.functor G.obj) (Functor.RightDerived.Bounded.unit G.obj) hG
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  obtain ⟨Y, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage ((InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙
      (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)) K
  rw [← NatTrans.isIso_app_iff_of_iso (comparison F G.obj) e]
  let J := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj Y
  change IsIso ((comparison F G.obj).app (DerivedCategory.Plus.Qh.obj J))
  letI (n : ℤ) : Injective (J.obj.as.X n) := by dsimp [J]; infer_instance
  letI : IsIso ((Functor.RightDerived.Bounded.unit F).app J) := by
    dsimp only [Functor.RightDerived.Bounded.unit, Functor.RightDerived.Bounded.functor]
    infer_instance
  letI : IsIso ((Functor.RightDerived.Bounded.unit (F ⋙ G.obj)).app J) := by
    dsimp only [Functor.RightDerived.Bounded.unit, Functor.RightDerived.Bounded.functor]
    infer_instance
  have hfac :
      (Functor.RightDerived.Bounded.unit (F ⋙ G.obj)).app J ≫
        (comparison F G.obj).app (DerivedCategory.Plus.Qh.obj J) =
      (Functor.toBoundedBelowDerived.compIso F G.obj).hom.app J ≫
        (Functor.RightDerived.Bounded.unit G.obj).app (F.mapHomotopyCategoryPlus.obj J) ≫
        (Functor.RightDerived.Bounded.functor G.obj).map
          ((Functor.RightDerived.Bounded.unit F).app J) := by
    simp only [comparison, Functor.RightDerived.Composition.Localization.comparison,
      Functor.rightDerived_fac_app, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app,
      Category.comp_id]
    erw [Category.id_comp]
  letI : IsIso ((Functor.RightDerived.Bounded.unit (F ⋙ G.obj)).app J ≫
      (comparison F G.obj).app (DerivedCategory.Plus.Qh.obj J)) := by
    rw [hfac]
    exact IsIso.comp_isIso'
      ((Functor.toBoundedBelowDerived.compIso F G.obj).app J).isIso_hom
      (IsIso.comp_isIso'
        (NatIso.isIso_app_of_isIso (Functor.RightDerived.Bounded.unit G.obj) _)
        (Functor.map_isIso _ _))
  exact IsIso.of_isIso_comp_left
    ((Functor.RightDerived.Bounded.unit (F ⋙ G.obj)).app J) _


/-- If the second functor is exact, its direct action on `D⁺` identifies the two-stage derived
functor with the one-stage right-derived functor of the composite. -/
@[stacks 015M "bounded derived composition with an exact second functor"]
noncomputable def iso :
    Functor.RightDerived.Bounded.functor F ⋙
        ExactFunctor.Derived.Plus.functor G ≅
      Functor.RightDerived.Bounded.functor (F ⋙ G.obj) :=
  Functor.isoWhiskerLeft (Functor.RightDerived.Bounded.functor F)
      (ExactFunctor.Derived.Plus.rightDerivedIso G).symm ≪≫
    (@asIso _ _ _ _ (comparison F G.obj) (comparison_isIso F G)).symm

/-- The objectwise degree comparison for postcomposition by an exact functor.  Its first factor
commutes the exact action with homology; its second factor applies homology to the canonical
one-stage/two-stage derived comparison. -/
@[stacks 015M "degree comparison with an exact second functor"]
noncomputable def degreeAppIso (i : ℤ) (X : A) :
    G.obj.obj ((Functor.RightDerived.Bounded.degree F i).obj X) ≅
      (Functor.RightDerived.Bounded.degree (F ⋙ G.obj) i).obj X :=
  (ExactFunctor.Derived.Plus.homologyFunctorIso G i).symm.app
      ((Functor.RightDerived.Bounded.functor F).obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ≪≫
    (DerivedCategory.Plus.homologyFunctor C i).mapIso
      ((iso F G).app ((DerivedCategory.Plus.singleFunctor A 0).obj X))

set_option backward.isDefEq.respectTransparency false in
/-- The objectwise exact-second degree comparisons are natural in the input object. -/
@[stacks 015M "naturality of the exact-second degree comparison"]
theorem degreeAppIso_hom_naturality
    (i : ℤ) {X Y : A} (f : X ⟶ Y) :
    (Functor.RightDerived.Bounded.degree F i ⋙ G.obj).map f ≫
        (degreeAppIso F G i Y).hom =
      (degreeAppIso F G i X).hom ≫
        (Functor.RightDerived.Bounded.degree (F ⋙ G.obj) i).map f := by
  have h₁ := (ExactFunctor.Derived.Plus.homologyFunctorIso G i).inv.naturality
    ((Functor.RightDerived.Bounded.functor F).map
      ((DerivedCategory.Plus.singleFunctor A 0).map f))
  have h₂ := congrArg ((DerivedCategory.Plus.homologyFunctor C i).map)
    ((iso F G).hom.naturality ((DerivedCategory.Plus.singleFunctor A 0).map f))
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂
  simp only [degreeAppIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.RightDerived.Bounded.degree,
    Functor.RightDerived.degree, Functor.comp_map]
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

/-- Right-derived degrees commute canonically with postcomposition by an exact functor. -/
@[stacks 015M "right-derived degrees commute with an exact second functor"]
noncomputable def degreeIso (i : ℤ) :
    Functor.RightDerived.Bounded.degree F i ⋙ G.obj ≅
      Functor.RightDerived.Bounded.degree (F ⋙ G.obj) i :=
  NatIso.ofComponents (degreeAppIso F G i)
    (fun f ↦ degreeAppIso_hom_naturality F G i f)

end ExactSecond

end CategoryTheory.Functor.RightDerived.Composition.BoundedBelow
