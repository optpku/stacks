module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.Functor.Derived.Exact.Cochain
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
import Mathlib.Tactic.CrossRefAttribute

/-!
# Total right derivation after an exact functor

This leaf compares the total right-derived functor of `F.obj ⋙ G` with the composite of the
derived functor of an exact `F` and the total right-derived functor of `G`. The comparison is an
isomorphism under a resolving computation criterion. Preservation of injective objects alone
does not suffice for unbounded complexes.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

noncomputable section

universe uA vA wA uB vB wB uC vC wC κA κB

namespace CategoryTheory.Functor.RightDerived.Cochain.ExactFirst

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- The cochain-level localization of a composite agrees with first applying the exact functor
on complexes and then applying the cochain-level localization of the second functor. -/
@[stacks 05T2 "cochain comparison for an exact first functor"]
noncomputable def toIteratedIso
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive] :
    RightDerived.Cochain.toDerived (F.obj ⋙ G) ≅
      F.obj.mapHomologicalComplex (up ℤ) ⋙ RightDerived.Cochain.toDerived G :=
  Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F.obj ⋙ G)) (up ℤ)).symm
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C) ≪≫
    Functor.associator _ _ _

/-- The right-derived unit obtained by first deriving an exact functor and then deriving the
second functor. -/
@[stacks 05T2 "iterated unit for an exact first functor"]
noncomputable def unit
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive]
    [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso B (up ℤ))] :
    RightDerived.Cochain.toDerived (F.obj ⋙ G) ⟶
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) ⋙
        (F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G) :=
  (toIteratedIso F G).hom ≫
    RightDerived.Composition.iteratedUnit
      F.obj.mapDerivedCategoryFactors.inv (RightDerived.Cochain.unit G)

/-- The canonical composition comparison exists without any preservation of injectives.
Its direction is from the derived composite to the iterated model (Stacks 05T2). -/
@[stacks 05T2 "canonical exact-first comparison"]
noncomputable def comparison
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive]
    [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso B (up ℤ))]
    [(RightDerived.Cochain.toDerived (F.obj ⋙ G)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ))] :
    RightDerived.Cochain.functor (F.obj ⋙ G) ⟶
      F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G :=
  (RightDerived.Cochain.functor (F.obj ⋙ G)).rightDerivedDesc
    (RightDerived.Cochain.unit (F.obj ⋙ G))
    (HomologicalComplex.quasiIso A (up ℤ))
    (F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G) (unit F G)

/-- The comparison is characterized by factoring the actual composite unit. -/
@[reassoc (attr := simp)]
theorem comparison_fac
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive]
    [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso B (up ℤ))]
    [(RightDerived.Cochain.toDerived (F.obj ⋙ G)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ))] :
    RightDerived.Cochain.unit (F.obj ⋙ G) ≫
      Functor.whiskerLeft DerivedCategory.Q (comparison F G) = unit F G :=
  (RightDerived.Cochain.functor (F.obj ⋙ G)).rightDerived_fac _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- A resolving class on which both specified units compute makes the iterated model a
right-derived functor. This is a computation hypothesis, not an injective-object criterion. -/
@[stacks 05T2 "exact-first iterated model on a resolving computation class"]
theorem isRightDerived
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive]
    [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso B (up ℤ))]
    [(RightDerived.Cochain.toDerived (F.obj ⋙ G)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ))]
    (P : CochainComplex A ℤ → Prop)
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (I : CochainComplex A ℤ) (s : K ⟶ I), QuasiIso s ∧ P I)
    (hcomp : ∀ I, P I → IsIso ((RightDerived.Cochain.unit (F.obj ⋙ G)).app I))
    (hiter : ∀ I, P I → IsIso ((unit F G).app I)) :
    (F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G).IsRightDerivedFunctor
      (unit F G) (HomologicalComplex.quasiIso A (up ℤ)) := by
  apply (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (RightDerived.Cochain.functor (F.obj ⋙ G))
    (RightDerived.Cochain.unit (F.obj ⋙ G)) _ _ _).2
  change IsIso (comparison F G)
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) X
  obtain ⟨I, s, hs, hI⟩ := hres K
  letI := hs
  letI := hcomp I hI
  letI := hiter I hI
  have hfac := NatTrans.congr_app (comparison_fac F G) I
  change (RightDerived.Cochain.unit (F.obj ⋙ G)).app I ≫
    (comparison F G).app (DerivedCategory.Q.obj I) = (unit F G).app I at hfac
  haveI : IsIso ((comparison F G).app (DerivedCategory.Q.obj I)) := by
    haveI : IsIso ((RightDerived.Cochain.unit (F.obj ⋙ G)).app I ≫
        (comparison F G).app (DerivedCategory.Q.obj I)) := by
      exact hfac.symm ▸ hiter I hI
    exact IsIso.of_isIso_comp_left ((RightDerived.Cochain.unit (F.obj ⋙ G)).app I) _
  rw [NatTrans.isIso_app_iff_of_iso (comparison F G) e.symm]
  rw [NatTrans.isIso_app_iff_of_iso (comparison F G) (asIso (DerivedCategory.Q.map s))]
  infer_instance

/-- Uniqueness compares the iterated model with the derived composite under the same
resolving computation hypotheses as `isRightDerived`. -/
@[stacks 05T2 "total right derivation after an exact functor with computation hypotheses"]
noncomputable def iso
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive]
    [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso B (up ℤ))]
    [(RightDerived.Cochain.toDerived (F.obj ⋙ G)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ))]
    (P : CochainComplex A ℤ → Prop)
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (I : CochainComplex A ℤ) (s : K ⟶ I), QuasiIso s ∧ P I)
    (hcomp : ∀ I, P I → IsIso ((RightDerived.Cochain.unit (F.obj ⋙ G)).app I))
    (hiter : ∀ I, P I → IsIso ((unit F G).app I)) :
    F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G ≅
      RightDerived.Cochain.functor (F.obj ⋙ G) := by
  letI := isRightDerived F G P hres hcomp hiter
  exact RightDerived.natIsoOfIso
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)
    (HomologicalComplex.quasiIso A (up ℤ))
    (unit F G) (RightDerived.Cochain.unit (F.obj ⋙ G)) (Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
/-- The supplied cochain-level unit computes on K-injectives in a Grothendieck source,
by uniqueness against the actual K-injective model. -/
theorem cochainUnit_isIso_of_isKInjective
    [IsGrothendieckAbelian.{κA} A]
    (H : A ⥤ C) [H.Additive]
    [(RightDerived.Cochain.toDerived H).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ))]
    (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((RightDerived.Cochain.unit H).app I) := by
  let T := Functor.KInjectiveModel.derived.{κA} H
  let α := Functor.KInjectiveModel.unit.{κA} H
  let e := Functor.rightDerivedUnique (RF := T) (RF' := RightDerived.Cochain.functor H)
    (α := α) (α'₂ := RightDerived.Cochain.unit H)
    (W := HomologicalComplex.quasiIso A (up ℤ))
  letI : IsIso (α.app I) := RightDerived.Homotopy.modelUnit_isIso H I
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac T (RightDerived.Cochain.functor H) α
      (RightDerived.Cochain.unit H) (HomologicalComplex.quasiIso A (up ℤ)) (𝟙 _)) I
  have he : α.app I ≫ e.hom.app (DerivedCategory.Q.obj I) =
      (RightDerived.Cochain.unit H).app I := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using h
  rw [← he]
  infer_instance

/-- A concrete unbounded sufficient condition: the source and intermediate categories admit
Grothendieck K-injective resolutions and the exact functor preserves K-injective complexes. -/
noncomputable def isoOfPreservesKInjectives
    [IsGrothendieckAbelian.{κA} A] [IsGrothendieckAbelian.{κB} B]
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive]
    [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso B (up ℤ))]
    [(RightDerived.Cochain.toDerived (F.obj ⋙ G)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ))]
    (hF : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.obj.mapHomologicalComplex (up ℤ)).obj I)) :
    F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G ≅
      RightDerived.Cochain.functor (F.obj ⋙ G) := by
  apply iso F G (fun I => I.IsKInjective)
  · intro K
    exact ⟨(CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K,
      (CochainComplex.KInjectiveResolution.Construction.augmentation.{κA} A).app K,
      CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A K,
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A K⟩
  · intro I hI
    letI := hI
    exact cochainUnit_isIso_of_isKInjective (F.obj ⋙ G) I
  · intro I hI
    letI := hF I hI
    let αG : (RightDerived.Cochain.toDerived G :
        CochainComplex B ℤ ⥤ DerivedCategory.{wC} C) ⟶
        (DerivedCategory.Q : CochainComplex B ℤ ⥤ DerivedCategory.{wB} B) ⋙
          RightDerived.Cochain.functor G := RightDerived.Cochain.unit G
    letI hG : IsIso (αG.app ((F.obj.mapHomologicalComplex (up ℤ)).obj I)) :=
      cochainUnit_isIso_of_isKInjective G _
    let e : (RightDerived.Cochain.toDerived (F.obj ⋙ G) :
        CochainComplex A ℤ ⥤ DerivedCategory.{wC} C).obj I ≅
        (F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G).obj
          (DerivedCategory.Q.obj I) :=
      (toIteratedIso F G).app I ≪≫
      @asIso _ _ _ _ (αG.app ((F.obj.mapHomologicalComplex (up ℤ)).obj I)) hG ≪≫
      (RightDerived.Cochain.functor G).mapIso (F.obj.mapDerivedCategoryFactors.symm.app I)
    simp only [unit, NatTrans.comp_app, RightDerived.Composition.iteratedUnit_app]
    change IsIso e.hom
    infer_instance

end CategoryTheory.Functor.RightDerived.Cochain.ExactFirst
