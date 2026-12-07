module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Precompose
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Simplicial.TotalMorphism
public import ReasLib.CategoryTheory.Sites.Simplicial.Injective

/-!
# Derived mixed identity for a morphism of simplicial sites

A morphism of simplicial sites `α : C' ⟶ C` in the covariant presentation induces
abelian direct images `h_total,*` and `h_n,*`. Restriction along `g_n` commutes with
unbounded derived direct image: `(g'_n)⁻¹ ∘ R h_total,* ≅ R h_n,* ∘ g_n⁻¹` on
`D(Ab(C_total))`.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open ComplexShape
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

namespace CategoryTheory.Functor.RightDerived.Homotopy

universe uA vA wA uB vB wB uH vH κ

set_option backward.isDefEq.respectTransparency false in
/-- The cochain unit of a total right-derived functor is absolute under postcomposition.
This uses the K-injective model and descends its universal maps through the homotopy quotient. -/
theorem cochainPostcompose_isRightDerived
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
    [IsGrothendieckAbelian.{κ} A]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    {H : Type uH} [Category.{vH} H]
    (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (G : DerivedCategory B ⥤ H) :
    (functor F ⋙ G).IsRightDerivedFunctor
      (whiskerRight (cochainUnit F) G ≫ (associator DerivedCategory.Q (functor F) G).hom)
      (HomologicalComplex.quasiIso A (up ℤ)) := by
  let q := HomotopyCategory.quotient A (up ℤ)
  let L := DerivedCategory.Qh (C := A)
  let V := HomologicalComplex.homotopyEquivalences A (up ℤ)
  let W := HomotopyCategory.quasiIso A (up ℤ)
  let U := HomologicalComplex.quasiIso A (up ℤ)
  let β := whiskerRight (unit F) G ≫ (associator L (functor F) G).hom
  letI := Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (Functor.Homotopy.toDerived F) L W
  letI := Functor.KInjectiveModel.Homotopy.postcompose F (functor F) (unit F) G
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso A).symm
  letI := Composition.isRightDerivedFunctor_precomp q V L W U
    (Functor.Homotopy.toDerived F ⋙ G) (functor F ⋙ G) β
  let γ := (whiskerLeft q β ≫ (associator q L (functor F ⋙ G)).inv) ≫
    whiskerRight (DerivedCategory.quotientCompQhIso A).hom (functor F ⋙ G)
  letI hγ := Composition.isRightDerivedFunctor_of_iso_localization U
    (DerivedCategory.quotientCompQhIso A) _ _
    (whiskerLeft q β ≫ (associator q L (functor F ⋙ G)).inv)
  let e := isoWhiskerRight (Functor.Homotopy.cochainIso F).symm G ≪≫
    associator q (Functor.Homotopy.toDerived F) G
  refine ⟨(Functor.isLeftKanExtension_iff_of_iso₂
    (whiskerRight (cochainUnit F) G ≫ (associator DerivedCategory.Q (functor F) G).hom)
    γ e (Iso.refl _) ?_).mpr
      (Functor.IsRightDerivedFunctor.isLeftKanExtension _ γ U)⟩
  ext K
  simp only [γ, β, e, cochainUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp, Iso.refl_hom, NatTrans.id_app]
  dsimp only [q, L, Functor.comp_obj, Functor.comp_map]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  erw [G.map_id, Category.id_comp, Category.comp_id]

end CategoryTheory.Functor.RightDerived.Homotopy

namespace CategoryTheory.SimplicialSites

section Restriction

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

/-- Restriction of abelian sheaves along `ofStage C n` preserves finite limits. -/
instance stageRestrictAb_preservesFiniteLimits (n : SimplexCategory) :
    PreservesFiniteLimits (stageRestrict C J AddCommGrpCat.{w} n) :=
  by
    let F := stageRestrict C J AddCommGrpCat.{w} n
    let G := sheafToPresheaf (J n).toGrothendieck AddCommGrpCat.{w}
    letI : PreservesFiniteLimits (sheafToPresheaf (topology C J) AddCommGrpCat.{w}) :=
      inferInstance
    letI : PreservesFiniteLimits
        ((Functor.whiskeringLeft (C.obj n)ᵒᵖ (totalSite C)ᵒᵖ AddCommGrpCat.{w}).obj
          (ofStage C n).op) :=
      inferInstance
    letI : PreservesFiniteLimits
        (sheafToPresheaf (topology C J) AddCommGrpCat.{w} ⋙
          (Functor.whiskeringLeft (C.obj n)ᵒᵖ (totalSite C)ᵒᵖ AddCommGrpCat.{w}).obj
            (ofStage C n).op) :=
      comp_preservesFiniteLimits _ _
    letI : PreservesFiniteLimits (F ⋙ G) := by
      exact preservesFiniteLimits_of_natIso
        (Functor.sheafPushforwardContinuousCompSheafToPresheafIso
          (ofStage C n) AddCommGrpCat.{w} (J n).toGrothendieck (topology C J)).symm
    exact preservesFiniteLimits_of_reflects_of_preserves F G

/-- Restriction of abelian sheaves along `ofStage C n` preserves finite colimits. -/
instance stageRestrictAb_preservesFiniteColimits (n : SimplexCategory) :
    PreservesFiniteColimits (stageRestrict C J AddCommGrpCat.{w} n) :=
  sorry

variable [HasSheafify (topology C J) AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasDerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})]
variable [∀ n, HasDerivedCategory (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})]

/-- Restriction `g_n⁻¹` on unbounded derived categories of abelian sheaves. -/
abbrev derivedRestrict (n : SimplexCategory) :
    DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w}) :=
  (stageRestrict C J AddCommGrpCat.{w} n).mapDerivedCategory

end Restriction

variable {C C' : SimplexCategory ⥤ Cat.{v, u}}
variable (J : ∀ n, Precoverage (C.obj n)) (J' : ∀ n, Precoverage (C'.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J' n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C'.obj m)ᵒᵖ ⥤ Type w),
    ((C'.map φ).toFunctor).op.HasLeftKanExtension P]
variable [instC : IsMorphismDiagram C J] [instC' : IsMorphismDiagram C' J']
variable (α : C' ⟶ C)
variable [∀ n (P : (C'.obj n)ᵒᵖ ⥤ Type w), ((α.app n).toFunctor).op.HasLeftKanExtension P]
variable [hα : IsMorphism J J' α]
include instC instC' hα

variable [HasWeakSheafify (topology C J) (Type w)]
variable [HasWeakSheafify (topology C' J') (Type w)]
variable [HasSheafify (topology C J) (Type w)]
variable [HasSheafify (topology C' J') (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasSheafify (J' n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (C'.obj n)ᵒᵖ ⥤ Type w, (ofStage C' n).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (C'.obj n)ᵒᵖ ⥤ Type w, (ofStage C' n).op.HasPointwiseRightKanExtension P]
variable [∀ P : (totalSite C')ᵒᵖ ⥤ Type w, ((IsMorphism.totalFunctor α).op).HasLeftKanExtension P]

variable [HasSheafify (topology C J) AddCommGrpCat.{w}]
variable [HasSheafify (topology C' J') AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J' n).toGrothendieck AddCommGrpCat.{w}]
variable [HasDerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})]
variable [HasDerivedCategory (Sheaf (topology C' J') AddCommGrpCat.{w})]
variable [∀ n, HasDerivedCategory (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})]
variable [∀ n, HasDerivedCategory (Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w})]
variable [IsGrothendieckAbelian.{max u v} (Sheaf (topology C J) AddCommGrpCat.{w})]
variable [∀ n, IsGrothendieckAbelian.{max u v}
    (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})]

namespace IsMorphism

/-- The abelian direct image `h_total,*` of the total topos morphism. -/
abbrev totalPushforwardAb :
    Sheaf (topology C J) AddCommGrpCat.{w} ⥤
      Sheaf (topology C' J') AddCommGrpCat.{w} :=
  (totalFunctor α).sheafPushforwardContinuous AddCommGrpCat.{w}
    (topology C' J') (topology C J)

/-- The abelian direct image `h_n,*` of the degree-`n` morphism of topoi. -/
abbrev pushforwardAb (n : SimplexCategory) :
    Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w} ⥤
      Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w} :=
  (α.app n).toFunctor.sheafPushforwardContinuous AddCommGrpCat.{w}
    (J' n).toGrothendieck (J n).toGrothendieck

/-- The unbounded derived direct image `R h_total,*`. -/
def derivedTotal :
    DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf (topology C' J') AddCommGrpCat.{w}) :=
  Functor.RightDerived.Homotopy.functor
    (totalPushforwardAb J J' α :
      Sheaf (topology C J) AddCommGrpCat.{w} ⥤
        Sheaf (topology C' J') AddCommGrpCat.{w})

/-- Cochain-level unit of `R h_total,*`. -/
def derivedTotal_unit :
    (totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q :
          CochainComplex (Sheaf (topology C' J') AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf (topology C' J') AddCommGrpCat.{w})) ⟶
      (DerivedCategory.Q :
          CochainComplex (Sheaf (topology C J) AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})) ⋙
        derivedTotal J J' α :=
  Functor.RightDerived.Homotopy.cochainUnit
    (totalPushforwardAb J J' α :
      Sheaf (topology C J) AddCommGrpCat.{w} ⥤
        Sheaf (topology C' J') AddCommGrpCat.{w})

/-- The unbounded derived direct image `R h_n,*`. -/
def derivedPushforward (n : SimplexCategory) :
    DerivedCategory (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w}) :=
  Functor.RightDerived.Homotopy.functor
    (pushforwardAb J J' α n :
      Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w} ⥤
        Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w})

/-- Cochain-level unit of `R h_n,*`. -/
def derivedPushforward_unit (n : SimplexCategory) :
    (pushforwardAb J J' α n).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q :
          CochainComplex (Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w})) ⟶
      (DerivedCategory.Q :
          CochainComplex (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})) ⋙
        derivedPushforward J J' α n :=
  Functor.RightDerived.Homotopy.cochainUnit
    (pushforwardAb J J' α n :
      Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w} ⥤
        Sheaf ((J' n).toGrothendieck) AddCommGrpCat.{w})

/-- Continuous pushforward form of the underived abelian mixed identity:
`h_total,* ⋙ stageRestrict' ≅ stageRestrict ⋙ h_n,*`. -/
def abelianRestrictPushforward (n : SimplexCategory) :
    totalPushforwardAb J J' α ⋙ stageRestrict C' J' AddCommGrpCat.{w} n ≅
      stageRestrict C J AddCommGrpCat.{w} n ⋙ pushforwardAb J J' α n :=
  Functor.sheafPushforwardContinuousComp' (totalFunctor_comp_ofStage α n) AddCommGrpCat.{w}
      (J' n).toGrothendieck (topology C' J') (topology C J) ≪≫
    (Functor.sheafPushforwardContinuousComp ((α.app n).toFunctor) (ofStage C n)
      AddCommGrpCat.{w} (J' n).toGrothendieck (J n).toGrothendieck (topology C J)).symm

/-- Objectwise underived mixed identity on an abelian sheaf. -/
def abelianRestrictPushforward_obj (n : SimplexCategory)
    (K : Sheaf (topology C J) AddCommGrpCat.{w}) :
    (stageRestrict C' J' AddCommGrpCat.{w} n).obj
      ((totalPushforwardAb J J' α).obj K) ≅
      (pushforwardAb J J' α n).obj
        ((stageRestrict C J AddCommGrpCat.{w} n).obj K) :=
  (abelianRestrictPushforward J J' α n).app K

/-- Cochain-level form of the underived abelian mixed identity. -/
def abelianRestrictPushforward_cochain (n : SimplexCategory) :
    (totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ) ⋙
        (stageRestrict C' J' AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ) ≅
      (stageRestrict C J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ) ⋙
        (pushforwardAb J J' α n).mapHomologicalComplex (up ℤ) :=
  (Functor.mapHomologicalComplexCompIso
      (Iso.refl (totalPushforwardAb J J' α ⋙
        stageRestrict C' J' AddCommGrpCat.{w} n)) (up ℤ)).symm ≪≫
    NatIso.mapHomologicalComplex (abelianRestrictPushforward J J' α n) (up ℤ) ≪≫
    Functor.mapHomologicalComplexCompIso
      (Iso.refl (stageRestrict C J AddCommGrpCat.{w} n ⋙ pushforwardAb J J' α n))
      (up ℤ)

/-- Restriction after `R h_total,*` is a right-derived functor of the underived mixed
composite, using absoluteness of the K-injective right-derived model. -/
instance restrict_derivedPushforward_isRightDerived (n : SimplexCategory) :
    (derivedTotal J J' α ⋙ derivedRestrict C' J' n).IsRightDerivedFunctor
      ((Functor.associator
            ((stageRestrict C J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ))
            ((pushforwardAb J J' α n).mapHomologicalComplex (up ℤ))
            DerivedCategory.Q).inv ≫
        Functor.whiskerRight (abelianRestrictPushforward_cochain J J' α n).inv
          DerivedCategory.Q ≫
          (Functor.associator
                ((totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ))
                ((stageRestrict C' J' AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ))
                DerivedCategory.Q).hom ≫
            Functor.RightDerived.Composition.iteratedUnit (derivedTotal_unit J J' α)
              (stageRestrict C' J' AddCommGrpCat.{w} n).mapDerivedCategoryFactors.inv)
      (HomologicalComplex.quasiIso (Sheaf (topology C J) AddCommGrpCat.{w}) (up ℤ)) := by
  let P := (totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ)
  let U := (stageRestrict C' J' AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ)
  let D := (stageRestrict C J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ)
  let Q := (pushforwardAb J J' α n).mapHomologicalComplex (up ℤ)
  let G := derivedRestrict C' J' n
  let αP := derivedTotal_unit J J' α
  let β := Functor.whiskerRight αP G ≫
    (Functor.associator DerivedCategory.Q (derivedTotal J J' α) G).hom
  letI : (derivedTotal J J' α ⋙ G).IsRightDerivedFunctor β
      (HomologicalComplex.quasiIso (Sheaf (topology C J) AddCommGrpCat.{w}) (up ℤ)) := by
    exact Functor.RightDerived.Homotopy.cochainPostcompose_isRightDerived
      (totalPushforwardAb J J' α) G
  let e : D ⋙ (Q ⋙ DerivedCategory.Q) ≅
      (P ⋙ DerivedCategory.Q) ⋙ G :=
    (Functor.associator D Q DerivedCategory.Q).symm ≪≫
      Functor.isoWhiskerRight (abelianRestrictPushforward_cochain J J' α n).symm
        DerivedCategory.Q ≪≫
      Functor.associator P U DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft P
        (stageRestrict C' J' AddCommGrpCat.{w} n).mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator P DerivedCategory.Q G).symm
  refine ⟨(Functor.isLeftKanExtension_iff_of_iso₂ _ β e (Iso.refl _) ?_).mpr
    (Functor.IsRightDerivedFunctor.isLeftKanExtension _ β
      (HomologicalComplex.quasiIso (Sheaf (topology C J) AddCommGrpCat.{w}) (up ℤ)))⟩
  ext K
  simp only [β, e, Functor.RightDerived.Composition.iteratedUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, NatTrans.id_app]
  dsimp only [P, U, D, Q, G, αP, Functor.comp_obj, Functor.comp_map]
  simp only [Category.comp_id, Category.id_comp, Category.assoc]
  erw [Category.comp_id]
  rfl

/-- Compare the specified K-injective model with the canonical homotopy-source total
right-derived functor. -/
def derivedTotalModelIso :
    Functor.KInjectiveModel.derived (totalPushforwardAb J J' α) ≅ derivedTotal J J' α := by
  let H := totalPushforwardAb J J' α
  letI : (derivedTotal J J' α).IsRightDerivedFunctor
      (Functor.RightDerived.Homotopy.unit H)
      (HomotopyCategory.quasiIso _ (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived H) DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (up ℤ))
  exact Functor.rightDerivedUnique (RF := Functor.KInjectiveModel.derived H)
    (RF' := Functor.RightDerived.Homotopy.functor H)
    (α := Functor.KInjectiveModel.Homotopy.unit H)
    (α'₂ := Functor.RightDerived.Homotopy.unit H)
    (W := HomotopyCategory.quasiIso _ (up ℤ))

/-- The degreewise direct image uses the same native homotopy-source witness. -/
def derivedPushforwardModelIso (n : SimplexCategory) :
    Functor.KInjectiveModel.derived (pushforwardAb J J' α n) ≅
      derivedPushforward J J' α n := by
  let H := pushforwardAb J J' α n
  letI : (derivedPushforward J J' α n).IsRightDerivedFunctor
      (Functor.RightDerived.Homotopy.unit H)
      (HomotopyCategory.quasiIso _ (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived H) DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (up ℤ))
  exact Functor.rightDerivedUnique (RF := Functor.KInjectiveModel.derived H)
    (RF' := Functor.RightDerived.Homotopy.functor H)
    (α := Functor.KInjectiveModel.Homotopy.unit H)
    (α'₂ := Functor.RightDerived.Homotopy.unit H)
    (W := HomotopyCategory.quasiIso _ (up ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- The restricted source model is K-injective. Its specified replacement augmentation is
therefore a homotopy equivalence, which additive direct image preserves. -/
theorem restrictModel_acyclic (n : SimplexCategory)
    (K : CochainComplex (Sheaf (topology C J) AddCommGrpCat.{w}) ℤ) :
    QuasiIso (((pushforwardAb J J' α n).mapHomologicalComplex (up ℤ)).map
      ((CochainComplex.KInjectiveResolution.Construction.augmentation.{max u v}
        (Sheaf (J n).toGrothendieck AddCommGrpCat.{w})).app
        (((stageRestrict C J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement.{max u v}
            (Sheaf (topology C J) AddCommGrpCat.{w})).obj K)))) := by
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{max u v}
    (Sheaf (topology C J) AddCommGrpCat.{w})).obj K
  letI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K
  let U := stageRestrict C J AddCommGrpCat.{w} n
  let L := (U.mapHomologicalComplex (up ℤ)).obj I
  letI : CochainComplex.IsKInjective L := stageRestrict_isKInjective C J n I
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{max u v}
    (Sheaf (J n).toGrothendieck AddCommGrpCat.{w})
  letI : (R.obj L).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ L
  let a : L ⟶ R.obj L := (CochainComplex.KInjectiveResolution.Construction.augmentation.{max u v}
    (Sheaf (J n).toGrothendieck AddCommGrpCat.{w})).app L
  have ha : QuasiIso a :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ L
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff (K := L) (L := R.obj L) a).mp ha
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨(pushforwardAb J J' α n).mapHomotopyEquiv e,
      congrArg ((pushforwardAb J J' α n).mapHomologicalComplex _).map he⟩

/-- The mixed identity computed on the same actual K-injective source model.
Exact postcomposition, the underived mixed identity, and exact precomposition each retain
both displayed maps before localization descent. -/
def restrictDerivedModelIso (n : SimplexCategory) :
    derivedTotal J J' α ⋙ derivedRestrict C' J' n ≅
      derivedRestrict C J n ⋙ derivedPushforward J J' α n :=
  Functor.isoWhiskerRight (derivedTotalModelIso J J' α).symm
      (derivedRestrict C' J' n) ≪≫
    Functor.KInjectiveModel.mixedIso
      (totalPushforwardAb J J' α) (stageRestrict C' J' AddCommGrpCat.{w} n)
      (stageRestrict C J AddCommGrpCat.{w} n) (pushforwardAb J J' α n)
      (abelianRestrictPushforward J J' α n) (restrictModel_acyclic J J' α n) ≪≫
    Functor.isoWhiskerLeft (derivedRestrict C J n) (derivedPushforwardModelIso J J' α n)

/-- Derived mixed comparison `(g'_n)⁻¹ ∘ R h_total,* ⟶ R h_n,* ∘ g_n⁻¹`. -/
def restrict_derivedPushforward_hom (n : SimplexCategory) :
    derivedTotal J J' α ⋙ derivedRestrict C' J' n ⟶
      derivedRestrict C J n ⋙ derivedPushforward J J' α n :=
  Functor.RightDerived.Composition.squareOfIso
    (HomologicalComplex.quasiIso (Sheaf (topology C J) AddCommGrpCat.{w}) (up ℤ))
    (abelianRestrictPushforward_cochain J J' α n)
    (derivedTotal_unit J J' α)
    (stageRestrict C' J' AddCommGrpCat.{w} n).mapDerivedCategoryFactors.inv
    (stageRestrict C J AddCommGrpCat.{w} n).mapDerivedCategoryFactors.inv
    (derivedPushforward_unit J J' α n)

/-- Compatibility of the original universal-property comparison with the comparison
computed on the same K-injective model. -/
theorem restrictDerivedModelIso_hom (n : SimplexCategory) :
    (restrictDerivedModelIso J J' α n).hom = restrict_derivedPushforward_hom J J' α n :=
  sorry

/-- The original derived mixed comparison is invertible. -/
instance restrict_derivedPushforward_hom_isIso (n : SimplexCategory) :
    IsIso (restrict_derivedPushforward_hom J J' α n) := by
  rw [← restrictDerivedModelIso_hom J J' α n]
  infer_instance

/-- The mixed identity, with both maps computed on the same K-injective source model. -/
def restrict_derivedPushforward (n : SimplexCategory) :
    derivedTotal J J' α ⋙ derivedRestrict C' J' n ≅
      derivedRestrict C J n ⋙ derivedPushforward J J' α n where
  hom := restrict_derivedPushforward_hom J J' α n
  inv := (restrictDerivedModelIso J J' α n).inv
  hom_inv_id := by
    rw [← restrictDerivedModelIso_hom J J' α n]
    exact (restrictDerivedModelIso J J' α n).hom_inv_id
  inv_hom_id := by
    rw [← restrictDerivedModelIso_hom J J' α n]
    exact (restrictDerivedModelIso J J' α n).inv_hom_id

/-- The mixed identity retains the original comparison as its forward map. -/
@[simp]
theorem restrict_derivedPushforward_iso_hom (n : SimplexCategory) :
    (restrict_derivedPushforward J J' α n).hom = restrict_derivedPushforward_hom J J' α n :=
  rfl

/-- Its reverse map is the displayed K-injective model comparison. -/
@[simp]
theorem restrict_derivedPushforward_iso_inv (n : SimplexCategory) :
    (restrict_derivedPushforward J J' α n).inv = (restrictDerivedModelIso J J' α n).inv :=
  rfl

/-- Objectwise mixed identity `(g'_n)⁻¹ R h_total,* K ≅ R h_n,* g_n⁻¹ K`. -/
def restrict_derivedPushforward_obj (n : SimplexCategory)
    (K : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})) :
    (derivedRestrict C' J' n).obj ((derivedTotal J J' α).obj K) ≅
      (derivedPushforward J J' α n).obj ((derivedRestrict C J n).obj K) :=
  (restrict_derivedPushforward J J' α n).app K

end IsMorphism

end CategoryTheory.SimplicialSites
