module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Precompose
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialTotalMorphism
public import ReasLib.CategoryTheory.Sites.Grothendieck.Injective

/-!
# Derived mixed identity for a fiberwise morphism of simplicial sites

A morphism of simplicial sites `α : F ⟶ F'` in the fiberwise presentation induces
abelian direct images `h_total,*` and `h_n,*` as cocontinuous pushforwards. Restriction
along `g_n` commutes with unbounded derived direct image:
`(g'_n)⁻¹ ∘ R h_total,* ≅ R h_n,* ∘ g_n⁻¹` on `D(Ab(C_total))`.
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
theorem cochainPostcompose_isRightDerived_grothendieck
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
  letI := Functor.RightDerived.Composition.isRightDerivedFunctor_precomp_total q V L W U
    (Functor.Homotopy.toDerived F ⋙ G) (functor F ⋙ G) β
  let γ := (whiskerLeft q β ≫ (associator q L (functor F ⋙ G)).inv) ≫
    whiskerRight (DerivedCategory.quotientCompQhIso A).hom (functor F ⋙ G)
  letI hγ := Functor.RightDerived.Composition.isRightDerivedFunctor_of_iso_localization_total U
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

namespace CategoryTheory.Grothendieck

section Restriction

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]

/-- Restriction of abelian sheaves along `ι F (op n)` preserves finite limits. -/
instance fiberRestrictAb_preservesFiniteLimits (n : SimplexCategory) :
    PreservesFiniteLimits (fiberRestrict F J AddCommGrpCat.{w} n) :=
  sorry

/-- Restriction of abelian sheaves along `ι F (op n)` preserves finite colimits. -/
instance fiberRestrictAb_preservesFiniteColimits (n : SimplexCategory) :
    PreservesFiniteColimits (fiberRestrict F J AddCommGrpCat.{w} n) :=
  sorry

variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
variable [HasDerivedCategory (Sheaf (topology F J) AddCommGrpCat.{w})]
variable [∀ n, HasDerivedCategory (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w})]

/-- Restriction `g_n⁻¹` on unbounded derived categories of abelian sheaves. -/
abbrev derivedRestrict (n : SimplexCategory) :
    DerivedCategory (Sheaf (topology F J) AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) :=
  (fiberRestrict F J AddCommGrpCat.{w} n).mapDerivedCategory

end Restriction

variable {F F' : SimplicialObject Cat.{v, u}}
variable (J : ∀ n, Precoverage (F.obj n)) (J' : ∀ n, Precoverage (F'.obj n))
variable [instF : IsFiberwiseSite F J] [instF' : IsFiberwiseSite F' J']
variable (α : F ⟶ F')
variable [hα : IsFiberwiseMorphism J J' α]
include instF instF' hα

variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasSheafify (J' n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [HasSheafify (topology F' J') (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [HasWeakSheafify (topology F' J') (Type w)]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (F'.obj (op n))ᵒᵖ ⥤ Type w, (ι F' (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F'.obj (op n))ᵒᵖ ⥤ Type w, (ι F' (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n (P : (F.obj n)ᵒᵖ ⥤ Type w),
    ((α.app n).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ P : (Grothendieck F)ᵒᵖ ⥤ Type w,
    (Grothendieck.map α).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
    ((α.app (op n)).toFunctor ⋙ ι F' (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
    (ι F (op n) ⋙ Grothendieck.map α).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J' n).toGrothendieck (Type w)]

variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F' J') AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J' n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F'.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F' (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n (P : (F.obj n)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((α.app n).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ P : (Grothendieck F)ᵒᵖ ⥤ AddCommGrpCat.{w},
    (Grothendieck.map α).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    ((α.app (op n)).toFunctor ⋙ ι F' (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n) ⋙ Grothendieck.map α).op.HasPointwiseRightKanExtension P]
variable [HasDerivedCategory (Sheaf (topology F J) AddCommGrpCat.{w})]
variable [HasDerivedCategory (Sheaf (topology F' J') AddCommGrpCat.{w})]
variable [∀ n, HasDerivedCategory (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w})]
variable [∀ n, HasDerivedCategory (Sheaf ((J' (op n)).toGrothendieck) AddCommGrpCat.{w})]
variable [IsGrothendieckAbelian.{max u v} (Sheaf (topology F J) AddCommGrpCat.{w})]
variable [∀ n, IsGrothendieckAbelian.{max u v}
    (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w})]

namespace IsFiberwiseMorphism

/-- The abelian direct image `h_total,*` of the total topos morphism. -/
abbrev totalPushforwardAb :
    Sheaf (topology F J) AddCommGrpCat.{w} ⥤
      Sheaf (topology F' J') AddCommGrpCat.{w} :=
  (Grothendieck.map α).sheafPushforwardCocontinuous AddCommGrpCat.{w}
    (topology F J) (topology F' J')

/-- The abelian direct image `h_n,*` of the degree-`n` morphism of topoi. -/
abbrev pushforwardAb (n : SimplexCategory) :
    Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w} ⥤
      Sheaf ((J' (op n)).toGrothendieck) AddCommGrpCat.{w} :=
  (α.app (op n)).toFunctor.sheafPushforwardCocontinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck (J' (op n)).toGrothendieck

/-- Abelian total direct image is additive. -/
instance totalPushforwardAb_additive :
    (totalPushforwardAb J J' α).Additive :=
  sorry

/-- Abelian degree-`n` direct image is additive. -/
instance pushforwardAb_additive (n : SimplexCategory) :
    (pushforwardAb J J' α n).Additive :=
  sorry

/-- Cocontinuous pushforward comparison of the site square `ιCompMap` on abelian sheaves. -/
def totalFunctor_comp_ι_pushforwardAb (n : SimplexCategory) :
    (ι F (op n)).sheafPushforwardCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (topology F J) ⋙
      (Grothendieck.map α).sheafPushforwardCocontinuous AddCommGrpCat.{w}
        (topology F J) (topology F' J') ≅
      ((α.app (op n)).toFunctor).sheafPushforwardCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (J' (op n)).toGrothendieck ⋙
      (ι F' (op n)).sheafPushforwardCocontinuous AddCommGrpCat.{w}
        (J' (op n)).toGrothendieck (topology F' J') :=
  Functor.sheafPushforwardCocontinuousComp'
      (J (op n)).toGrothendieck (topology F J) (topology F' J')
      (ι F (op n)) (Grothendieck.map α) (Grothendieck.ιCompMap α (op n)) ≪≫
    (Functor.sheafPushforwardCocontinuousComp'
      (J (op n)).toGrothendieck (J' (op n)).toGrothendieck (topology F' J')
      ((α.app (op n)).toFunctor) (ι F' (op n)) (Iso.refl _)).symm

/-- Mate of the cocontinuous abelian pushforward square along `g_n` and `g'_n`. -/
def abelianRestrictPushforward_hom (n : SimplexCategory) :
    totalPushforwardAb J J' α ⋙ fiberRestrict F' J' AddCommGrpCat.{w} n ⟶
      fiberRestrict F J AddCommGrpCat.{w} n ⋙ pushforwardAb J J' α n :=
  (mateEquiv
      ((ι F (op n)).sheafAdjunctionCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (topology F J))
      ((ι F' (op n)).sheafAdjunctionCocontinuous AddCommGrpCat.{w}
        (J' (op n)).toGrothendieck (topology F' J'))).symm
    (totalFunctor_comp_ι_pushforwardAb J J' α n).hom

/-- Explicit inverse of the abelian mixed comparison, induced by the comma-cone lift. -/
def abelianRestrictPushforward_inverse (n : SimplexCategory) :
    fiberRestrict F J AddCommGrpCat.{w} n ⋙ pushforwardAb J J' α n ⟶
      totalPushforwardAb J J' α ⋙ fiberRestrict F' J' AddCommGrpCat.{w} n :=
  fiberRestrictPushforwardInverse α n J J'

/-- The explicit abelian comma-cone lift is inverse to the mixed mate. -/
theorem abelianRestrictPushforward_inverse_laws (n : SimplexCategory) :
    abelianRestrictPushforward_hom J J' α n ≫
        abelianRestrictPushforward_inverse J J' α n = 𝟙 _ ∧
      abelianRestrictPushforward_inverse J J' α n ≫
        abelianRestrictPushforward_hom J J' α n = 𝟙 _ := by
  sorry

/-- The underived abelian mixed identity, with explicit inverse. -/
def abelianRestrictPushforward (n : SimplexCategory) :
    totalPushforwardAb J J' α ⋙ fiberRestrict F' J' AddCommGrpCat.{w} n ≅
      fiberRestrict F J AddCommGrpCat.{w} n ⋙ pushforwardAb J J' α n where
  hom := abelianRestrictPushforward_hom J J' α n
  inv := abelianRestrictPushforward_inverse J J' α n
  hom_inv_id := (abelianRestrictPushforward_inverse_laws J J' α n).1
  inv_hom_id := (abelianRestrictPushforward_inverse_laws J J' α n).2

/-- The abelian mixed mate is invertible, with the displayed inverse. -/
instance abelianRestrictPushforward_hom_isIso (n : SimplexCategory) :
    IsIso (abelianRestrictPushforward_hom J J' α n) :=
  (abelianRestrictPushforward J J' α n).isIso_hom

/-- Objectwise underived mixed identity on an abelian sheaf. -/
def abelianRestrictPushforward_obj (n : SimplexCategory)
    (K : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (fiberRestrict F' J' AddCommGrpCat.{w} n).obj
      ((totalPushforwardAb J J' α).obj K) ≅
      (pushforwardAb J J' α n).obj
        ((fiberRestrict F J AddCommGrpCat.{w} n).obj K) :=
  (abelianRestrictPushforward J J' α n).app K

/-- Cochain-level form of the underived abelian mixed identity. -/
def abelianRestrictPushforward_cochain (n : SimplexCategory) :
    (totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ) ⋙
        (fiberRestrict F' J' AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ) ≅
      (fiberRestrict F J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ) ⋙
        (pushforwardAb J J' α n).mapHomologicalComplex (up ℤ) :=
  (Functor.mapHomologicalComplexCompIso
      (Iso.refl (totalPushforwardAb J J' α ⋙
        fiberRestrict F' J' AddCommGrpCat.{w} n)) (up ℤ)).symm ≪≫
    NatIso.mapHomologicalComplex (abelianRestrictPushforward J J' α n) (up ℤ) ≪≫
    Functor.mapHomologicalComplexCompIso
      (Iso.refl (fiberRestrict F J AddCommGrpCat.{w} n ⋙ pushforwardAb J J' α n))
      (up ℤ)

/-- The unbounded derived direct image `R h_total,*`. -/
def derivedTotal :
    DerivedCategory (Sheaf (topology F J) AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf (topology F' J') AddCommGrpCat.{w}) :=
  Functor.RightDerived.Homotopy.functor
    (totalPushforwardAb J J' α :
      Sheaf (topology F J) AddCommGrpCat.{w} ⥤
        Sheaf (topology F' J') AddCommGrpCat.{w})

/-- Cochain-level unit of `R h_total,*`. -/
def derivedTotal_unit :
    (totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q :
          CochainComplex (Sheaf (topology F' J') AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf (topology F' J') AddCommGrpCat.{w})) ⟶
      (DerivedCategory.Q :
          CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf (topology F J) AddCommGrpCat.{w})) ⋙
        derivedTotal J J' α :=
  Functor.RightDerived.Homotopy.cochainUnit
    (totalPushforwardAb J J' α :
      Sheaf (topology F J) AddCommGrpCat.{w} ⥤
        Sheaf (topology F' J') AddCommGrpCat.{w})

/-- The unbounded derived direct image `R h_n,*`. -/
def derivedPushforward (n : SimplexCategory) :
    DerivedCategory (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf ((J' (op n)).toGrothendieck) AddCommGrpCat.{w}) :=
  Functor.RightDerived.Homotopy.functor
    (pushforwardAb J J' α n :
      Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w} ⥤
        Sheaf ((J' (op n)).toGrothendieck) AddCommGrpCat.{w})

/-- Cochain-level unit of `R h_n,*`. -/
def derivedPushforward_unit (n : SimplexCategory) :
    (pushforwardAb J J' α n).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q :
          CochainComplex (Sheaf ((J' (op n)).toGrothendieck) AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf ((J' (op n)).toGrothendieck) AddCommGrpCat.{w})) ⟶
      (DerivedCategory.Q :
          CochainComplex (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) ℤ ⥤
            DerivedCategory (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w})) ⋙
        derivedPushforward J J' α n :=
  Functor.RightDerived.Homotopy.cochainUnit
    (pushforwardAb J J' α n :
      Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w} ⥤
        Sheaf ((J' (op n)).toGrothendieck) AddCommGrpCat.{w})

/-- Restriction after `R h_total,*` is a right-derived functor of the underived mixed
composite. -/
instance restrict_derivedPushforward_isRightDerived (n : SimplexCategory) :
    (derivedTotal J J' α ⋙ derivedRestrict F' J' n).IsRightDerivedFunctor
      ((Functor.associator
            ((fiberRestrict F J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ))
            ((pushforwardAb J J' α n).mapHomologicalComplex (up ℤ))
            DerivedCategory.Q).inv ≫
        Functor.whiskerRight (abelianRestrictPushforward_cochain J J' α n).inv
          DerivedCategory.Q ≫
          (Functor.associator
                ((totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ))
                ((fiberRestrict F' J' AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ))
                DerivedCategory.Q).hom ≫
            Functor.RightDerived.Composition.iteratedUnit (derivedTotal_unit J J' α)
              (fiberRestrict F' J' AddCommGrpCat.{w} n).mapDerivedCategoryFactors.inv)
      (HomologicalComplex.quasiIso (Sheaf (topology F J) AddCommGrpCat.{w}) (up ℤ)) :=
by
  let P := (totalPushforwardAb J J' α).mapHomologicalComplex (up ℤ)
  let U := (fiberRestrict F' J' AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ)
  let D := (fiberRestrict F J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ)
  let Q := (pushforwardAb J J' α n).mapHomologicalComplex (up ℤ)
  let G := derivedRestrict F' J' n
  let αP := derivedTotal_unit J J' α
  let β := Functor.whiskerRight αP G ≫
    (Functor.associator DerivedCategory.Q (derivedTotal J J' α) G).hom
  letI : (derivedTotal J J' α ⋙ G).IsRightDerivedFunctor β
      (HomologicalComplex.quasiIso (Sheaf (topology F J) AddCommGrpCat.{w}) (up ℤ)) := by
    exact Functor.RightDerived.Homotopy.cochainPostcompose_isRightDerived_grothendieck
      (totalPushforwardAb J J' α) G
  let e : D ⋙ (Q ⋙ DerivedCategory.Q) ≅
      (P ⋙ DerivedCategory.Q) ⋙ G :=
    (Functor.associator D Q DerivedCategory.Q).symm ≪≫
      Functor.isoWhiskerRight (abelianRestrictPushforward_cochain J J' α n).symm
        DerivedCategory.Q ≪≫
      Functor.associator P U DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft P
        (fiberRestrict F' J' AddCommGrpCat.{w} n).mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator P DerivedCategory.Q G).symm
  refine ⟨(Functor.isLeftKanExtension_iff_of_iso₂ _ β e (Iso.refl _) ?_).mpr
    (Functor.IsRightDerivedFunctor.isLeftKanExtension _ β
      (HomologicalComplex.quasiIso (Sheaf (topology F J) AddCommGrpCat.{w}) (up ℤ)))⟩
  ext K
  simp only [β, e, Functor.RightDerived.Composition.iteratedUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, NatTrans.id_app]
  dsimp only [P, U, D, Q, G, αP, Functor.comp_obj, Functor.comp_map]
  simp only [Category.comp_id, Category.id_comp, Category.assoc]
  erw [Category.comp_id]
  rfl

/-- The canonical homotopy-source total derived functor retains the explicitly constructed
K-injective universal witness, rather than the admitted cochain universal property. -/
def derivedTotalModelIso :
    Functor.KInjectiveModel.derived (totalPushforwardAb J J' α) ≅ derivedTotal J J' α := by
  let H := totalPushforwardAb J J' α
  letI : (derivedTotal J J' α).IsRightDerivedFunctor
      (Functor.RightDerived.Homotopy.unit H)
      (HomotopyCategory.quasiIso _ (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived H) DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (up ℤ))
  exact Functor.KInjectiveModel.Homotopy.isoOfModel H _
    (Functor.RightDerived.Homotopy.unit H)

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
  exact Functor.KInjectiveModel.Homotopy.isoOfModel H _
    (Functor.RightDerived.Homotopy.unit H)

set_option backward.isDefEq.respectTransparency false in
/-- The restricted source model is K-injective. Its specified replacement augmentation is
therefore a homotopy equivalence, which additive direct image preserves. -/
theorem restrictModel_acyclic (n : SimplexCategory)
    (K : CochainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℤ) :
    QuasiIso (((pushforwardAb J J' α n).mapHomologicalComplex (up ℤ)).map
      ((CochainComplex.KInjectiveResolution.Construction.augmentation.{max u v}
        (Sheaf (J (op n)).toGrothendieck AddCommGrpCat.{w})).app
        (((fiberRestrict F J AddCommGrpCat.{w} n).mapHomologicalComplex (up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement.{max u v}
            (Sheaf (topology F J) AddCommGrpCat.{w})).obj K)))) := by
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{max u v}
    (Sheaf (topology F J) AddCommGrpCat.{w})).obj K
  letI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K
  let U := fiberRestrict F J AddCommGrpCat.{w} n
  let L := (U.mapHomologicalComplex (up ℤ)).obj I
  letI : CochainComplex.IsKInjective L := fiberRestrict_isKInjective F J n I
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{max u v}
    (Sheaf (J (op n)).toGrothendieck AddCommGrpCat.{w})
  letI : (R.obj L).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ L
  let a : L ⟶ R.obj L := (CochainComplex.KInjectiveResolution.Construction.augmentation.{max u v}
    (Sheaf (J (op n)).toGrothendieck AddCommGrpCat.{w})).app L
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
    derivedTotal J J' α ⋙ derivedRestrict F' J' n ≅
      derivedRestrict F J n ⋙ derivedPushforward J J' α n :=
  Functor.isoWhiskerRight (derivedTotalModelIso J J' α).symm
      (derivedRestrict F' J' n) ≪≫
    Functor.KInjectiveModel.mixedIso
      (totalPushforwardAb J J' α) (fiberRestrict F' J' AddCommGrpCat.{w} n)
      (fiberRestrict F J AddCommGrpCat.{w} n) (pushforwardAb J J' α n)
      (abelianRestrictPushforward J J' α n) (restrictModel_acyclic J J' α n) ≪≫
    Functor.isoWhiskerLeft (derivedRestrict F J n) (derivedPushforwardModelIso J J' α n)

/-- Derived mixed comparison, computed by restricting the specified source K-injective
model and applying the underived mixed comparison degreewise. -/
def restrict_derivedPushforward_hom (n : SimplexCategory) :
    derivedTotal J J' α ⋙ derivedRestrict F' J' n ⟶
      derivedRestrict F J n ⋙ derivedPushforward J J' α n :=
  (restrictDerivedModelIso J J' α n).hom

/-- The derived mixed comparison is invertible with its displayed model inverse. -/
instance restrict_derivedPushforward_hom_isIso (n : SimplexCategory) :
    IsIso (restrict_derivedPushforward_hom J J' α n) :=
  (restrictDerivedModelIso J J' α n).isIso_hom

/-- The mixed identity `(g'_n)⁻¹ ∘ R h_total,* ≅ R h_n,* ∘ g_n⁻¹`.
Both directions come from the same actual K-injective source model. -/
def restrict_derivedPushforward (n : SimplexCategory) :
    derivedTotal J J' α ⋙ derivedRestrict F' J' n ≅
      derivedRestrict F J n ⋙ derivedPushforward J J' α n :=
  restrictDerivedModelIso J J' α n

/-- Objectwise mixed identity `(g'_n)⁻¹ R h_total,* K ≅ R h_n,* g_n⁻¹ K`. -/
def restrict_derivedPushforward_obj (n : SimplexCategory)
    (K : DerivedCategory (Sheaf (topology F J) AddCommGrpCat.{w})) :
    (derivedRestrict F' J' n).obj ((derivedTotal J J' α).obj K) ≅
      (derivedPushforward J J' α n).obj ((derivedRestrict F J n).obj K) :=
  (restrict_derivedPushforward J J' α n).app K

end IsFiberwiseMorphism

end CategoryTheory.Grothendieck
