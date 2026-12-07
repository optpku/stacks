module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Identity
public import ReasLib.CategoryTheory.Functor.Exactness.Composition.Coherence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence of exact functors on derived categories

The canonical identity and composition comparisons for passage to derived
categories satisfy the associativity and unit laws of a pseudofunctor.  The
laws are stated as equalities of natural isomorphisms, so downstream code can
use them at the functor level or evaluate them on any object.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.ExactFunctor.MapDerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]
variable {D : Type u₄} [Category.{v₄} D] [Abelian D] [HasDerivedCategory.{w₄} D]

set_option backward.isDefEq.respectTransparency false in
private theorem compFactors_inv_app (F : A ⥤ₑ B) (G : B ⥤ₑ C)
    (K : CochainComplex A ℤ) :
    (compFactors F G).inv.app K =
      G.obj.mapDerivedCategoryFactors.inv.app
          ((F.obj.mapHomologicalComplex (up ℤ)).obj K) ≫
        G.mapDerivedCategory.map (F.obj.mapDerivedCategoryFactors.inv.app K) := by
  change (((((DerivedCategory.Q.map (𝟙 _) ≫ 𝟙 _) ≫
    G.obj.mapDerivedCategoryFactors.inv.app
      ((F.obj.mapHomologicalComplex (up ℤ)).obj K)) ≫ 𝟙 _) ≫
    G.mapDerivedCategory.map (F.obj.mapDerivedCategoryFactors.inv.app K)) ≫ 𝟙 _) = _
  simp +instances only [Functor.map_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem idComparison_hom_app_Q (K : CochainComplex A ℤ) :
    (idFunctorIso A).hom.app (DerivedCategory.Q.obj K) =
      (ExactFunctor.id A).obj.mapDerivedCategoryFactors.hom.app K ≫
        (idFactors A).hom.app K := by
  dsimp +instances only [idFunctorIso, Localization.liftNatIso]
  rw [Localization.liftNatTrans_app]
  change (ExactFunctor.id A).obj.mapDerivedCategoryFactors.hom.app K ≫
    (idFactors A).hom.app K ≫ 𝟙 _ = _
  rw [Category.comp_id]

private theorem mapIso_hom_eq {F G : A ⥤ₑ B} (e : F ≅ G) :
    (mapIso e).hom = map e.hom := rfl

namespace compFunctorIso


set_option backward.isDefEq.respectTransparency false in
/-- The exact-derived composition comparison satisfies the associativity
coherence law. -/
@[stacks 015F "associativity coherence for exact derived functors"]
theorem associativity (F : A ⥤ₑ B) (G : B ⥤ₑ C) (H : C ⥤ₑ D) :
    compFunctorIso (F.comp G) H ≪≫
        Functor.isoWhiskerRight (compFunctorIso F G) H.mapDerivedCategory ≪≫
        Functor.associator F.mapDerivedCategory G.mapDerivedCategory
          H.mapDerivedCategory =
      mapIso (ExactFunctor.associator F G H) ≪≫
        compFunctorIso F (G.comp H) ≪≫
        Functor.isoWhiskerLeft F.mapDerivedCategory (compFunctorIso G H) := by
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
  intro K
  have ha : (NatTrans.mapHomologicalComplex
      (ExactFunctor.associator F G H).hom.hom (up ℤ)).app K = 𝟙 _ := rfl
  simp +instances only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.comp_id, mapIso.hom_app, map_app_Q,
    compFunctorIso_hom_app_Q, compFactors_inv_app, ha, Functor.map_id,
    Category.id_comp, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  try simp +instances only [Category.id_comp, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  erw [(compFunctorIso G H).hom.naturality]
  simp +instances only [compFunctorIso_hom_app_Q, compFactors_inv_app]
  simp +instances only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exact-derived identity and composition comparisons satisfy the left
unit coherence law. -/
@[stacks 015F "left unit coherence for exact derived functors"]
theorem left_unit (F : A ⥤ₑ B) :
    compFunctorIso (ExactFunctor.id A) F ≪≫
        Functor.isoWhiskerRight (idFunctorIso A) F.mapDerivedCategory ≪≫
        Functor.leftUnitor F.mapDerivedCategory =
      mapIso (ExactFunctor.leftUnitor F) := by
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
  intro K
  have hu : (NatTrans.mapHomologicalComplex
      (ExactFunctor.leftUnitor F).hom.hom (up ℤ)).app K = 𝟙 _ := rfl
  have hi : (idFactors A).hom.app K = 𝟙 _ := by
    change DerivedCategory.Q.map (𝟙 _) ≫ 𝟙 _ = _
    simp +instances only [Functor.map_id, Category.comp_id]
    rfl
  simp +instances only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Category.comp_id,
    mapIso.hom_app, map_app_Q, compFunctorIso_hom_app_Q, compFactors_inv_app,
    idComparison_hom_app_Q, hi, hu, Functor.map_comp, Functor.map_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  simp +instances only [Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.comp_id]
  erw [Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exact-derived identity and composition comparisons satisfy the right
unit coherence law. -/
@[stacks 015F "right unit coherence for exact derived functors"]
theorem right_unit (F : A ⥤ₑ B) :
    compFunctorIso F (ExactFunctor.id B) ≪≫
        Functor.isoWhiskerLeft F.mapDerivedCategory (idFunctorIso B) ≪≫
        Functor.rightUnitor F.mapDerivedCategory =
      mapIso (ExactFunctor.rightUnitor F) := by
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
  intro K
  have hu : (NatTrans.mapHomologicalComplex
      (ExactFunctor.rightUnitor F).hom.hom (up ℤ)).app K = 𝟙 _ := rfl
  have hi : (idFactors B).hom.app
      ((F.obj.mapHomologicalComplex (up ℤ)).obj K) = 𝟙 _ := by
    change DerivedCategory.Q.map (𝟙 _) ≫ 𝟙 _ = _
    simp +instances only [Functor.map_id, Category.comp_id]
    rfl
  simp +instances only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Category.comp_id,
    mapIso.hom_app, map_app_Q, compFunctorIso_hom_app_Q, compFactors_inv_app,
    hu, Functor.map_id, Category.id_comp, Category.assoc]
  try simp +instances only [Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.comp_id, (idFunctorIso B).hom.naturality]
  simp +instances only [idComparison_hom_app_Q, hi]
  simp +instances only [Category.assoc, Category.comp_id, Iso.inv_hom_id_app_assoc, Functor.id_map]
  erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem comparison_naturality_left
    {F F' : A ⥤ₑ B} (α : F ⟶ F') (G : B ⥤ₑ C) :
    map (ExactFunctor.whiskerRight α G) ≫ (compFunctorIso F' G).hom =
      (compFunctorIso F G).hom ≫ Functor.whiskerRight (map α) G.mapDerivedCategory := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
  intro K
  have hα : (NatTrans.mapHomologicalComplex
      (ExactFunctor.whiskerRight α G).hom (up ℤ)).app K =
      (G.obj.mapHomologicalComplex (up ℤ)).map
        ((NatTrans.mapHomologicalComplex α.hom (up ℤ)).app K) := rfl
  simp +instances only [NatTrans.comp_app, Functor.whiskerRight_app, map_app_Q,
    compFunctorIso_hom_app_Q, compFactors_inv_app, hα, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  simp +instances only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id,
    Category.id_comp]
  erw [G.obj.mapDerivedCategoryFactors.inv.naturality_assoc]
  erw [Iso.inv_hom_id_app_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem comparison_naturality_right
    (F : A ⥤ₑ B) {G G' : B ⥤ₑ C} (β : G ⟶ G') :
    map (ExactFunctor.whiskerLeft F β) ≫ (compFunctorIso F G').hom =
      (compFunctorIso F G).hom ≫ Functor.whiskerLeft F.mapDerivedCategory (map β) := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
  intro K
  have hβ : (NatTrans.mapHomologicalComplex
      (ExactFunctor.whiskerLeft F β).hom (up ℤ)).app K =
      (NatTrans.mapHomologicalComplex β.hom (up ℤ)).app
        ((F.obj.mapHomologicalComplex (up ℤ)).obj K) := rfl
  simp +instances only [NatTrans.comp_app, Functor.whiskerLeft_app, map_app_Q,
    compFunctorIso_hom_app_Q, compFactors_inv_app, hβ, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  erw [(map β).naturality]
  simp +instances only [map_app_Q, Category.assoc, Iso.inv_hom_id_app_assoc]

@[reassoc]
private theorem comparison_inv_naturality_left
    {F F' : A ⥤ₑ B} (α : F ⟶ F') (G : B ⥤ₑ C) :
    Functor.whiskerRight (map α) G.mapDerivedCategory ≫ (compFunctorIso F' G).inv =
      (compFunctorIso F G).inv ≫ map (ExactFunctor.whiskerRight α G) := by
  apply (cancel_epi (compFunctorIso F G).hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun t => t ≫ (compFunctorIso F' G).inv) (comparison_naturality_left α G).symm

@[reassoc]
private theorem comparison_inv_naturality_right
    (F : A ⥤ₑ B) {G G' : B ⥤ₑ C} (β : G ⟶ G') :
    Functor.whiskerLeft F.mapDerivedCategory (map β) ≫ (compFunctorIso F G').inv =
      (compFunctorIso F G).inv ≫ map (ExactFunctor.whiskerLeft F β) := by
  apply (cancel_epi (compFunctorIso F G).hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun t => t ≫ (compFunctorIso F G').inv) (comparison_naturality_right F β).symm

set_option backward.isDefEq.respectTransparency false in
/-- Coherent comparison triangles of exact functors remain coherent after
passage to derived categories. -/
theorem comparison_associativity
    (F : A ⥤ₑ B) (G : B ⥤ₑ C) (H : C ⥤ₑ D)
    (FG : A ⥤ₑ C) (GH : B ⥤ₑ D) (FGH : A ⥤ₑ D)
    (eFG : F.comp G ≅ FG) (eGH : G.comp H ≅ GH)
    (eLeft : FG.comp H ≅ FGH) (eRight : F.comp GH ≅ FGH)
    (he : ExactFunctor.whiskerRight eFG.hom H ≫ eLeft.hom =
      (ExactFunctor.associator F G H).hom ≫
        ExactFunctor.whiskerLeft F eGH.hom ≫ eRight.hom) :
    Functor.isoWhiskerRight
        ((compFunctorIso F G).symm ≪≫ mapIso eFG) H.mapDerivedCategory ≪≫
        ((compFunctorIso FG H).symm ≪≫ mapIso eLeft) =
      Functor.associator F.mapDerivedCategory G.mapDerivedCategory H.mapDerivedCategory ≪≫
        Functor.isoWhiskerLeft F.mapDerivedCategory
          ((compFunctorIso G H).symm ≪≫ mapIso eGH) ≪≫
        ((compFunctorIso F GH).symm ≪≫ mapIso eRight) := by
  let U := compFunctorIso (F.comp G) H ≪≫
    Functor.isoWhiskerRight (compFunctorIso F G) H.mapDerivedCategory
  let V := compFunctorIso F (G.comp H) ≪≫
    Functor.isoWhiskerLeft F.mapDerivedCategory (compFunctorIso G H)
  have hh : U.hom ≫ (Functor.associator F.mapDerivedCategory G.mapDerivedCategory
        H.mapDerivedCategory).hom = map (ExactFunctor.associator F G H).hom ≫ V.hom :=
    by simpa +instances only [U, V, Iso.trans_hom, Category.assoc, mapIso_hom_eq] using
      congrArg Iso.hom (associativity F G H)
  have hc : Functor.whiskerRight (compFunctorIso F G).inv H.mapDerivedCategory ≫
        (compFunctorIso (F.comp G) H).inv ≫ map (ExactFunctor.associator F G H).hom =
      (Functor.associator F.mapDerivedCategory G.mapDerivedCategory H.mapDerivedCategory).hom ≫
        Functor.whiskerLeft F.mapDerivedCategory (compFunctorIso G H).inv ≫
        (compFunctorIso F (G.comp H)).inv := by
    have hc' : U.inv ≫ map (ExactFunctor.associator F G H).hom =
        (Functor.associator F.mapDerivedCategory G.mapDerivedCategory H.mapDerivedCategory).hom ≫
          V.inv := by
      apply (Iso.inv_comp_eq U).mpr
      rw [← Category.assoc, hh]
      simp +instances only [Category.assoc, V.hom_inv_id, Category.comp_id]
    simpa +instances only [U, V, Iso.trans_inv, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_inv, Category.assoc] using hc'
  apply Iso.ext
  change (Functor.whiskerRight ((compFunctorIso F G).inv ≫ map eFG.hom)
      H.mapDerivedCategory) ≫ (compFunctorIso FG H).inv ≫ map eLeft.hom = _
  simp +instances only [Functor.whiskerRight_comp]
  calc
    _ = (Functor.whiskerRight (compFunctorIso F G).inv H.mapDerivedCategory ≫
          (compFunctorIso (F.comp G) H).inv ≫ map (ExactFunctor.associator F G H).hom) ≫
        map (ExactFunctor.whiskerLeft F eGH.hom) ≫ map eRight.hom := by
      rw [Category.assoc, comparison_inv_naturality_left_assoc, ← map_comp, he, map_comp, map_comp]
      simp +instances only [Category.assoc]
    _ = _ := by
      rw [hc]
      simp +instances only [Category.assoc, ← comparison_inv_naturality_right_assoc, Iso.trans_hom,
        Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_comp]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the right unit law along a specified exact identity comparison. -/
theorem comparison_right_unit
    (F : A ⥤ₑ B) (G : B ⥤ₑ B) (eG : G ≅ ExactFunctor.id B)
    (eFG : F.comp G ≅ F)
    (he : eFG.hom = ExactFunctor.whiskerLeft F eG.hom ≫ (ExactFunctor.rightUnitor F).hom) :
    (compFunctorIso F G).symm ≪≫ mapIso eFG =
      Functor.isoWhiskerLeft F.mapDerivedCategory (mapIso eG ≪≫ idFunctorIso B) ≪≫
        Functor.rightUnitor F.mapDerivedCategory := by
  have hu : map (ExactFunctor.rightUnitor F).hom =
      (compFunctorIso F (ExactFunctor.id B)).hom ≫
        Functor.whiskerLeft F.mapDerivedCategory (idFunctorIso B).hom ≫
        (Functor.rightUnitor F.mapDerivedCategory).hom := by
    simpa +instances only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, mapIso_hom_eq] using
      (congrArg Iso.hom (right_unit F)).symm
  apply Iso.ext
  change (compFunctorIso F G).inv ≫ map eFG.hom = _
  apply (Iso.inv_comp_eq (compFunctorIso F G)).mpr
  rw [he, map_comp, hu]
  simp +instances only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_comp,
    Category.assoc, comparison_naturality_right_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the left unit law along a specified exact identity comparison. -/
theorem comparison_left_unit
    (F : A ⥤ₑ A) (G : A ⥤ₑ B) (eF : F ≅ ExactFunctor.id A)
    (eFG : F.comp G ≅ G)
    (he : eFG.hom = ExactFunctor.whiskerRight eF.hom G ≫ (ExactFunctor.leftUnitor G).hom) :
    (compFunctorIso F G).symm ≪≫ mapIso eFG =
      Functor.isoWhiskerRight (mapIso eF ≪≫ idFunctorIso A) G.mapDerivedCategory ≪≫
        Functor.leftUnitor G.mapDerivedCategory := by
  have hu : map (ExactFunctor.leftUnitor G).hom =
      (compFunctorIso (ExactFunctor.id A) G).hom ≫
        Functor.whiskerRight (idFunctorIso A).hom G.mapDerivedCategory ≫
        (Functor.leftUnitor G.mapDerivedCategory).hom := by
    simpa +instances only [Iso.trans_hom, Functor.isoWhiskerRight_hom, mapIso_hom_eq] using
      (congrArg Iso.hom (left_unit G)).symm
  apply Iso.ext
  change (compFunctorIso F G).inv ≫ map eFG.hom = _
  apply (Iso.inv_comp_eq (compFunctorIso F G)).mpr
  rw [he, map_comp, hu]
  simp +instances only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_comp,
    Category.assoc, comparison_naturality_left_assoc]
  rfl

end compFunctorIso

end CategoryTheory.ExactFunctor.MapDerivedCategory
