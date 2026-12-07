module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Slice.Basic

/-!
# Explicit-cleavage arbitrary-slice comparisons for fibered Yoneda evaluation

This file adapts the neutral arbitrary-slice comparison to a bundled fibred category equipped
with a supplied cleavage. It exposes the ambient readout, computation rules, naturality in both
directions, and restriction along slice morphisms.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Functor
open Functor.Fiber
open FiberedCategoryOver
open CartesianBasedFunctor.Yoneda.Slice (fiberObj)

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.YonedaSlice.sectionOfCleavage

variable (X : FiberedCategoryOver C)

/-- The ambient isomorphism comparing evaluation at a slice object with reindexing for a supplied
cleavage. It is the canonical uniqueness isomorphism between two strongly cartesian arrows over
`a.hom`. -/
@[stacks 0GWI "explicit-cleavage ambient arbitrary-slice Yoneda comparison"]
noncomputable def evaluationIsoAmbient (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    ((fiberFunctor F a.left).obj (fiberObj a)).1 ≅
      (a.hom⁎[χ] ((evaluation X U).obj F)).1 :=
  CartesianBasedFunctor.Yoneda.Slice.Explicit.evaluationIsoAmbient X.p χ
    (FiberedCategoryOver.toCartesianBasedFunctor F) a

namespace evaluationIsoAmbient

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The forward explicit-cleavage ambient comparison is vertical over the identity of the slice
domain. -/
theorem hom.isHomLift (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    X.p.IsHomLift (𝟙 a.left) (evaluationIsoAmbient X χ F a).hom := by
  exact @Functor.IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift
    _ _ _ _ X.p _ _ _ _ _ _ _ _ (Iso.refl a.left)
    (Category.id_comp a.hom).symm
    (χ.cartesianHom a.hom ((evaluation X U).obj F))
    ((toFunctor F).map (Over.mkIdTerminal.from a))
    (χ.reindexLift a.hom ((evaluation X U).obj F)).isStronglyCartesian
    (CartesianBasedFunctor.Map.stronglyCartesianOfLift
      (FiberedCategoryOver.toCartesianBasedFunctor F) a.hom
      (Over.mkIdTerminal.from a) (Over.mkIdTerminal.from.isStronglyCartesian a))

/-- The inverse explicit-cleavage ambient comparison is vertical over the identity of the slice
domain. -/
theorem inv.isHomLift (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    X.p.IsHomLift (𝟙 a.left) (evaluationIsoAmbient X χ F a).inv := by
  exact @Functor.IsStronglyCartesian.domainUniqueUpToIso_hom_isHomLift
    _ _ _ _ X.p _ _ _ _ _ _ _ _ (Iso.refl a.left)
    (Category.id_comp a.hom).symm
    (χ.cartesianHom a.hom ((evaluation X U).obj F))
    ((toFunctor F).map (Over.mkIdTerminal.from a))
    (χ.reindexLift a.hom ((evaluation X U).obj F)).isStronglyCartesian
    (CartesianBasedFunctor.Map.stronglyCartesianOfLift
      (FiberedCategoryOver.toCartesianBasedFunctor F) a.hom
      (Over.mkIdTerminal.from a) (Over.mkIdTerminal.from.isStronglyCartesian a))

end evaluationIsoAmbient

/-- Evaluation at any slice object is canonically isomorphic to reindexing, for a supplied
cleavage, of evaluation at the identity slice object. -/
@[stacks 0GWI "explicit-cleavage arbitrary-slice Yoneda evaluation comparison"]
noncomputable def evaluationIso (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    (fiberFunctor F a.left).obj (fiberObj a) ≅
      a.hom⁎[χ] ((evaluation X U).obj F) :=
  CartesianBasedFunctor.Yoneda.Slice.Explicit.evaluationIso X.p χ
    (FiberedCategoryOver.toCartesianBasedFunctor F) a

namespace evaluationIso

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The underlying total-category arrow of the forward fiber comparison is the ambient forward
comparison. -/
@[simp]
theorem hom.val (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    (evaluationIso X χ F a).hom.1 = (evaluationIsoAmbient X χ F a).hom := by
  rfl

/-- The underlying total-category arrow of the inverse fiber comparison is the ambient inverse
comparison. -/
@[simp]
theorem inv.val (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    (evaluationIso X χ F a).inv.1 = (evaluationIsoAmbient X χ F a).inv := by
  rfl

/-- The explicit-cleavage slice-evaluation comparison is characterized by postcomposition with
the supplied cartesian arrow. -/
@[reassoc]
theorem hom.comp_cartesian (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    (evaluationIso X χ F a).hom.1 ≫
        χ.cartesianHom a.hom ((evaluation X U).obj F) =
      evaluationHom X F a := by
  simp only [evaluationHom, CartesianBasedFunctor.Yoneda.Slice.evaluationHom,
    eqToHom_refl, Category.comp_id]
  convert (@Functor.IsStronglyCartesian.fac _ _ _ _ X.p _ _ _ _ a.hom
    (χ.cartesianHom a.hom ((evaluation X U).obj F))
    (χ.reindexLift a.hom ((evaluation X U).obj F)).isStronglyCartesian
    _ _ (𝟙 a.left) a.hom (Category.id_comp a.hom).symm
    ((toFunctor F).map (Over.mkIdTerminal.from a))
    (CartesianBasedFunctor.Map.stronglyCartesianOfLift
      (FiberedCategoryOver.toCartesianBasedFunctor F) a.hom
      (Over.mkIdTerminal.from a)
      (Over.mkIdTerminal.from.isStronglyCartesian a)).toIsHomLift) using 1 <;> rfl

/-- Expanded factorization of the explicit-cleavage slice-evaluation comparison before codomain
normalization. -/
theorem hom.comp_cartesian_transport (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X) (a : Over U) :
    (evaluationIso X χ F a).hom.1 ≫
        χ.cartesianHom a.hom ((evaluation X U).obj F) ≫
        eqToHom (evaluation.obj X U F) =
      (toFunctor F).map (Over.mkIdTerminal.from a) := by
  rw [← Category.assoc, hom.comp_cartesian X χ F a]
  simp only [evaluationHom, CartesianBasedFunctor.Yoneda.Slice.evaluationHom,
    FiberedCategoryOver.toCartesianBasedFunctor, CartesianBasedFunctor.toFunctor,
    eqToHom_refl, Category.comp_id]

/-- The explicit-cleavage arbitrary-slice evaluation comparison is natural in the fibred
morphism from the slice projection to `X`. -/
@[reassoc]
theorem hom.naturality (χ : X.p.Cleavage) {U : C}
    {F G : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X}
    (η : F ⟶ G) (a : Over U) :
    BasedNatTrans.fiberApp η.hom a.left (fiberObj a) ≫
        (evaluationIso X χ G a).hom =
      (evaluationIso X χ F a).hom ≫
        (a.hom⁎[χ]).map ((evaluation X U).map η) := by
  apply Functor.Cleavage.cartesianHom.ext χ a.hom
  change ((BasedNatTrans.fiberApp η.hom a.left (fiberObj a)).1 ≫
      (evaluationIso X χ G a).hom.1) ≫ χ.cartesianHom a.hom _ =
    ((evaluationIso X χ F a).hom.1 ≫
      ((a.hom⁎[χ]).map ((evaluation X U).map η)).1) ≫ χ.cartesianHom a.hom _
  rw [Category.assoc, hom.comp_cartesian, Category.assoc,
    Functor.Cleavage.reindex.map_fac, ← Category.assoc, hom.comp_cartesian]
  simp only [evaluationHom, CartesianBasedFunctor.Yoneda.Slice.evaluationHom,
    eqToHom_refl, Category.comp_id]
  convert (η.hom.toNatTrans.naturality (Over.mkIdTerminal.from a)).symm using 1 <;> rfl

/-- Inverse form of naturality of the explicit-cleavage arbitrary-slice evaluation comparison. -/
@[reassoc]
theorem inv.naturality (χ : X.p.Cleavage) {U : C}
    {F G : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X}
    (η : F ⟶ G) (a : Over U) :
    (evaluationIso X χ F a).inv ≫
        BasedNatTrans.fiberApp η.hom a.left (fiberObj a) =
      (a.hom⁎[χ]).map ((evaluation X U).map η) ≫
        (evaluationIso X χ G a).inv := by
  apply (cancel_mono (evaluationIso X χ G a).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hom.naturality X χ η a]
  simp only [Iso.inv_hom_id_assoc]

/-- Restriction of explicit-cleavage slice evaluation along a slice morphism agrees with iterated
reindexing, including the canonical base-composition transport. -/
theorem hom.restrict (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X)
    {a b : Over U} (φ : a ⟶ b) :
    (toFunctor F).map φ ≫ (evaluationIso X χ F b).hom.1 =
      (evaluationIso X χ F a).hom.1 ≫
        (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
          (Over.w φ) ((evaluation X U).obj F)).hom.1 ≫
        χ.cartesianHom φ.left (b.hom⁎[χ] ((evaluation X U).obj F)) := by
  letI : (Over.forget U).IsHomLift φ.left φ := Functor.IsHomLift.map φ
  letI : X.p.IsHomLift φ.left ((toFunctor F).map φ) :=
    @BasedFunctor.preserves_isHomLift C _ _ _ (toBasedFunctor F)
      _ _ _ _ φ.left φ (Functor.IsHomLift.map φ)
  letI : X.p.IsHomLift (𝟙 a.left) (evaluationIso X χ F a).hom.1 :=
    (evaluationIso X χ F a).hom.2
  letI : X.p.IsHomLift (𝟙 b.left) (evaluationIso X χ F b).hom.1 :=
    (evaluationIso X χ F b).hom.2
  letI : X.p.IsHomLift (𝟙 a.left)
      (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
        (Over.w φ) ((evaluation X U).obj F)).hom.1 :=
    (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
      (Over.w φ) ((evaluation X U).obj F)).hom.2
  letI : X.p.IsHomLift φ.left
      (χ.cartesianHom φ.left (b.hom⁎[χ] ((evaluation X U).obj F))) :=
    (χ.reindexLift φ.left (b.hom⁎[χ] ((evaluation X U).obj F))).isStronglyCartesian.toIsHomLift
  apply Functor.Cleavage.cartesianHom.hom_ext χ b.hom φ.left ((evaluation X U).obj F)
  have hc := Functor.Cleavage.Reindex.specifiedCompIsoApp.hom.fac χ b.hom φ.left
    a.hom (Over.w φ) ((evaluation X U).obj F)
  change (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
      (Over.w φ) ((evaluation X U).obj F)).hom.1 ≫
      χ.cartesianHom φ.left (b.hom⁎[χ] ((evaluation X U).obj F)) ≫ χ.cartesianHom b.hom ((evaluation X U).obj F) =
    χ.cartesianHom a.hom ((evaluation X U).obj F) at hc
  simp only [Category.assoc, hc, hom.comp_cartesian X χ F a,
    hom.comp_cartesian X χ F b]
  have h : φ ≫ Over.mkIdTerminal.from b = Over.mkIdTerminal.from a :=
    Over.mkIdTerminal.hom_ext _ _
  simpa only [evaluationHom, CartesianBasedFunctor.Yoneda.Slice.evaluationHom,
    FiberedCategoryOver.toCartesianBasedFunctor, CartesianBasedFunctor.toFunctor,
    eqToHom_refl, Category.comp_id, Functor.map_comp] using
    congrArg (toFunctor F).map h

/-- Inverse restriction of explicit-cleavage slice evaluation agrees with iterated reindexing,
including the canonical base-composition transport. -/
theorem inv.restrict (χ : X.p.Cleavage) {U : C}
    (F : FiberedCategoryOver.ofFunctor (Over.forget U) ⟶ X)
    {a b : Over U} (φ : a ⟶ b) :
    (evaluationIso X χ F a).inv.1 ≫ (toFunctor F).map φ =
      (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
          (Over.w φ) ((evaluation X U).obj F)).hom.1 ≫
        χ.cartesianHom φ.left (b.hom⁎[χ] ((evaluation X U).obj F)) ≫
          (evaluationIso X χ F b).inv.1 := by
  have ha := congrArg (fun f ↦ f.1) (evaluationIso X χ F a).inv_hom_id
  have hb := congrArg (fun f ↦ f.1) (evaluationIso X χ F b).hom_inv_id
  change (evaluationIso X χ F a).inv.1 ≫
    (evaluationIso X χ F a).hom.1 = 𝟙 _ at ha
  change (evaluationIso X χ F b).hom.1 ≫
    (evaluationIso X χ F b).inv.1 = 𝟙 _ at hb
  calc
    _ = (evaluationIso X χ F a).inv.1 ≫
        ((toFunctor F).map φ ≫ (evaluationIso X χ F b).hom.1) ≫
          (evaluationIso X χ F b).inv.1 := by
      simp only [Category.assoc, hb]
      exact congrArg ((evaluationIso X χ F a).inv.1 ≫ ·)
        (Category.comp_id ((toFunctor F).map φ)).symm
    _ = _ := by
      rw [hom.restrict X χ F φ]
      simp only [← Category.assoc, ha, Category.id_comp]

end evaluationIso

/-- Evaluation of the explicit-cleavage Yoneda section at an arbitrary slice object is
reindexing, for that cleavage, of the original fiber object. -/
@[stacks 0GWI "explicit-cleavage arbitrary-slice Yoneda section comparison"]
noncomputable def sectionIso (χ : X.p.Cleavage) {U : C}
    (x : X.p.Fiber U) (a : Over U) :
    (fiberFunctor ((sectionOfCleavage X χ U).obj x) a.left).obj
        (fiberObj a) ≅ a.hom⁎[χ] x :=
  CartesianBasedFunctor.Yoneda.Slice.Explicit.sectionIso X.p χ x a

namespace sectionIso

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The arbitrary-slice comparison for the explicit-cleavage Yoneda section is characterized by
the actual slice restriction followed by the explicit-cleavage Yoneda counit. -/
@[reassoc]
theorem hom.comp_cartesian (χ : X.p.Cleavage) {U : C}
    (x : X.p.Fiber U) (a : Over U) :
    (toFunctor ((sectionOfCleavage X χ U).obj x)).map
          (Over.mkIdTerminal.from a) ≫
        (sectionOfCleavage.counitIso.app X χ x).hom.1 =
      (sectionIso X χ x a).hom.1 ≫ χ.cartesianHom a.hom x := by
  change _ =
    ((evaluationIso X χ ((sectionOfCleavage X χ U).obj x) a).hom.1 ≫
      ((a.hom⁎[χ]).map (sectionOfCleavage.counitIso.app X χ x).hom).1) ≫
        χ.cartesianHom a.hom x
  rw [Category.assoc, Functor.Cleavage.reindex.map_fac, ← Category.assoc,
    evaluationIso.hom.comp_cartesian]
  change _ =
    ((toFunctor ((sectionOfCleavage X χ U).obj x)).map
      (Over.mkIdTerminal.from a) ≫ eqToHom _) ≫
        (sectionOfCleavage.counitIso.app X χ x).hom.1
  simp only [eqToHom_refl, Category.comp_id]

/-- The forward arbitrary-slice comparison for the explicit-cleavage Yoneda section is natural
in the original fiber object. -/
@[reassoc]
theorem hom.naturality (χ : X.p.Cleavage) {U : C}
    {x y : X.p.Fiber U} (φ : x ⟶ y) (a : Over U) :
    BasedNatTrans.fiberApp ((sectionOfCleavage X χ U).map φ).hom a.left
          (fiberObj a) ≫
        (sectionIso X χ y a).hom =
      (sectionIso X χ x a).hom ≫ (a.hom⁎[χ]).map φ := by
  change BasedNatTrans.fiberApp ((sectionOfCleavage X χ U).map φ).hom
      a.left (fiberObj a) ≫
      ((evaluationIso X χ ((sectionOfCleavage X χ U).obj y) a).hom ≫
        (a.hom⁎[χ]).map (sectionOfCleavage.counitIso.app X χ y).hom) =
    ((evaluationIso X χ ((sectionOfCleavage X χ U).obj x) a).hom ≫
      (a.hom⁎[χ]).map (sectionOfCleavage.counitIso.app X χ x).hom) ≫
        (a.hom⁎[χ]).map φ
  rw [← Category.assoc, evaluationIso.hom.naturality, Category.assoc,
    ← Functor.map_comp, sectionOfCleavage.counitIso.hom.naturality,
    Functor.map_comp, ← Category.assoc]

/-- The inverse arbitrary-slice comparison for the explicit-cleavage Yoneda section is natural
in the original fiber object. -/
@[reassoc]
theorem inv.naturality (χ : X.p.Cleavage) {U : C}
    {x y : X.p.Fiber U} (φ : x ⟶ y) (a : Over U) :
    (sectionIso X χ x a).inv ≫
        BasedNatTrans.fiberApp ((sectionOfCleavage X χ U).map φ).hom a.left
          (fiberObj a) =
      (a.hom⁎[χ]).map φ ≫ (sectionIso X χ y a).inv := by
  apply (cancel_mono (sectionIso X χ y a).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hom.naturality X χ φ a]
  simp only [Iso.inv_hom_id_assoc]

/-- Restriction of the explicit-cleavage Yoneda section along a slice morphism agrees with the
corresponding iterated reindexing, including the canonical base-composition transport. -/
theorem hom.restrict (χ : X.p.Cleavage) {U : C}
    (x : X.p.Fiber U) {a b : Over U} (φ : a ⟶ b) :
    (toFunctor ((sectionOfCleavage X χ U).obj x)).map φ ≫
        (sectionIso X χ x b).hom.1 =
      (sectionIso X χ x a).hom.1 ≫
        (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
          (Over.w φ) x).hom.1 ≫
        χ.cartesianHom φ.left (b.hom⁎[χ] x) := by
  letI : (Over.forget U).IsHomLift φ.left φ := Functor.IsHomLift.map φ
  letI : X.p.IsHomLift φ.left
      ((toFunctor ((sectionOfCleavage X χ U).obj x)).map φ) :=
    @BasedFunctor.preserves_isHomLift C _ _ _
      (toBasedFunctor ((sectionOfCleavage X χ U).obj x))
      _ _ _ _ φ.left φ (Functor.IsHomLift.map φ)
  letI : X.p.IsHomLift (𝟙 a.left) (sectionIso X χ x a).hom.1 :=
    (sectionIso X χ x a).hom.2
  letI : X.p.IsHomLift (𝟙 b.left) (sectionIso X χ x b).hom.1 :=
    (sectionIso X χ x b).hom.2
  letI : X.p.IsHomLift (𝟙 a.left)
      (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
        (Over.w φ) x).hom.1 :=
    (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
      (Over.w φ) x).hom.2
  letI : X.p.IsHomLift φ.left (χ.cartesianHom φ.left (b.hom⁎[χ] x)) :=
    (χ.reindexLift φ.left (b.hom⁎[χ] x)).isStronglyCartesian.toIsHomLift
  apply Functor.Cleavage.cartesianHom.hom_ext χ b.hom φ.left x
  have hc := Functor.Cleavage.Reindex.specifiedCompIsoApp.hom.fac χ b.hom φ.left
    a.hom (Over.w φ) x
  change (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
      (Over.w φ) x).hom.1 ≫
      χ.cartesianHom φ.left (b.hom⁎[χ] x) ≫ χ.cartesianHom b.hom x =
    χ.cartesianHom a.hom x at hc
  simp only [Category.assoc, hc]
  rw [← hom.comp_cartesian X χ x b, ← hom.comp_cartesian X χ x a]
  have h : φ ≫ Over.mkIdTerminal.from b = Over.mkIdTerminal.from a :=
    Over.mkIdTerminal.hom_ext _ _
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun f ↦ (toFunctor ((sectionOfCleavage X χ U).obj x)).map f ≫
      (sectionOfCleavage.counitIso.app X χ x).hom.1) h

/-- Inverse restriction of the explicit-cleavage Yoneda section agrees with iterated
reindexing, including the canonical base-composition transport. -/
theorem inv.restrict (χ : X.p.Cleavage) {U : C}
    (x : X.p.Fiber U) {a b : Over U} (φ : a ⟶ b) :
    (sectionIso X χ x a).inv.1 ≫
        (toFunctor ((sectionOfCleavage X χ U).obj x)).map φ =
      (Functor.Cleavage.Reindex.specifiedCompIsoApp χ b.hom φ.left a.hom
          (Over.w φ) x).hom.1 ≫
        χ.cartesianHom φ.left (b.hom⁎[χ] x) ≫
          (sectionIso X χ x b).inv.1 := by
  have ha := congrArg (fun f ↦ f.1) (sectionIso X χ x a).inv_hom_id
  have hb := congrArg (fun f ↦ f.1) (sectionIso X χ x b).hom_inv_id
  change (sectionIso X χ x a).inv.1 ≫
    (sectionIso X χ x a).hom.1 = 𝟙 _ at ha
  change (sectionIso X χ x b).hom.1 ≫
    (sectionIso X χ x b).inv.1 = 𝟙 _ at hb
  calc
    _ = (sectionIso X χ x a).inv.1 ≫
        ((toFunctor ((sectionOfCleavage X χ U).obj x)).map φ ≫
          (sectionIso X χ x b).hom.1) ≫ (sectionIso X χ x b).inv.1 := by
      simp only [Category.assoc, hb]
      exact congrArg ((sectionIso X χ x a).inv.1 ≫ ·)
        (Category.comp_id ((toFunctor ((sectionOfCleavage X χ U).obj x)).map φ)).symm
    _ = _ := by
      rw [hom.restrict X χ x φ]
      simp only [← Category.assoc, ha, Category.id_comp]

end sectionIso

end FiberedCategoryOver.YonedaSlice.sectionOfCleavage

end CategoryTheory

/- Data audit: both comparison isomorphisms delegate their non-Prop payload to the neutral
cartesian based functor owner. Deferred axioms occur only in verticality, computation, naturality,
and coherence statements. -/
