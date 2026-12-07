module

public import Mathlib.CategoryTheory.EqToHom
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.QuasiInverse
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Basic

/-!
# Common-base transport of categorical pullbacks

Change of the common cospan base, its explicit inverse along an equivalence, and projection
comparison APIs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory
namespace Limits.CategoricalPullback

section CategoricalPullbackEquivalencesImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ### Equivalence-invariance of the categorical pullback `⊡`

Mathlib lists "Full equivalence-invariance of the notion (follows from suitable 2-functoriality)"
of `CategoricalPullback` as a TODO. The congruences below give useful concrete cases: invariance
under postcomposing both legs with an equivalence of the common base, under natural isomorphisms
of the two legs, and under equivalences of the endpoint domains. They are stated directly for the
explicit `(a, b, F a ≅ G b)` model. -/

section CatPullbackCongr

variable {A₀ B₀ D₀ : Type*} [Category A₀] [Category B₀] [Category D₀]

/-- The inverse cospan transformation to common base change along an equivalence. Its two square
isomorphisms are obtained from the unit of the base equivalence. -/
def BaseChange.inverseTransform
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    CatCospanTransform (F ⋙ eB.functor) (G ⋙ eB.functor) F G :=
  CatCospanTransform.ofIso
    (Functor.associator F eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft F eB.unitIso.symm ≪≫
        Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm)
    (Functor.associator G eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft G eB.unitIso.symm ≪≫
        Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm)

/-- The explicit inverse to common base change along an equivalence. -/
noncomputable def BaseChange.inverse
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor) ⥤ F ⊡ G :=
  CategoricalPullback.map (BaseChange.inverseTransform F G eB)

/-- Inverse base change retains the left endpoint object. -/
@[simp]
theorem BaseChange.inverse.obj.fst
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    (x : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)) :
    ((BaseChange.inverse F G eB).obj x).fst = x.fst := rfl

/-- Inverse base change retains the right endpoint object. -/
@[simp]
theorem BaseChange.inverse.obj.snd
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    (x : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)) :
    ((BaseChange.inverse F G eB).obj x).snd = x.snd := rfl

/-- Inverse base change applies the inverse base functor to the structural isomorphism and
conjugates by the unit of the base equivalence. -/
@[simp]
theorem BaseChange.inverse.obj.iso
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    (x : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)) :
    ((BaseChange.inverse F G eB).obj x).iso =
      eB.unitIso.app (F.obj x.fst) ≪≫
        eB.inverse.mapIso x.iso ≪≫
          (eB.unitIso.app (G.obj x.snd)).symm := by
  let α := (Functor.associator F eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft F eB.unitIso.symm ≪≫
        Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm)
  let β := (Functor.associator G eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft G eB.unitIso.symm ≪≫
        Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm)
  apply Iso.ext
  change (𝟙 _ ≫ α.inv.app x.fst ≫ 𝟙 _ ≫ eB.inverse.map x.iso.hom ≫
    𝟙 _ ≫ β.hom.app x.snd ≫ 𝟙 _) = _
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv, Category.assoc, NatTrans.comp_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.comp_id, Category.id_comp, fst, snd, Functor.id_obj, Iso.app_hom,
      Functor.mapIso_hom, Iso.app_inv, α, β]
  all_goals
    repeat' erw [Category.id_comp]
    repeat' erw [Category.comp_id]
    rfl

/-- Inverse base change retains the left component of a morphism. -/
@[simp]
theorem BaseChange.inverse.hom.fst
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    {x y : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)} (f : x ⟶ y) :
    ((BaseChange.inverse F G eB).map f).fst = f.fst := rfl

/-- Inverse base change retains the right component of a morphism. -/
@[simp]
theorem BaseChange.inverse.hom.snd
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    {x y : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)} (f : x ⟶ y) :
    ((BaseChange.inverse F G eB).map f).snd = f.snd := rfl

/-- Left-square coherence for the unit of explicit inverse base change. -/
theorem BaseChange.transformUnitIso.leftCoherence
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (CatCospanTransform.id F G).squareLeft.iso.hom ≫
        Functor.whiskerRight (Functor.leftUnitor (𝟭 A₀)).inv F =
      Functor.whiskerLeft F eB.unitIso.hom ≫
        ((postcompose.transform F G eB.functor).comp
          (BaseChange.inverseTransform F G eB)).squareLeft.iso.hom := by
  let α := (Functor.associator F eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft F eB.unitIso.symm ≪≫
        Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm)
  ext x
  change (𝟙 _ ≫ 𝟙 _) ≫ F.map (𝟙 x) =
    eB.unitIso.hom.app (F.obj x) ≫
      (𝟙 _ ≫ eB.inverse.map (𝟙 _) ≫ 𝟙 _ ≫ α.hom.app x ≫ 𝟙 _)
  simp only [Category.comp_id, Functor.map_id, Functor.id_obj, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
      Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.id_comp, α]
  repeat' erw [Category.id_comp]
  repeat' erw [Category.comp_id]
  exact (eB.unitIso.hom_inv_id_app _).symm

/-- Right-square coherence for the unit of explicit inverse base change. -/
theorem BaseChange.transformUnitIso.rightCoherence
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (CatCospanTransform.id F G).squareRight.iso.hom ≫
        Functor.whiskerRight (Functor.leftUnitor (𝟭 B₀)).inv G =
      Functor.whiskerLeft G eB.unitIso.hom ≫
        ((postcompose.transform F G eB.functor).comp
          (BaseChange.inverseTransform F G eB)).squareRight.iso.hom := by
  let α := (Functor.associator G eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft G eB.unitIso.symm ≪≫
        Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm)
  ext x
  change (𝟙 _ ≫ 𝟙 _) ≫ G.map (𝟙 x) =
    eB.unitIso.hom.app (G.obj x) ≫
      (𝟙 _ ≫ eB.inverse.map (𝟙 _) ≫ 𝟙 _ ≫ α.hom.app x ≫ 𝟙 _)
  simp only [Category.comp_id, Functor.map_id, Functor.id_obj, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
      Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.id_comp, α]
  repeat' erw [Category.id_comp]
  repeat' erw [Category.comp_id]
  exact (eB.unitIso.hom_inv_id_app _).symm

/-- The unit comparison between the identity cospan transformation and common base change
followed by its explicit inverse. -/
noncomputable def BaseChange.transformUnitIso
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    CatCospanTransform.id F G ≅
      (postcompose.transform F G eB.functor).comp
        (BaseChange.inverseTransform F G eB) :=
  CatCospanTransform.mkIso (Functor.leftUnitor (𝟭 A₀)).symm
    (Functor.leftUnitor (𝟭 B₀)).symm eB.unitIso
    (BaseChange.transformUnitIso.leftCoherence F G eB)
      (BaseChange.transformUnitIso.rightCoherence F G eB)

/-- Left-square coherence for the counit of explicit inverse base change. -/
theorem BaseChange.transformCounitIso.leftCoherence
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    ((BaseChange.inverseTransform F G eB).comp
        (postcompose.transform F G eB.functor)).squareLeft.iso.hom ≫
        Functor.whiskerRight (Functor.leftUnitor (𝟭 A₀)).hom
          (F ⋙ eB.functor) =
      Functor.whiskerLeft (F ⋙ eB.functor) eB.counitIso.hom ≫
        (CatCospanTransform.id
          (F ⋙ eB.functor) (G ⋙ eB.functor)).squareLeft.iso.hom := by
  let α := (Functor.associator F eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft F eB.unitIso.symm ≪≫
        Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm)
  ext x
  change (𝟙 _ ≫ eB.functor.map (α.hom.app x) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      eB.functor.map (F.map (𝟙 x)) =
    eB.counitIso.hom.app (eB.functor.obj (F.obj x)) ≫ (𝟙 _ ≫ 𝟙 _)
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app,
      Functor.map_comp, Category.comp_id, Category.id_comp, Functor.map_id, Category.assoc, Functor.id_obj, α]
  repeat' erw [Functor.map_id]
  repeat' erw [Category.id_comp]
  repeat' erw [Category.comp_id]
  exact (eB.counit_app_functor _).symm

/-- Right-square coherence for the counit of explicit inverse base change. -/
theorem BaseChange.transformCounitIso.rightCoherence
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    ((BaseChange.inverseTransform F G eB).comp
        (postcompose.transform F G eB.functor)).squareRight.iso.hom ≫
        Functor.whiskerRight (Functor.leftUnitor (𝟭 B₀)).hom
          (G ⋙ eB.functor) =
      Functor.whiskerLeft (G ⋙ eB.functor) eB.counitIso.hom ≫
        (CatCospanTransform.id
          (F ⋙ eB.functor) (G ⋙ eB.functor)).squareRight.iso.hom := by
  let α := (Functor.associator G eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft G eB.unitIso.symm ≪≫
        Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm)
  ext x
  change (𝟙 _ ≫ eB.functor.map (α.hom.app x) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      eB.functor.map (G.map (𝟙 x)) =
    eB.counitIso.hom.app (eB.functor.obj (G.obj x)) ≫ (𝟙 _ ≫ 𝟙 _)
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app,
      Functor.map_comp, Category.comp_id, Category.id_comp, Functor.map_id, Category.assoc, Functor.id_obj, α]
  repeat' erw [Functor.map_id]
  repeat' erw [Category.id_comp]
  repeat' erw [Category.comp_id]
  exact (eB.counit_app_functor _).symm

/-- The counit comparison between inverse base change followed by base change and the identity
target cospan transformation. -/
noncomputable def BaseChange.transformCounitIso
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.inverseTransform F G eB).comp
        (postcompose.transform F G eB.functor) ≅
      CatCospanTransform.id (F ⋙ eB.functor) (G ⋙ eB.functor) :=
  CatCospanTransform.mkIso (Functor.leftUnitor (𝟭 A₀))
    (Functor.leftUnitor (𝟭 B₀)) eB.counitIso
    (BaseChange.transformCounitIso.leftCoherence F G eB)
      (BaseChange.transformCounitIso.rightCoherence F G eB)

/-- Common base change along an equivalence, with its inverse transformation and both comparison
isomorphisms retained as explicit data. -/
noncomputable def BaseChange.transformQuasiInverse
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    CatCospanTransform.QuasiInverse (postcompose.transform F G eB.functor) where
  inverse := BaseChange.inverseTransform F G eB
  unitIso := BaseChange.transformUnitIso F G eB
  counitIso := BaseChange.transformCounitIso F G eB

/-- Explicit quasi-inverse data for common base change on categorical pullbacks. -/
noncomputable def BaseChange.quasiInverse
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    Functor.QuasiInverse (postcompose F G eB.functor) :=
  (BaseChange.transformQuasiInverse F G eB).toMapQuasiInverse

/-- The inverse retained by `BaseChange.quasiInverse` is the explicit inverse base-change functor. -/
@[simp]
theorem BaseChange.quasiInverse.inverse
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.quasiInverse F G eB).inverse = BaseChange.inverse F G eB := rfl

/-- The categorical pullback is invariant under postcomposing both legs with an equivalence of the
common base. -/
noncomputable def BaseChange.equivalence (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    F ⊡ G ≌ (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor) :=
  (BaseChange.quasiInverse F G eB).adjointifyUnit

/-- The forward functor of base congruence is canonical base change.

Proof strategy: project the `functor` field of `BaseChange.equivalence`. -/
@[simp]
theorem BaseChange.equivalence.functor (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).functor = postcompose F G eB.functor := rfl

/-- The inverse functor of base congruence is the explicit inverse base-change functor. -/
@[simp]
theorem BaseChange.equivalence.inverse (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).inverse = BaseChange.inverse F G eB := rfl

/-- The counit of base congruence is the counit induced from the explicit inverse cospan
transformation. -/
@[simp]
theorem BaseChange.equivalence.counitIso (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).counitIso =
      (BaseChange.transformQuasiInverse F G eB).mapCounitIso := rfl

/-- The unit of base congruence is the canonical adjointification of the explicit unit and
counit induced from the inverse cospan transformation. -/
theorem BaseChange.equivalence.unitIso (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).unitIso =
      Equivalence.adjointifyη
        (BaseChange.transformQuasiInverse F G eB).mapUnitIso
          (BaseChange.transformQuasiInverse F G eB).mapCounitIso := rfl

/-- The unit of base congruence is the identity on the left endpoint. -/
@[simp]
theorem BaseChange.equivalence.unitIso.hom.app.fst
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') (x : F ⊡ G) :
    ((BaseChange.equivalence F G eB).unitIso.hom.app x).fst = 𝟙 x.fst := by
  have h := congrArg (fun f => f.fst)
    ((BaseChange.equivalence F G eB).functor_unitIso_comp x)
  change ((BaseChange.equivalence F G eB).unitIso.hom.app x).fst ≫
    (𝟙 x.fst ≫ 𝟙 x.fst ≫ 𝟙 x.fst) = 𝟙 x.fst at h
  erw [Category.id_comp, Category.id_comp, Category.comp_id] at h
  exact h

/-- The unit of base congruence is the identity on the right endpoint. -/
@[simp]
theorem BaseChange.equivalence.unitIso.hom.app.snd
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') (x : F ⊡ G) :
    ((BaseChange.equivalence F G eB).unitIso.hom.app x).snd = 𝟙 x.snd := by
  have h := congrArg (fun f => f.snd)
    ((BaseChange.equivalence F G eB).functor_unitIso_comp x)
  change ((BaseChange.equivalence F G eB).unitIso.hom.app x).snd ≫
    (𝟙 x.snd ≫ 𝟙 x.snd ≫ 𝟙 x.snd) = 𝟙 x.snd at h
  erw [Category.id_comp, Category.id_comp, Category.comp_id] at h
  exact h

/-- The inverse component of the base-congruence unit is the identity on the left endpoint. -/
@[simp]
theorem BaseChange.equivalence.unitIso.inv.app.fst
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') (x : F ⊡ G) :
    ((BaseChange.equivalence F G eB).unitIso.inv.app x).fst = 𝟙 x.fst := by
  have h := congrArg (fun f => f.fst)
    (((BaseChange.equivalence F G eB).unitIso.app x).hom_inv_id)
  change ((BaseChange.equivalence F G eB).unitIso.hom.app x).fst ≫
    ((BaseChange.equivalence F G eB).unitIso.inv.app x).fst = 𝟙 x.fst at h
  erw [BaseChange.equivalence.unitIso.hom.app.fst, Category.id_comp] at h
  exact h

/-- The inverse component of the base-congruence unit is the identity on the right endpoint. -/
@[simp]
theorem BaseChange.equivalence.unitIso.inv.app.snd
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') (x : F ⊡ G) :
    ((BaseChange.equivalence F G eB).unitIso.inv.app x).snd = 𝟙 x.snd := by
  have h := congrArg (fun f => f.snd)
    (((BaseChange.equivalence F G eB).unitIso.app x).hom_inv_id)
  change ((BaseChange.equivalence F G eB).unitIso.hom.app x).snd ≫
    ((BaseChange.equivalence F G eB).unitIso.inv.app x).snd = 𝟙 x.snd at h
  erw [BaseChange.equivalence.unitIso.hom.app.snd, Category.id_comp] at h
  exact h

/-- The counit of base congruence is the identity on the left endpoint. -/
@[simp]
theorem BaseChange.equivalence.counitIso.hom.app.fst
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    (x : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)) :
    ((BaseChange.equivalence F G eB).counitIso.hom.app x).fst = 𝟙 x.fst := by
  change 𝟙 x.fst ≫ 𝟙 x.fst ≫ 𝟙 x.fst = 𝟙 x.fst
  simp only [Category.id_comp]

/-- The counit of base congruence is the identity on the right endpoint. -/
@[simp]
theorem BaseChange.equivalence.counitIso.hom.app.snd
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    (x : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)) :
    ((BaseChange.equivalence F G eB).counitIso.hom.app x).snd = 𝟙 x.snd := by
  change 𝟙 x.snd ≫ 𝟙 x.snd ≫ 𝟙 x.snd = 𝟙 x.snd
  simp only [Category.id_comp]

/-- The inverse component of the base-congruence counit is the identity on the left endpoint. -/
@[simp]
theorem BaseChange.equivalence.counitIso.inv.app.fst
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    (x : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)) :
    ((BaseChange.equivalence F G eB).counitIso.inv.app x).fst = 𝟙 x.fst := by
  change ((𝟙 x.fst ≫ 𝟙 x.fst) ≫ 𝟙 x.fst) = 𝟙 x.fst
  simp only [Category.id_comp]

/-- The inverse component of the base-congruence counit is the identity on the right endpoint. -/
@[simp]
theorem BaseChange.equivalence.counitIso.inv.app.snd
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀')
    (x : (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor)) :
    ((BaseChange.equivalence F G eB).counitIso.inv.app x).snd = 𝟙 x.snd := by
  change ((𝟙 x.snd ≫ 𝟙 x.snd) ≫ 𝟙 x.snd) = 𝟙 x.snd
  simp only [Category.id_comp]

/-- Forward base-change equivalence is compatible with the first projection. -/
noncomputable def BaseChange.equivalence.functorFstIso
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).functor ⋙
        π₁ (F ⋙ eB.functor) (G ⋙ eB.functor) ≅
      π₁ F G :=
  Functor.isoWhiskerRight
      (eqToIso (BaseChange.equivalence.functor F G eB))
      (π₁ (F ⋙ eB.functor) (G ⋙ eB.functor)) ≪≫
    postcomposeFstIso F G eB.functor

/-- The inverse base-change equivalence is compatible with the first projection. -/
noncomputable def BaseChange.equivalence.inverseFstIso
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).inverse ⋙ π₁ F G ≅
      π₁ (F ⋙ eB.functor) (G ⋙ eB.functor) :=
  Iso.inverseCompIso (BaseChange.equivalence.functorFstIso F G eB).symm

/-- Forward base-change equivalence is compatible with the second projection. -/
noncomputable def BaseChange.equivalence.functorSndIso
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).functor ⋙
        π₂ (F ⋙ eB.functor) (G ⋙ eB.functor) ≅
      π₂ F G :=
  Functor.isoWhiskerRight
      (eqToIso (BaseChange.equivalence.functor F G eB))
      (π₂ (F ⋙ eB.functor) (G ⋙ eB.functor)) ≪≫
    postcomposeSndIso F G eB.functor

/-- The inverse base-change equivalence is compatible with the second projection. -/
noncomputable def BaseChange.equivalence.inverseSndIso
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (BaseChange.equivalence F G eB).inverse ⋙ π₂ F G ≅
      π₂ (F ⋙ eB.functor) (G ⋙ eB.functor) :=
  Iso.inverseCompIso (BaseChange.equivalence.functorSndIso F G eB).symm

end CatPullbackCongr

end CategoricalPullbackEquivalencesImplementation
end Limits.CategoricalPullback

end CategoryTheory
