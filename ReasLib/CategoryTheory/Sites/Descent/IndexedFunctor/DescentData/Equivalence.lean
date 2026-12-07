module

public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Actual descent transport through fibre equivalences

The component equivalence witnesses are supplied explicitly. The inverse indexed
functor uses their actual unit and counit maps. This constructs descent inverse
objects, maps, preimages and glue witnesses without an admitted fullness or
stack-transport factory.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

universe t u v uF vF uG vG

namespace CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type u} [Category.{v} C]
variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}
variable {G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vG, uG}}
variable (H : IndexedFunctor (𝟭 C) F G)
variable (hH : ∀ U : C, (H.app U).IsEquivalence)

/-- The supplied component equivalence is reified by the native constructor. -/
def componentEquivalence (U : C) : F.obj (.mk (op U)) ≌ G.obj (.mk (op U)) :=
  @Functor.asEquivalence _ _ _ _ (H.app U) (hH U)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the inverse components is the mate of original naturality. -/
def inverseNaturality {U V : C} (f : V ⟶ U) :
    (G.map f.op.toLoc).toFunctor ⋙ (componentEquivalence H hH V).inverse ≅
      (componentEquivalence H hH U).inverse ⋙ (F.map f.op.toLoc).toFunctor :=
  NatIso.ofComponents
    (fun x ↦
      { hom :=
          (componentEquivalence H hH V).inverse.map
            ((G.map f.op.toLoc).toFunctor.map ((componentEquivalence H hH U).counitIso.inv.app x)) ≫
          (componentEquivalence H hH V).inverse.map
            ((H.naturality f).inv.app ((componentEquivalence H hH U).inverse.obj x)) ≫
          (componentEquivalence H hH V).unitIso.inv.app
            ((F.map f.op.toLoc).toFunctor.obj ((componentEquivalence H hH U).inverse.obj x))
        inv :=
          (componentEquivalence H hH V).unitIso.hom.app
            ((F.map f.op.toLoc).toFunctor.obj ((componentEquivalence H hH U).inverse.obj x)) ≫
          (componentEquivalence H hH V).inverse.map
            ((H.naturality f).hom.app ((componentEquivalence H hH U).inverse.obj x)) ≫
          (componentEquivalence H hH V).inverse.map
            ((G.map f.op.toLoc).toFunctor.map ((componentEquivalence H hH U).counitIso.hom.app x))
        hom_inv_id := by
          simpa only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
            Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom,
            Iso.app_inv, Functor.comp_obj, Functor.id_obj, Category.assoc] using
            ((componentEquivalence H hH V).inverse.mapIso
              ((G.map f.op.toLoc).toFunctor.mapIso
                ((componentEquivalence H hH U).counitIso.symm.app x)) ≪≫
              (componentEquivalence H hH V).inverse.mapIso
                ((H.naturality f).symm.app ((componentEquivalence H hH U).inverse.obj x)) ≪≫
              (componentEquivalence H hH V).unitIso.symm.app
                ((F.map f.op.toLoc).toFunctor.obj
                  ((componentEquivalence H hH U).inverse.obj x))).hom_inv_id
        inv_hom_id := by
          simpa only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
            Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom,
            Iso.app_inv, Functor.comp_obj, Functor.id_obj, Category.assoc] using
            ((componentEquivalence H hH V).inverse.mapIso
              ((G.map f.op.toLoc).toFunctor.mapIso
                ((componentEquivalence H hH U).counitIso.symm.app x)) ≪≫
              (componentEquivalence H hH V).inverse.mapIso
                ((H.naturality f).symm.app ((componentEquivalence H hH U).inverse.obj x)) ≪≫
              (componentEquivalence H hH V).unitIso.symm.app
                ((F.map f.op.toLoc).toFunctor.obj
                  ((componentEquivalence H hH U).inverse.obj x))).inv_hom_id })
    (by
      intro x y k
      exact
        ((Functor.whiskerRight
            (Functor.whiskerRight (componentEquivalence H hH U).counitIso.inv
              (G.map f.op.toLoc).toFunctor)
            (componentEquivalence H hH V).inverse) ≫
          (Functor.whiskerRight
            (Functor.whiskerLeft (componentEquivalence H hH U).inverse (H.naturality f).inv)
            (componentEquivalence H hH V).inverse) ≫
          (Functor.whiskerLeft
            ((componentEquivalence H hH U).inverse ⋙ (F.map f.op.toLoc).toFunctor)
            (componentEquivalence H hH V).unitIso.inv)).naturality k)


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward component maps the inverse comparison to its counit formula. -/
theorem inverseNaturality_hom_map {U V : C} (f : V ⟶ U) (x : G.obj (.mk (op U))) :
    (componentEquivalence H hH V).functor.map ((inverseNaturality H hH f).hom.app x) =
      (componentEquivalence H hH V).counitIso.hom.app ((G.map f.op.toLoc).toFunctor.obj x) ≫
        (G.map f.op.toLoc).toFunctor.map ((componentEquivalence H hH U).counitIso.inv.app x) ≫
        (H.naturality f).inv.app ((componentEquivalence H hH U).inverse.obj x) := by
  dsimp only [inverseNaturality, NatIso.ofComponents_hom_app]
  simp only [Functor.map_comp, Equivalence.fun_inv_map, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← (componentEquivalence H hH V).counit_app_functor]
  dsimp only [Equivalence.counit, Equivalence.counitInv]
  erw [Iso.inv_hom_id_app, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward component maps the inverse comparison in the opposite direction. -/
theorem inverseNaturality_inv_map {U V : C} (f : V ⟶ U) (x : G.obj (.mk (op U))) :
    (componentEquivalence H hH V).functor.map ((inverseNaturality H hH f).inv.app x) =
      (H.naturality f).hom.app ((componentEquivalence H hH U).inverse.obj x) ≫
        (G.map f.op.toLoc).toFunctor.map ((componentEquivalence H hH U).counitIso.hom.app x) ≫
        (componentEquivalence H hH V).counitIso.inv.app ((G.map f.op.toLoc).toFunctor.obj x) := by
  apply (cancel_mono ((componentEquivalence H hH V).functor.map
    ((inverseNaturality H hH f).hom.app x))).1
  rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]
  rw [inverseNaturality_hom_map]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id,
    Category.id_comp, Iso.hom_inv_id_app]
  erw [Functor.map_id, Category.id_comp, Iso.hom_inv_id_app] <;> rfl


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse indexed functor has actual component inverse functors and mates. -/
def inverseIndexed : IndexedFunctor (𝟭 C) G F where
  app U := (componentEquivalence H hH U).inverse
  naturality f := inverseNaturality H hH f
  naturality_id := by
    intro U x
    dsimp only [Functor.id_obj]
    have hF : F.mapIdOp' U ((𝟭 C).map (𝟙 U)) ((𝟭 C).map_id U) = F.mapIdOp U :=
      F.mapId'_eq_mapId _
    have hG : G.mapIdOp' U ((𝟭 C).map (𝟙 U)) ((𝟭 C).map_id U) = G.mapIdOp U :=
      G.mapId'_eq_mapId _
    rw [hF]
    have hid := H.naturality_id U ((componentEquivalence H hH U).inverse.obj x)
    dsimp only [Functor.id_obj] at hid
    rw [hG] at hid
    have hn := (G.mapIdOp U).inv.toNatTrans.naturality
      ((componentEquivalence H hH U).counitIso.inv.app x)
    apply (componentEquivalence H hH U).functor.map_injective
    rw [Functor.map_comp, inverseNaturality_hom_map]
    simp only [Equivalence.fun_inv_map, Category.assoc, Equivalence.counit,
      Equivalence.counitInv, Iso.inv_hom_id_app_assoc]
    change (componentEquivalence H hH U).counitIso.hom.app x ≫
      (G.mapIdOp U).inv.toNatTrans.app x ≫
      (G.map (𝟙 U).op.toLoc).toFunctor.map
        ((componentEquivalence H hH U).counitIso.inv.app x) ≫
      (H.naturality (𝟙 U)).inv.app ((componentEquivalence H hH U).inverse.obj x) = _
    erw [← reassoc_of% hn]
    erw [Iso.hom_inv_id_app_assoc]
    erw [← hid]
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] <;> rfl
  naturality_comp := by
    intro U V W f g x
    have hF : F.mapCompOp' ((𝟭 C).map f) ((𝟭 C).map g) ((𝟭 C).map (g ≫ f))
        ((𝟭 C).map_comp g f).symm = F.mapCompOp f g := F.mapComp'_eq_mapComp _ _
    have hG : G.mapCompOp' ((𝟭 C).map f) ((𝟭 C).map g) ((𝟭 C).map (g ≫ f))
        ((𝟭 C).map_comp g f).symm = G.mapCompOp f g := G.mapComp'_eq_mapComp _ _
    rw [hF]
    let z := (componentEquivalence H hH U).inverse.obj x
    let α := (componentEquivalence H hH W).functor.mapIso
      ((Cat.Hom.toNatIso (F.mapCompOp f g)).app z)
    let β := (H.naturality g).app ((F.map f.op.toLoc).toFunctor.obj z)
    let γ := (G.map g.op.toLoc).toFunctor.mapIso ((H.naturality f).app z)
    let δ := (Cat.Hom.toNatIso (G.mapCompOp f g)).app ((H.app U).obj z)
    let ε := (H.naturality (g ≫ f)).app z
    have h : ε.hom ≫ δ.hom = α.hom ≫ β.hom ≫ γ.hom := by
      have hh := H.naturality_comp f g z
      rw [hG] at hh
      exact hh
    have hcomp : ε.inv ≫ α.hom = δ.hom ≫ γ.inv ≫ β.inv := by
      apply (cancel_mono (β.hom ≫ γ.hom)).1
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← h]
      simp only [Iso.inv_hom_id_assoc]
    dsimp only [ε, α, δ, γ, β, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso] at hcomp
    have hnG := (G.mapCompOp f g).hom.toNatTrans.naturality
      ((componentEquivalence H hH U).counitIso.inv.app x)
    have hn := (H.naturality g).inv.naturality ((inverseNaturality H hH f).hom.app x)
    apply (componentEquivalence H hH W).functor.map_injective
    simp only [Functor.map_comp, Category.assoc]
    erw [inverseNaturality_hom_map H hH (g ≫ f), inverseNaturality_hom_map H hH g,
      (componentEquivalence H hH W).fun_inv_map]
    dsimp only [Equivalence.counit, Equivalence.counitInv]
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj] at hnG ⊢
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [hcomp, reassoc_of% hnG, ← hn]
    dsimp only [Functor.comp_map]
    erw [inverseNaturality_hom_map H hH f]
    simp only [Functor.map_comp, Category.assoc]
    have hc := ((G.map g.op.toLoc).toFunctor.mapIso
      ((componentEquivalence H hH V).counitIso.app ((G.map f.op.toLoc).toFunctor.obj x))).inv_hom_id
    dsimp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv] at hc
    erw [reassoc_of% hc] <;> rfl

variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The component counits commute with descent compatibility morphisms. -/
theorem descentCounit_hom_comm (D : G.DescentData f)
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (G.map f₁.op.toLoc).toFunctor.map ((componentEquivalence H hH (X i₁)).counitIso.hom.app (D.obj i₁)) ≫
      D.hom q f₁ f₂ hf₁ hf₂ =
    (((inverseIndexed H hH).mapDescentData f ⋙ H.mapDescentData f).obj D).hom q f₁ f₂ hf₁ hf₂ ≫
      (G.map f₂.op.toLoc).toFunctor.map ((componentEquivalence H hH (X i₂)).counitIso.hom.app (D.obj i₂)) := by
  dsimp only [Functor.comp_obj, mapDescentData, mapDescentData.Object.apply,
    mapDescentData.Object.Hom.apply, mapHom, inverseIndexed]
  simp only [Functor.map_comp, Category.assoc]
  erw [inverseNaturality_inv_map, inverseNaturality_hom_map,
    (componentEquivalence H hH Y).fun_inv_map]
  dsimp only [Equivalence.counit, Equivalence.counitInv]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    Functor.map_id, Category.comp_id]
  erw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id, Category.comp_id]


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The component units commute with descent compatibility morphisms. -/
theorem descentUnit_hom_comm (D : F.DescentData f)
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (F.map f₁.op.toLoc).toFunctor.map ((componentEquivalence H hH (X i₁)).unitIso.hom.app (D.obj i₁)) ≫
      ((H.mapDescentData f ⋙ (inverseIndexed H hH).mapDescentData f).obj D).hom q f₁ f₂ hf₁ hf₂ =
    D.hom q f₁ f₂ hf₁ hf₂ ≫
      (F.map f₂.op.toLoc).toFunctor.map ((componentEquivalence H hH (X i₂)).unitIso.hom.app (D.obj i₂)) := by
  let E := (H.mapDescentData f).obj D
  let Q := Pseudofunctor.DescentData.isoMk
    (D₁ := ((inverseIndexed H hH).mapDescentData f ⋙ H.mapDescentData f).obj E)
    (D₂ := E)
    (fun i ↦ (componentEquivalence H hH (X i)).counitIso.app (E.obj i))
    (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ descentCounit_hom_comm H hH f E q f₁ f₂ hf₁ hf₂)
  have hc := Q.inv.comm q f₁ f₂ hf₁ hf₂
  apply (componentEquivalence H hH Y).functor.map_injective
  simp only [Functor.map_comp]
  apply (cancel_epi ((H.naturality f₁).inv.app (D.obj i₁))).1
  apply (cancel_mono ((H.naturality f₂).hom.app
    ((componentEquivalence H hH (X i₂)).inverse.obj ((H.app (X i₂)).obj (D.obj i₂))))).1
  simp only [Category.assoc]
  erw [← (H.naturality f₁).inv.naturality_assoc,
    (H.naturality f₂).hom.naturality]
  dsimp only [Functor.comp_map]
  erw [← (componentEquivalence H hH (X i₁)).counitInv_app_functor,
    ← (componentEquivalence H hH (X i₂)).counitInv_app_functor]
  dsimp only [Q, Pseudofunctor.DescentData.isoMk, E, Functor.comp_obj,
    mapDescentData, mapDescentData.Object.apply, mapDescentData.Object.Hom.apply, mapHom] at hc
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.id_map, Iso.app_inv,
    Equivalence.counitInv, mapDescentData, mapDescentData.Object.apply,
    mapDescentData.Object.Hom.apply, mapHom, inverseIndexed] at hc ⊢
  simp only [Category.assoc] at hc ⊢
  convert hc using 1 <;> rfl



/-- The descent unit is the actual component unit on every local object. -/
def descentUnit : 𝟭 (F.DescentData f) ≅
    H.mapDescentData f ⋙ (inverseIndexed H hH).mapDescentData f :=
  NatIso.ofComponents
    (fun D ↦
      { hom := { hom i := (componentEquivalence H hH (X i)).unitIso.hom.app (D.obj i)
                 comm := fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
                   descentUnit_hom_comm H hH f D q f₁ f₂ hf₁ hf₂ }
        inv := { hom i := (componentEquivalence H hH (X i)).unitIso.inv.app (D.obj i)
                 comm := by
                   intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
                   exact (Pseudofunctor.DescentData.isoMk
                     (D₁ := D)
                     (D₂ := (H.mapDescentData f ⋙ (inverseIndexed H hH).mapDescentData f).obj D)
                     (fun i ↦ (componentEquivalence H hH (X i)).unitIso.app (D.obj i))
                     (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
                       descentUnit_hom_comm H hH f D q f₁ f₂ hf₁ hf₂)).inv.comm
                         q f₁ f₂ hf₁ hf₂ }
        hom_inv_id := by
          apply Pseudofunctor.DescentData.hom_ext
          intro i
          exact (componentEquivalence H hH (X i)).unitIso.hom_inv_id_app (D.obj i)
        inv_hom_id := by
          apply Pseudofunctor.DescentData.hom_ext
          intro i
          exact (componentEquivalence H hH (X i)).unitIso.inv_hom_id_app (D.obj i) })
    (by
      intro D E φ
      apply Pseudofunctor.DescentData.hom_ext
      intro i
      exact (componentEquivalence H hH (X i)).unitIso.hom.naturality (φ.hom i))

/-- The descent counit is the actual component counit on every local object. -/
def descentCounit :
    (inverseIndexed H hH).mapDescentData f ⋙ H.mapDescentData f ≅ 𝟭 (G.DescentData f) :=
  NatIso.ofComponents
    (fun D ↦
      { hom := { hom i := (componentEquivalence H hH (X i)).counitIso.hom.app (D.obj i)
                 comm := fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
                   descentCounit_hom_comm H hH f D q f₁ f₂ hf₁ hf₂ }
        inv := { hom i := (componentEquivalence H hH (X i)).counitIso.inv.app (D.obj i)
                 comm := by
                   intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
                   exact (Pseudofunctor.DescentData.isoMk
                     (D₁ := ((inverseIndexed H hH).mapDescentData f ⋙ H.mapDescentData f).obj D)
                     (D₂ := D)
                     (fun i ↦ (componentEquivalence H hH (X i)).counitIso.app (D.obj i))
                     (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
                       descentCounit_hom_comm H hH f D q f₁ f₂ hf₁ hf₂)).inv.comm
                         q f₁ f₂ hf₁ hf₂ }
        hom_inv_id := by
          apply Pseudofunctor.DescentData.hom_ext
          intro i
          exact (componentEquivalence H hH (X i)).counitIso.hom_inv_id_app (D.obj i)
        inv_hom_id := by
          apply Pseudofunctor.DescentData.hom_ext
          intro i
          exact (componentEquivalence H hH (X i)).counitIso.inv_hom_id_app (D.obj i) })
    (by
      intro D E φ
      apply Pseudofunctor.DescentData.hom_ext
      intro i
      exact (componentEquivalence H hH (X i)).counitIso.hom.naturality (φ.hom i))

/-- The descent equivalence retains actual forward/inverse actions and units. -/
def descentEquivalence : F.DescentData f ≌ G.DescentData f where
  functor := H.mapDescentData f
  inverse := (inverseIndexed H hH).mapDescentData f
  unitIso := descentUnit H hH f
  counitIso := descentCounit H hH f
  functor_unitIso_comp := by
    intro D
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact (componentEquivalence H hH (X i)).functor_unitIso_comp (D.obj i)

set_option backward.isDefEq.respectTransparency false in
/-- Composition coherence with a specified composite arrow. -/
theorem toDescentDataIso_naturality_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (q : W ⟶ U)
    (hq : g ≫ f = q) (x : F.obj (.mk (op U))) :
    (H.naturality q).hom.app x ≫
      (G.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc (by cases hq; rfl)).hom.toNatTrans.app ((H.app U).obj x) =
    (H.app W).map ((F.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc (by cases hq; rfl)).hom.toNatTrans.app x) ≫
      (H.naturality g).hom.app ((F.map f.op.toLoc).toFunctor.obj x) ≫
      (G.map g.op.toLoc).toFunctor.map ((H.naturality f).hom.app x) := by
  subst q
  have hF : F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc (by rfl) =
      F.mapCompOp f g := F.mapComp'_eq_mapComp _ _
  rw [hF]
  exact H.naturality_comp f g x


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction comparisons commute with the canonical descent compatibility morphisms. -/
theorem toDescentDataIso_hom_comm (x : F.obj (.mk (op S)))
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (G.map f₁.op.toLoc).toFunctor.map ((H.naturality (f i₁)).hom.app x) ≫
        ((H.app S ⋙ G.toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂ =
      ((F.toDescentData f ⋙ H.mapDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂ ≫
        (G.map f₂.op.toLoc).toFunctor.map ((H.naturality (f i₂)).hom.app x) := by
  let α₁ := (H.app Y).mapIso ((Cat.Hom.toNatIso
    (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by cases hf₁; rfl))).app x)
  let α₂ := (H.app Y).mapIso ((Cat.Hom.toNatIso
    (F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by cases hf₂; rfl))).app x)
  let β₁ := (H.naturality f₁).app ((F.map (f i₁).op.toLoc).toFunctor.obj x)
  let β₂ := (H.naturality f₂).app ((F.map (f i₂).op.toLoc).toFunctor.obj x)
  let γ₁ := (G.map f₁.op.toLoc).toFunctor.mapIso ((H.naturality (f i₁)).app x)
  let γ₂ := (G.map f₂.op.toLoc).toFunctor.mapIso ((H.naturality (f i₂)).app x)
  let δ₁ := (Cat.Hom.toNatIso
    (G.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by cases hf₁; rfl))).app ((H.app S).obj x)
  let δ₂ := (Cat.Hom.toNatIso
    (G.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by cases hf₂; rfl))).app ((H.app S).obj x)
  let e := (H.naturality q).app x
  have h₁ : e.hom ≫ δ₁.hom = α₁.hom ≫ β₁.hom ≫ γ₁.hom :=
    toDescentDataIso_naturality_comp H (f i₁) f₁ q hf₁ x
  have h₂ : e.hom ≫ δ₂.hom = α₂.hom ≫ β₂.hom ≫ γ₂.hom :=
    toDescentDataIso_naturality_comp H (f i₂) f₂ q hf₂ x
  have hr₁ : γ₁.hom ≫ δ₁.inv = β₁.inv ≫ α₁.inv ≫ e.hom := by
    apply (cancel_mono δ₁.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h₁]
    simp only [Iso.inv_hom_id_assoc]
  dsimp only [Functor.comp_obj, Pseudofunctor.toDescentData, mapDescentData,
    mapDescentData.Object.apply, mapDescentData.Object.Hom.apply,
    Pseudofunctor.DescentData.ofObj, mapHom]
  rw [Functor.map_comp]
  change γ₁.hom ≫ δ₁.inv ≫ δ₂.hom =
    (β₁.inv ≫ (α₁.inv ≫ α₂.hom) ≫ β₂.hom) ≫ γ₂.hom
  rw [← Category.assoc, hr₁]
  simp only [Category.assoc]
  rw [h₂]



/-- Restricting a global object commutes with original indexed transport. -/
def toDescentDataIso :
    F.toDescentData f ⋙ H.mapDescentData f ≅ H.app S ⋙ G.toDescentData f :=
  NatIso.ofComponents
    (fun x ↦
      { hom := { hom i := (H.naturality (f i)).hom.app x
                 comm := fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
                   toDescentDataIso_hom_comm H f x q f₁ f₂ hf₁ hf₂ }
        inv := { hom i := (H.naturality (f i)).inv.app x
                 comm := by
                   intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
                   exact (Pseudofunctor.DescentData.isoMk
                     (D₁ := (F.toDescentData f ⋙ H.mapDescentData f).obj x)
                     (D₂ := (H.app S ⋙ G.toDescentData f).obj x)
                     (fun i ↦ (H.naturality (f i)).app x)
                     (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
                       toDescentDataIso_hom_comm H f x q f₁ f₂ hf₁ hf₂)).inv.comm
                         q f₁ f₂ hf₁ hf₂ }
        hom_inv_id := by
          apply Pseudofunctor.DescentData.hom_ext
          intro i
          exact (H.naturality (f i)).hom_inv_id_app x
        inv_hom_id := by
          apply Pseudofunctor.DescentData.hom_ext
          intro i
          exact (H.naturality (f i)).inv_hom_id_app x })
    (by
      intro x y φ
      apply Pseudofunctor.DescentData.hom_ext
      intro i
      exact (H.naturality (f i)).hom.naturality φ)

/-- A target descent morphism is transported back, amalgamated using the
original supplied prestack, and transported forward by actual component maps. -/
def descentPreimage (J : GrothendieckTopology C) (hF : F.IsPrestack J)
    (hf : Sieve.ofArrows X f ∈ J S)
    {a b : G.obj (.mk (op S))} (γ : (G.toDescentData f).obj a ⟶ (G.toDescentData f).obj b) : a ⟶ b := by
  let K := inverseIndexed H hH
  let α := toDescentDataIso K f
  let δ := (α.inv.app a) ≫ (K.mapDescentData f).map γ ≫ (α.hom.app b)
  letI : F.IsPrestack J := hF
  let φ := (F.fullyFaithfulToDescentData f hf).preimage δ
  exact (componentEquivalence H hH S).counitIso.inv.app a ≫
    (H.app S).map φ ≫ (componentEquivalence H hH S).counitIso.hom.app b

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Full faithfulness stores that actual transported preimage. -/
def fullyFaithfulDescent (J : GrothendieckTopology C) (hF : F.IsPrestack J)
    (hf : Sieve.ofArrows X f ∈ J S) : (G.toDescentData f).FullyFaithful where
  preimage := descentPreimage H hH f J hF hf
  map_preimage := by
    intro a b γ
    let K := inverseIndexed H hH
    let α := toDescentDataIso K f
    let δ := α.inv.app a ≫ (K.mapDescentData f).map γ ≫ α.hom.app b
    letI : F.IsPrestack J := hF
    let φ := (F.fullyFaithfulToDescentData f hf).preimage δ
    have hζ : (K.app S).map (descentPreimage H hH f J hF hf γ) = φ := by
      change (componentEquivalence H hH S).inverse.map
        ((componentEquivalence H hH S).counitIso.inv.app a ≫
          (componentEquivalence H hH S).functor.map φ ≫
          (componentEquivalence H hH S).counitIso.hom.app b) = φ
      simp only [Functor.map_comp, Equivalence.inv_fun_map,
        ← Equivalence.unit_app_inverse, ← Equivalence.unitInv_app_inverse,
        Category.assoc, Iso.hom_inv_id_app_assoc]
      dsimp only [Equivalence.unit, Equivalence.unitInv]
      erw [Iso.hom_inv_id_app, Category.comp_id]
    have h : (K.mapDescentData f).map
        ((G.toDescentData f).map (descentPreimage H hH f J hF hf γ)) =
        (K.mapDescentData f).map γ := by
      apply (cancel_mono (α.hom.app b)).1
      change (G.toDescentData f ⋙ K.mapDescentData f).map
        (descentPreimage H hH f J hF hf γ) ≫ α.hom.app b = _
      rw [α.hom.naturality]
      change α.hom.app a ≫ (F.toDescentData f).map
        ((K.app S).map (descentPreimage H hH f J hF hf γ)) = _
      rw [hζ]
      change α.hom.app a ≫ (F.toDescentData f).map
        ((F.fullyFaithfulToDescentData f hf).preimage δ) = _
      rw [Functor.FullyFaithful.map_preimage]
      dsimp only [δ]
      simp only [Iso.hom_inv_id_app_assoc]
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    apply (componentEquivalence H hH (X i)).inverse.map_injective
    exact congrArg (fun z ↦ z.hom i) h
  preimage_map := by
    intro a b ψ
    let K := inverseIndexed H hH
    let α := toDescentDataIso K f
    letI : F.IsPrestack J := hF
    have hδ : α.inv.app a ≫ (K.mapDescentData f).map ((G.toDescentData f).map ψ) ≫ α.hom.app b =
        (F.toDescentData f).map ((K.app S).map ψ) :=
      NatIso.naturality_1 α ψ
    change (componentEquivalence H hH S).counitIso.inv.app a ≫
      (H.app S).map ((F.fullyFaithfulToDescentData f hf).preimage
        (α.inv.app a ≫ (K.mapDescentData f).map ((G.toDescentData f).map ψ) ≫ α.hom.app b)) ≫
        (componentEquivalence H hH S).counitIso.hom.app b = ψ
    rw [hδ, Functor.FullyFaithful.preimage_map]
    exact NatIso.naturality_1 (componentEquivalence H hH S).counitIso ψ

include H hH in
/-- Prestack transport uses the implemented native covering-sieve bridge. -/
theorem isPrestackOfEquivalences (J : GrothendieckTopology C) (hF : F.IsPrestack J) : G.IsPrestack J :=
  Pseudofunctor.IsPrestack.of_isPrestackFor fun S R hR ↦
    { nonempty_fullyFaithful := ⟨fullyFaithfulDescent H hH
        (fun I : R.arrows.category ↦ I.obj.hom) J hF (by simpa only [Sieve.ofArrows_category] using hR)⟩ }

/-- The actual source glue object is chosen from the supplied source stack's
implemented essential-surjectivity witness, then mapped by the component. -/
def glueObject (J : GrothendieckTopology C) (hF : F.IsStack J)
    (R : J.Cover S) (D : G.DescentData (fun I : (R : Sieve S).arrows.category ↦ I.obj.hom)) :
    G.obj (.mk (op S)) := by
  letI : F.IsStack J := hF
  let K := inverseIndexed H hH
  let E := F.toDescentData (fun I : (R : Sieve S).arrows.category ↦ I.obj.hom)
  letI : E.EssSurj := Pseudofunctor.IsStack.essSurj_of_sieve F (R : Sieve S) R.condition
  exact (H.app S).obj (E.objPreimage ((K.mapDescentData _).obj D))

/-- The comparison glues the supplied datum through the actual source glue
isomorphism and the explicit descent counit. -/
def glueComparison (J : GrothendieckTopology C) (hF : F.IsStack J)
    (R : J.Cover S) (D : G.DescentData (fun I : (R : Sieve S).arrows.category ↦ I.obj.hom)) :
    (G.toDescentData (fun I : (R : Sieve S).arrows.category ↦ I.obj.hom)).obj
      (glueObject H hH J hF R D) ≅ D := by
  letI : F.IsStack J := hF
  let K := inverseIndexed H hH
  let family := fun I : (R : Sieve S).arrows.category ↦ I.obj.hom
  let E := F.toDescentData family
  letI : E.EssSurj := Pseudofunctor.IsStack.essSurj_of_sieve F (R : Sieve S) R.condition
  let D' := (K.mapDescentData family).obj D
  let x := E.objPreimage D'
  exact (toDescentDataIso H family).symm.app x ≪≫
    (H.mapDescentData family).mapIso (E.objObjPreimageIso D') ≪≫
      (descentCounit H hH family).app D

include H hH in
/-- Stack transport packages actual target preimages, glue objects and isos. -/
theorem isStackOfEquivalences (J : GrothendieckTopology C) (hF : F.IsStack J) : G.IsStack J where
  toIsPrestack := isPrestackOfEquivalences H hH J hF.toIsPrestack
  essSurj_of_sieve R hR :=
    { mem_essImage := fun D ↦ ⟨glueObject H hH J hF ⟨R, hR⟩ D,
        ⟨glueComparison H hH J hF ⟨R, hR⟩ D⟩⟩ }

end CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor
