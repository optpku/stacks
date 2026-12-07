module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Basic

import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic transport of descent data

This leaf constructs the functor on categories of descent data induced by an indexed functor
over the identity of the base category.  It contains the object and morphism constructions and
their componentwise computation rules, but not functoriality in modifications or fiberwise
properties.
-/

@[expose] public section

universe t uC vC uF vF uG vG

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
variable (H : IndexedFunctor (𝟭 C) F G)
variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

/-- The compatibility morphism of the image of a descent datum under an indexed functor over
the identity base functor. -/
@[stacks 026E "indexed-functor descent compatibility morphism"]
def mapDescentData.Object.Hom.apply (D : F.DescentData f)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (G.map f₁.op.toLoc).toFunctor.obj ((H.app (X i₁)).obj (D.obj i₁)) ⟶
      (G.map f₂.op.toLoc).toFunctor.obj ((H.app (X i₂)).obj (D.obj i₂)) :=
  H.mapHom f₁ f₂ (D.hom q f₁ f₂ hf₁ hf₂)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The mapped compatibility morphisms commute with further restriction. -/
@[stacks 026E "indexed-functor descent compatibility restriction"]
theorem mapDescentData.Object.Hom.pull (D : F.DescentData f)
    ⦃Y' Y : C⦄ (g : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S)
    (hq : g ≫ q = q') ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (gf₁ : Y' ⟶ X i₁) (gf₂ : Y' ⟶ X i₂)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂)
    {hgf₁f : gf₁ ≫ f i₁ = q'} {hgf₂f : gf₂ ≫ f i₂ = q'} :
    pullHom (mapDescentData.Object.Hom.apply H f D q f₁ f₂ hf₁ hf₂)
        g gf₁ gf₂ hgf₁ hgf₂ =
      mapDescentData.Object.Hom.apply H f D q' gf₁ gf₂ hgf₁f hgf₂f := by
  subst gf₁ gf₂ q'
  unfold mapDescentData.Object.Hom.apply
  rw [← D.pullHom_hom g q (g ≫ q) rfl f₁ f₂ hf₁ hf₂
    (g ≫ f₁) (g ≫ f₂) rfl rfl]
  let α₁ := (H.app Y').mapIso ((Cat.Hom.toNatIso (F.mapCompOp' f₁ g (g ≫ f₁) rfl)).app (D.obj i₁))
  let α₂ := (H.app Y').mapIso ((Cat.Hom.toNatIso (F.mapCompOp' f₂ g (g ≫ f₂) rfl)).app (D.obj i₂))
  let β₁ := (H.naturality g).app ((F.map f₁.op.toLoc).toFunctor.obj (D.obj i₁))
  let β₂ := (H.naturality g).app ((F.map f₂.op.toLoc).toFunctor.obj (D.obj i₂))
  let γ₁ := (G.map g.op.toLoc).toFunctor.mapIso ((H.naturality f₁).app (D.obj i₁))
  let γ₂ := (G.map g.op.toLoc).toFunctor.mapIso ((H.naturality f₂).app (D.obj i₂))
  let δ₁ := (Cat.Hom.toNatIso (G.mapCompOp' f₁ g (g ≫ f₁) rfl)).app ((H.app (X i₁)).obj (D.obj i₁))
  let δ₂ := (Cat.Hom.toNatIso (G.mapCompOp' f₂ g (g ≫ f₂) rfl)).app ((H.app (X i₂)).obj (D.obj i₂))
  let e₁ := (H.naturality (g ≫ f₁)).app (D.obj i₁)
  let e₂ := (H.naturality (g ≫ f₂)).app (D.obj i₂)
  have h₁ : e₁.hom ≫ δ₁.hom = α₁.hom ≫ β₁.hom ≫ γ₁.hom := by
    have hF : F.mapCompOp' f₁ g (g ≫ f₁) rfl = F.mapCompOp f₁ g :=
      F.mapComp'_eq_mapComp _ _
    have hc := H.naturality_comp f₁ g (D.obj i₁)
    rw [← hF] at hc
    exact hc
  have h₂ : e₂.hom ≫ δ₂.hom = α₂.hom ≫ β₂.hom ≫ γ₂.hom := by
    have hF : F.mapCompOp' f₂ g (g ≫ f₂) rfl = F.mapCompOp f₂ g :=
      F.mapComp'_eq_mapComp _ _
    have hc := H.naturality_comp f₂ g (D.obj i₂)
    rw [← hF] at hc
    exact hc
  have hn := (H.naturality g).hom.naturality (D.hom q f₁ f₂ hf₁ hf₂)
  simp only [Functor.comp_map, Functor.id_map] at hn
  dsimp only [pullHom, mapHom]
  simp only [Functor.map_comp]
  change δ₁.hom ≫ (γ₁.inv ≫
      (G.map g.op.toLoc).toFunctor.map ((H.app Y).map (D.hom q f₁ f₂ hf₁ hf₂)) ≫ γ₂.hom) ≫ δ₂.inv =
    e₁.inv ≫ (α₁.hom ≫
      (H.app Y').map ((F.map g.op.toLoc).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂)) ≫ α₂.inv) ≫ e₂.hom
  apply (cancel_epi e₁.hom).1
  apply (cancel_mono δ₂.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h₁, h₂]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi α₁.hom).2
  rw [← Category.assoc, ← Category.assoc]
  apply (cancel_mono γ₂.hom).2
  exact hn.symm

/-- The mapped compatibility morphism from a restricted object to itself is the identity. -/
@[stacks 026E "indexed-functor descent compatibility identity"]
theorem mapDescentData.Object.Hom.self (D : F.DescentData f)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i : ι⦄
    (g : Y ⟶ X i) (hg : g ≫ f i = q) :
    mapDescentData.Object.Hom.apply H f D q g g hg hg = 𝟙 _ := by
  unfold mapDescentData.Object.Hom.apply
  rw [D.hom_self q g hg]
  exact H.mapHom_id g (D.obj i)

/-- The mapped compatibility morphisms satisfy the cocycle composition law. -/
@[stacks 026E "indexed-functor descent compatibility composition"]
theorem mapDescentData.Object.Hom.comp (D : F.DescentData f)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ i₃ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (f₃ : Y ⟶ X i₃)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (hf₃ : f₃ ≫ f i₃ = q) :
    mapDescentData.Object.Hom.apply H f D q f₁ f₂ hf₁ hf₂ ≫
        mapDescentData.Object.Hom.apply H f D q f₂ f₃ hf₂ hf₃ =
      mapDescentData.Object.Hom.apply H f D q f₁ f₃ hf₁ hf₃ := by
  unfold mapDescentData.Object.Hom.apply
  calc
    H.mapHom f₁ f₂ (D.hom q f₁ f₂ hf₁ hf₂) ≫
        H.mapHom f₂ f₃ (D.hom q f₂ f₃ hf₂ hf₃) =
      H.mapHom f₁ f₃ (D.hom q f₁ f₂ hf₁ hf₂ ≫ D.hom q f₂ f₃ hf₂ hf₃) :=
        (H.mapHom_comp f₁ f₂ f₃ _ _).symm
    _ = H.mapHom f₁ f₃ (D.hom q f₁ f₃ hf₁ hf₃) := by rw [D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃]

/-- Transport a descent datum through an indexed functor over the identity base functor. -/
@[stacks 026E "indexed-functor descent object transport"]
def mapDescentData.Object.apply (H : IndexedFunctor (𝟭 C) F G)
    (D : F.DescentData f) : G.DescentData f where
  obj i := (H.app (X i)).obj (D.obj i)
  hom _ q _ _ f₁ f₂ hf₁ hf₂ :=
    mapDescentData.Object.Hom.apply H f D q f₁ f₂ hf₁ hf₂
  pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    mapDescentData.Object.Hom.pull H f D g q q' hq
      f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
  hom_self _ q _ g hg := mapDescentData.Object.Hom.self H f D q g hg
  hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
    mapDescentData.Object.Hom.comp H f D q f₁ f₂ f₃ hf₁ hf₂ hf₃

/-- Mapping the objects of a descent datum is computed componentwise by the indexed functor. -/
@[simp, stacks 026E "indexed-functor descent object transport computation"]
theorem mapDescentData.Object.obj (D : F.DescentData f) (i : ι) :
    (mapDescentData.Object.apply f H D).obj i =
      (H.app (X i)).obj (D.obj i) := rfl

/-- Mapping the compatibility morphisms of a descent datum is `IndexedFunctor.mapHom`. -/
@[simp, stacks 026E "indexed-functor descent compatibility computation"]
theorem mapDescentData.Object.hom (D : F.DescentData f)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (mapDescentData.Object.apply f H D).hom q f₁ f₂ hf₁ hf₂ =
      H.mapHom f₁ f₂ (D.hom q f₁ f₂ hf₁ hf₂) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Componentwise mapping of a morphism of descent data respects its compatibility squares. -/
@[stacks 026E "indexed-functor descent morphism compatibility"]
theorem mapDescentData.Map.comm
    {D₁ D₂ : F.DescentData f} (φ : D₁ ⟶ D₂)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (G.map f₁.op.toLoc).toFunctor.map ((H.app (X i₁)).map (φ.hom i₁)) ≫
        (mapDescentData.Object.apply f H D₂).hom q f₁ f₂ hf₁ hf₂ =
      (mapDescentData.Object.apply f H D₁).hom q f₁ f₂ hf₁ hf₂ ≫
        (G.map f₂.op.toLoc).toFunctor.map ((H.app (X i₂)).map (φ.hom i₂)) := by
  have h₁ := (H.naturality f₁).inv.naturality (φ.hom i₁)
  have h₂ := (H.naturality f₂).hom.naturality (φ.hom i₂)
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂
  dsimp only [mapDescentData.Object.apply, mapDescentData.Object.Hom.apply, mapHom]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← h₂, ← Functor.map_comp_assoc,
    φ.comm q f₁ f₂ hf₁ hf₂, Functor.map_comp_assoc]

/-- Transport a morphism of descent data componentwise through an indexed functor. -/
@[stacks 026E "indexed-functor descent morphism transport"]
def mapDescentData.Map.apply (H : IndexedFunctor (𝟭 C) F G)
    {D₁ D₂ : F.DescentData f} (φ : D₁ ⟶ D₂) :
    mapDescentData.Object.apply f H D₁ ⟶
      mapDescentData.Object.apply f H D₂ where
  hom i := (H.app (X i)).map (φ.hom i)
  comm _ q _ _ f₁ f₂ hf₁ hf₂ :=
    mapDescentData.Map.comm H f φ q f₁ f₂ hf₁ hf₂

/-- Mapping an identity morphism of descent data gives the identity morphism. -/
@[simp, stacks 026E "indexed-functor descent morphism identity"]
theorem mapDescentData.Map.id (D : F.DescentData f) :
    mapDescentData.Map.apply f H (𝟙 D) =
      𝟙 (mapDescentData.Object.apply f H D) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  change (H.app (X i)).map (𝟙 (D.obj i)) = 𝟙 _
  exact (H.app (X i)).map_id _

/-- Mapping a composite morphism of descent data gives the composite of the mapped morphisms. -/
@[simp, stacks 026E "indexed-functor descent morphism composition"]
theorem mapDescentData.Map.comp
    {D₁ D₂ D₃ : F.DescentData f} (φ : D₁ ⟶ D₂) (ψ : D₂ ⟶ D₃) :
    mapDescentData.Map.apply f H (φ ≫ ψ) =
      mapDescentData.Map.apply f H φ ≫
        mapDescentData.Map.apply f H ψ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  change (H.app (X i)).map (φ.hom i ≫ ψ.hom i) =
    (H.app (X i)).map (φ.hom i) ≫ (H.app (X i)).map (ψ.hom i)
  exact (H.app (X i)).map_comp _ _

/-- The functor on descent-data categories induced by an indexed functor over the identity
base functor. -/
@[stacks 026E "indexed-functor descent-data transport functor"]
def mapDescentData (H : IndexedFunctor (𝟭 C) F G) :
    F.DescentData f ⥤ G.DescentData f where
  obj := mapDescentData.Object.apply f H
  map := mapDescentData.Map.apply f H
  map_id := mapDescentData.Map.id H f
  map_comp := mapDescentData.Map.comp H f

/-- The object part of `mapDescentData` is `mapDescentData.Object.apply`. -/
@[simp, stacks 026E "indexed-functor descent transport object readout"]
theorem mapDescentData.obj (D : F.DescentData f) :
    (H.mapDescentData f).obj D =
      mapDescentData.Object.apply f H D := rfl

/-- The morphism part of `mapDescentData` is `mapDescentData.Map.apply`. -/
@[simp, stacks 026E "indexed-functor descent transport morphism readout"]
theorem mapDescentData.map
    {D₁ D₂ : F.DescentData f} (φ : D₁ ⟶ D₂) :
    (H.mapDescentData f).map φ =
      mapDescentData.Map.apply f H φ := rfl

/-- On object components, `mapDescentData` applies the corresponding fiber functor. -/
@[simp, stacks 026E "indexed-functor descent transport component object"]
theorem mapDescentData.obj_obj (D : F.DescentData f) (i : ι) :
    ((H.mapDescentData f).obj D).obj i =
      (H.app (X i)).obj (D.obj i) := rfl

/-- On compatibility morphisms, `mapDescentData` applies restricted-hom transport. -/
@[simp, stacks 026E "indexed-functor descent transport compatibility readout"]
theorem mapDescentData.obj_hom (D : F.DescentData f)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((H.mapDescentData f).obj D).hom q f₁ f₂ hf₁ hf₂ =
      H.mapHom f₁ f₂ (D.hom q f₁ f₂ hf₁ hf₂) := rfl

/-- On morphism components, `mapDescentData` applies the corresponding fiber functor. -/
@[simp, stacks 026E "indexed-functor descent transport morphism component"]
theorem mapDescentData.map_hom
    {D₁ D₂ : F.DescentData f} (φ : D₁ ⟶ D₂) (i : ι) :
    ((H.mapDescentData f).map φ).hom i =
      (H.app (X i)).map (φ.hom i) := rfl

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
