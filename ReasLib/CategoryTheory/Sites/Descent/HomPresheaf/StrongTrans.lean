module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Endpoint.Functoriality

/-!
# Strong-transformation action on canonical Hom-presheaves

A pseudonatural transformation between `Cat`-valued pseudofunctors acts on
every canonical Hom-presheaf by conjugating with its naturality isomorphism.
This file owns the pointwise map, its endpoint naturality, and compatibility
with modifications.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {C : Type uC} [Category.{vC} C]

namespace StrongTrans

variable {P Q R : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP}}

/-- The map on one value of a Hom-presheaf induced by a strong transformation. It conjugates
the image of a morphism by the pseudonaturality isomorphism. -/
def presheafHomMapApp
    (η : P ⟶ Q) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) (W : (Over U)ᵒᵖ) :
    (P.presheafHom x y).obj W ⟶
      (Q.presheafHom
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj x)
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj y)).obj W :=
  ↾fun δ ↦
    (η.naturality W.unop.hom.op.toLoc).inv.toNatTrans.app x ≫
      (η.app (LocallyDiscrete.mk (op W.unop.left))).toFunctor.map δ ≫
        (η.naturality W.unop.hom.op.toLoc).hom.toNatTrans.app y

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugation commutes with the pseudofunctor composition constraints. -/
private theorem presheafHomMapApp_comp_aux (η : P ⟶ Q) {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x y : P.obj a) (δ : (P.map f).toFunctor.obj x ⟶ (P.map f).toFunctor.obj y) :
    (Q.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
      (Q.map g).toFunctor.map
        ((η.naturality f).inv.toNatTrans.app x ≫ (η.app b).toFunctor.map δ ≫
          (η.naturality f).hom.toNatTrans.app y) ≫
      (Q.mapComp f g).inv.toNatTrans.app ((η.app a).toFunctor.obj y) =
    (η.naturality (f ≫ g)).inv.toNatTrans.app x ≫
      (η.app c).toFunctor.map
        ((P.mapComp f g).hom.toNatTrans.app x ≫ (P.map g).toFunctor.map δ ≫
          (P.mapComp f g).inv.toNatTrans.app y) ≫
      (η.naturality (f ≫ g)).hom.toNatTrans.app y := by
  have hc (z : P.obj a) :
      (η.app c).toFunctor.map ((P.mapComp f g).inv.toNatTrans.app z) ≫
        (η.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app z) = 𝟙 _ := by
    rw [← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app, Functor.map_id]
  have hn := NatIso.naturality_1 (Cat.Hom.toNatIso (η.naturality g)) δ
  dsimp only [Cat.Hom.toNatIso, Cat.Hom.comp_toFunctor, Functor.comp_map] at hn
  rw [naturality_comp_inv, naturality_comp_hom]
  simp [Functor.map_comp, Category.assoc, reassoc_of% hc, reassoc_of% hn]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugation commutes with the explicitly transported restriction map. -/
private theorem presheafHomMapApp_pullHom_aux (η : P ⟶ Q) {U V V' : C} (f : V ⟶ U) (g : V' ⟶ V)
    (gf : V' ⟶ U) (w : g ≫ f = gf)
    (x y : P.obj (.mk (op U)))
    (δ : (P.map f.op.toLoc).toFunctor.obj x ⟶ (P.map f.op.toLoc).toFunctor.obj y) :
    LocallyDiscreteOpToCat.pullHom
      ((η.naturality f.op.toLoc).inv.toNatTrans.app x ≫
        (η.app (.mk (op V))).toFunctor.map δ ≫
        (η.naturality f.op.toLoc).hom.toNatTrans.app y) g gf gf w w =
    (η.naturality gf.op.toLoc).inv.toNatTrans.app x ≫
      (η.app (.mk (op V'))).toFunctor.map
        (LocallyDiscreteOpToCat.pullHom δ g gf gf w w) ≫
      (η.naturality gf.op.toLoc).hom.toNatTrans.app y := by
  subst gf
  simp only [LocallyDiscreteOpToCat.pullHom]
  have hP : P.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc (by rfl) =
      P.mapComp f.op.toLoc g.op.toLoc := P.mapComp'_eq_mapComp _ _
  have hQ : Q.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc (by rfl) =
      Q.mapComp f.op.toLoc g.op.toLoc := Q.mapComp'_eq_mapComp _ _
  rw [hP, hQ]
  exact presheafHomMapApp_comp_aux η f.op.toLoc g.op.toLoc x y δ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pointwise naturality of `presheafHomMapApp` in an opposite slice morphism. -/
theorem presheafHomMapApp_naturality_pointwise
    (η : P ⟶ Q) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U)))
    {W₁ W₂ : (Over U)ᵒᵖ} (α : W₁ ⟶ W₂)
    (δ : (P.presheafHom x y).obj W₁) :
    ((Q.presheafHom
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj x)
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj y)).map α)
        (presheafHomMapApp η x y W₁ δ) =
      presheafHomMapApp η x y W₂
        (((P.presheafHom x y).map α) δ) := by
  exact presheafHomMapApp_pullHom_aux η W₁.unop.hom α.unop.left W₂.unop.hom
    (Over.w α.unop) x y δ

/-- Naturality of `presheafHomMapApp`, in the form required to construct a natural
transformation of Hom-presheaves. -/
theorem presheafHomMapApp_naturality
    (η : P ⟶ Q) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) :
    ∀ ⦃W₁ W₂ : (Over U)ᵒᵖ⦄ (α : W₁ ⟶ W₂),
      (P.presheafHom x y).map α ≫ presheafHomMapApp η x y W₂ =
        presheafHomMapApp η x y W₁ ≫
          (Q.presheafHom
            ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj x)
            ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj y)).map α := by
  intro W₁ W₂ α
  ext δ
  exact (presheafHomMapApp_naturality_pointwise η x y α δ).symm

/-- The natural transformation of Hom-presheaves induced by a strong transformation. -/
def presheafHomMap
    (η : P ⟶ Q) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) :
    P.presheafHom x y ⟶
      Q.presheafHom
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj x)
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj y) where
  app W := presheafHomMapApp η x y W
  naturality := presheafHomMapApp_naturality η x y

/-- A component of `presheafHomMap` is `presheafHomMapApp`. -/
@[simp]
theorem presheafHomMap_app
    (η : P ⟶ Q) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) (W : (Over U)ᵒᵖ) :
    (presheafHomMap η x y).app W = presheafHomMapApp η x y W := rfl

/-- Evaluation of `presheafHomMap` is conjugation by the pseudonaturality isomorphism. -/
@[simp]
theorem presheafHomMap_app_apply
    (η : P ⟶ Q) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) (W : (Over U)ᵒᵖ)
    (δ : (P.presheafHom x y).obj W) :
    (presheafHomMap η x y).app W δ =
      (η.naturality W.unop.hom.op.toLoc).inv.toNatTrans.app x ≫
        (η.app (LocallyDiscrete.mk (op W.unop.left))).toFunctor.map δ ≫
          (η.naturality W.unop.hom.op.toLoc).hom.toNatTrans.app y := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The identity strong transformation induces the identity map of every Hom-presheaf. -/
@[simp]
theorem presheafHomMap_id
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} (x y : P.obj (LocallyDiscrete.mk (op U))) :
    presheafHomMap (𝟙 P) x y = 𝟙 (P.presheafHom x y) := by
  ext W δ
  change presheafHomMapApp (𝟙 P) x y W δ = δ
  simp [presheafHomMapApp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom-presheaf map induced by a composite strong transformation is the composite of the
two induced Hom-presheaf maps. -/
theorem presheafHomMap_comp
    (η : P ⟶ Q) (θ : Q ⟶ R) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) :
    presheafHomMap (η ≫ θ) x y =
      presheafHomMap η x y ≫
        presheafHomMap θ
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj x)
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj y) := by
  ext W δ
  change presheafHomMapApp (η ≫ θ) x y W δ =
    presheafHomMapApp θ
      ((η.app (.mk (op U))).toFunctor.obj x)
      ((η.app (.mk (op U))).toFunctor.obj y) W (presheafHomMapApp η x y W δ)
  simp [presheafHomMapApp, Functor.map_comp, Category.assoc]

/-- Pointwise computation of the Hom-presheaf map induced by a composite strong
transformation. -/
theorem presheafHomMap_comp_app_apply
    (η : P ⟶ Q) (θ : Q ⟶ R) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U)))
    (W : (Over U)ᵒᵖ) (δ : (P.presheafHom x y).obj W) :
    (presheafHomMap (η ≫ θ) x y).app W δ =
      (presheafHomMap θ
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj x)
        ((η.app (LocallyDiscrete.mk (op U))).toFunctor.obj y)).app W
          ((presheafHomMap η x y).app W δ) := by
  rw [presheafHomMap_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- `presheafHomMapApp` is natural in isomorphisms of both endpoint objects. -/
theorem presheafHomMapApp_natural_of_iso
    (η : P ⟶ Q) {U : C} {x₁ x₂ y₁ y₂ : P.obj (LocallyDiscrete.mk (op U))}
    (ex : x₁ ≅ x₂) (ey : y₁ ≅ y₂) (W : (Over U)ᵒᵖ)
    (δ : (P.presheafHom x₁ y₁).obj W) :
    presheafHomMapApp η x₂ y₂ W
        (Iso.homCongr
          ((P.map W.unop.hom.op.toLoc).toFunctor.mapIso ex)
          ((P.map W.unop.hom.op.toLoc).toFunctor.mapIso ey) δ) =
      Iso.homCongr
          ((Q.map W.unop.hom.op.toLoc).toFunctor.mapIso
            ((η.app (LocallyDiscrete.mk (op U))).toFunctor.mapIso ex))
          ((Q.map W.unop.hom.op.toLoc).toFunctor.mapIso
            ((η.app (LocallyDiscrete.mk (op U))).toFunctor.mapIso ey))
        (presheafHomMapApp η x₁ y₁ W δ) := by
  let e := Cat.Hom.toNatIso (η.naturality W.unop.hom.op.toLoc)
  change e.inv.app x₂ ≫
      (η.app (.mk (op W.unop.left))).toFunctor.map
        ((P.map W.unop.hom.op.toLoc).toFunctor.map ex.inv ≫ δ ≫
          (P.map W.unop.hom.op.toLoc).toFunctor.map ey.hom) ≫ e.hom.app y₂ =
    (Q.map W.unop.hom.op.toLoc).toFunctor.map
        ((η.app (.mk (op U))).toFunctor.map ex.inv) ≫
      (e.inv.app x₁ ≫ (η.app (.mk (op W.unop.left))).toFunctor.map δ ≫ e.hom.app y₁) ≫
        (Q.map W.unop.hom.op.toLoc).toFunctor.map
          ((η.app (.mk (op U))).toFunctor.map ey.hom)
  have hx := e.inv.naturality ex.inv
  have hy := e.hom.naturality ey.hom
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hx hy
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hx, ← hy]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom-presheaf component of a strong transformation commutes with postcomposition. -/
theorem presheafHomMapApp_postcomp
    (η : P ⟶ Q) {U : C}
    {x y z : P.obj (LocallyDiscrete.mk (op U))} (ψ : y ⟶ z)
    (W : (Over U)ᵒᵖ) (δ : (P.presheafHom x y).obj W) :
    presheafHomMapApp η x y W δ ≫
        (Q.map W.unop.hom.op.toLoc).toFunctor.map
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.map ψ) =
      presheafHomMapApp η x z W
        (δ ≫ (P.map W.unop.hom.op.toLoc).toFunctor.map ψ) := by
  let e := Cat.Hom.toNatIso (η.naturality W.unop.hom.op.toLoc)
  change (e.inv.app x ≫ (η.app (.mk (op W.unop.left))).toFunctor.map δ ≫ e.hom.app y) ≫
      (Q.map W.unop.hom.op.toLoc).toFunctor.map
        ((η.app (.mk (op U))).toFunctor.map ψ) =
    e.inv.app x ≫ (η.app (.mk (op W.unop.left))).toFunctor.map
      (δ ≫ (P.map W.unop.hom.op.toLoc).toFunctor.map ψ) ≫ e.hom.app z
  have h := e.hom.naturality ψ
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc]
  rw [← h]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom-presheaf component of a strong transformation commutes with precomposition. -/
theorem presheafHomMapApp_precomp
    (η : P ⟶ Q) {U : C}
    {x y z : P.obj (LocallyDiscrete.mk (op U))} (φ : x ⟶ y)
    (W : (Over U)ᵒᵖ) (δ : (P.presheafHom y z).obj W) :
    (Q.map W.unop.hom.op.toLoc).toFunctor.map
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.map φ) ≫
        presheafHomMapApp η y z W δ =
      presheafHomMapApp η x z W
        ((P.map W.unop.hom.op.toLoc).toFunctor.map φ ≫ δ) := by
  let e := Cat.Hom.toNatIso (η.naturality W.unop.hom.op.toLoc)
  change (Q.map W.unop.hom.op.toLoc).toFunctor.map
      ((η.app (.mk (op U))).toFunctor.map φ) ≫
      (e.inv.app y ≫ (η.app (.mk (op W.unop.left))).toFunctor.map δ ≫ e.hom.app z) =
    e.inv.app x ≫ (η.app (.mk (op W.unop.left))).toFunctor.map
      ((P.map W.unop.hom.op.toLoc).toFunctor.map φ ≫ δ) ≫ e.hom.app z
  have h := e.inv.naturality φ
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Hom-presheaf maps induced by strong transformations are compatible with a modification.
Pointwise, the modification acts at both endpoint objects. -/
theorem presheafHomMapApp_natural_of_modification
    {η θ : P ⟶ Q} (Γ : Modification η θ) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) (W : (Over U)ᵒᵖ)
    (δ : (P.presheafHom x y).obj W) :
    presheafHomMapApp η x y W δ ≫
        (Q.map W.unop.hom.op.toLoc).toFunctor.map
          ((Γ.app (LocallyDiscrete.mk (op U))).toNatTrans.app y) =
      (Q.map W.unop.hom.op.toLoc).toFunctor.map
          ((Γ.app (LocallyDiscrete.mk (op U))).toNatTrans.app x) ≫
        presheafHomMapApp θ x y W δ := by
  let f := W.unop.hom.op.toLoc
  let eη := Cat.Hom.toNatIso (η.naturality f)
  let eθ := Cat.Hom.toNatIso (θ.naturality f)
  have h (a : P.obj (.mk (op U))) :
      (Γ.app (.mk (op W.unop.left))).toNatTrans.app ((P.map f).toFunctor.obj a) ≫
          eθ.hom.app a =
        eη.hom.app a ≫
          (Q.map f).toFunctor.map ((Γ.app (.mk (op U))).toNatTrans.app a) :=
    congrArg (fun t ↦ t.toNatTrans.app a) (Γ.naturality f)
  have h' (a : P.obj (.mk (op U))) :
      eη.inv.app a ≫ (Γ.app (.mk (op W.unop.left))).toNatTrans.app
          ((P.map f).toFunctor.obj a) =
        (Q.map f).toFunctor.map ((Γ.app (.mk (op U))).toNatTrans.app a) ≫
          eθ.inv.app a := by
    have ha := congrArg (fun t ↦ eη.inv.app a ≫ t ≫ eθ.inv.app a) (h a)
    simpa only [Category.assoc, Iso.hom_inv_id_app, Iso.inv_hom_id_app_assoc,
      Cat.Hom.comp_toFunctor, Functor.comp_obj, Category.comp_id] using ha
  change (eη.inv.app x ≫ (η.app (.mk (op W.unop.left))).toFunctor.map δ ≫ eη.hom.app y) ≫
      (Q.map f).toFunctor.map ((Γ.app (.mk (op U))).toNatTrans.app y) =
    (Q.map f).toFunctor.map ((Γ.app (.mk (op U))).toNatTrans.app x) ≫
      (eθ.inv.app x ≫ (θ.app (.mk (op W.unop.left))).toFunctor.map δ ≫ eθ.hom.app y)
  have hy : eη.hom.app y ≫
      (Q.map f).toFunctor.map ((Γ.app (.mk (op U))).toNatTrans.app y) =
    (Γ.app (.mk (op W.unop.left))).toNatTrans.app ((P.map f).toFunctor.obj y) ≫
      eθ.hom.app y := (h y).symm
  simp only [Category.assoc]
  rw [hy, (Γ.app (.mk (op W.unop.left))).toNatTrans.naturality_assoc δ]
  rw [← Category.assoc, h' x]
  simp [Category.assoc]

/-- A strong transformation commutes with endpoint conjugation, as an equality of natural
transformations of Hom-presheaves. -/
theorem presheafHomMap_natural_of_iso
    (η : P ⟶ Q) {U : C} {x₁ x₂ y₁ y₂ : P.obj (LocallyDiscrete.mk (op U))}
    (ex : x₁ ≅ x₂) (ey : y₁ ≅ y₂) :
    (Pseudofunctor.PresheafHom.Congr.iso P ex ey).hom ≫
        presheafHomMap η x₂ y₂ =
      presheafHomMap η x₁ y₁ ≫
        (Pseudofunctor.PresheafHom.Congr.iso Q
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.mapIso ex)
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.mapIso ey)).hom := by
  ext W δ
  exact presheafHomMapApp_natural_of_iso η ex ey W δ

/-- The Hom-presheaf map of a strong transformation commutes with postcomposition. -/
theorem presheafHomMap_postcomp
    (η : P ⟶ Q) {U : C}
    {x y z : P.obj (LocallyDiscrete.mk (op U))} (ψ : y ⟶ z) :
    presheafHomMap η x y ≫
        Pseudofunctor.PresheafHom.Postcomp.map Q
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.map ψ) =
      Pseudofunctor.PresheafHom.Postcomp.map P ψ ≫
        presheafHomMap η x z := by
  ext W δ
  exact presheafHomMapApp_postcomp η ψ W δ

/-- The Hom-presheaf map of a strong transformation commutes with precomposition. -/
theorem presheafHomMap_precomp
    (η : P ⟶ Q) {U : C}
    {x y z : P.obj (LocallyDiscrete.mk (op U))} (φ : x ⟶ y) :
    presheafHomMap η y z ≫
        Pseudofunctor.PresheafHom.Precomp.map Q
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.map φ) =
      Pseudofunctor.PresheafHom.Precomp.map P φ ≫
        presheafHomMap η x z := by
  ext W δ
  exact presheafHomMapApp_precomp η φ W δ

/-- The Hom-presheaf map of a strong transformation is natural in arbitrary morphisms of both
endpoint objects. -/
theorem presheafHomMap_mapEndpoints
    (η : P ⟶ Q) {U : C}
    {x₁ x₂ y₁ y₂ : P.obj (LocallyDiscrete.mk (op U))}
    (φ : x₂ ⟶ x₁) (ψ : y₁ ⟶ y₂) :
    Pseudofunctor.PresheafHom.Endpoints.map P φ ψ ≫
        presheafHomMap η x₂ y₂ =
      presheafHomMap η x₁ y₁ ≫
        Pseudofunctor.PresheafHom.Endpoints.map Q
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.map φ)
          ((η.app (LocallyDiscrete.mk (op U))).toFunctor.map ψ) := by
  simp only [PresheafHom.Endpoints.map, Category.assoc]
  rw [← presheafHomMap_postcomp η ψ, ← Category.assoc,
    ← presheafHomMap_precomp η φ, Category.assoc]

/-- A strong transformation induces a natural transformation between the endpoint
Hom-presheaf functors. -/
def presheafHomNatTrans
    (η : P ⟶ Q) (U : C) :
    Pseudofunctor.PresheafHom.Endpoints.functor P U ⟶
      ((η.app (LocallyDiscrete.mk (op U))).toFunctor.op.prod
          (η.app (LocallyDiscrete.mk (op U))).toFunctor) ⋙
        Pseudofunctor.PresheafHom.Endpoints.functor Q U where
  app p := presheafHomMap η p.1.unop p.2
  naturality := fun {_ _} f ↦
    presheafHomMap_mapEndpoints η f.1.unop f.2

/-- A component of the endpoint-natural Hom-presheaf transformation is the canonical map on
the corresponding Hom-presheaf. -/
@[simp]
theorem presheafHomNatTrans_app
    (η : P ⟶ Q) (U : C)
    (p : (P.obj (LocallyDiscrete.mk (op U)))ᵒᵖ ×
      P.obj (LocallyDiscrete.mk (op U))) :
    (presheafHomNatTrans η U).app p =
      presheafHomMap η p.1.unop p.2 := rfl

/-- Hom-presheaf maps induced by two strong transformations are compatible with a modification,
as an equality of natural transformations. -/
theorem presheafHomMap_natural_of_modification
    {η θ : P ⟶ Q} (Γ : Modification η θ) {U : C}
    (x y : P.obj (LocallyDiscrete.mk (op U))) :
    presheafHomMap η x y ≫
        Pseudofunctor.PresheafHom.Postcomp.map Q
          ((Γ.app (LocallyDiscrete.mk (op U))).toNatTrans.app y) =
      presheafHomMap θ x y ≫
        Pseudofunctor.PresheafHom.Precomp.map Q
          ((Γ.app (LocallyDiscrete.mk (op U))).toNatTrans.app x) := by
  ext W δ
  exact presheafHomMapApp_natural_of_modification Γ x y W δ

end StrongTrans

end Pseudofunctor

end CategoryTheory
