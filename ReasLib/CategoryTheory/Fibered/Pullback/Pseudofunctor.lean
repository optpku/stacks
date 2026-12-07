module

public import ReasLib.CategoryTheory.Fibered.Pullback.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudofunctoriality of pullback at a fixed base functor

For a fixed `u : C ⥤ D`, categorical pullback acts on fibred categories over `D`, cartesian
functors, and vertical natural transformations. This file packages the computational owners from
`Pullback.Map` as a pseudofunctor and exposes the identity, composition, and whiskering laws used
by downstream bicategorical calculations.
-/

@[expose] public section

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pullback

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (u : C ⥤ D)

private theorem transport_fst {S : Type*} [Category S] {p : S ⥤ D}
    {x y : CategoricalPullback u p} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
  cases h
  rfl
private theorem transport_snd {S : Type*} [Category S] {p : S ⥤ D}
    {x y : CategoricalPullback u p} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) := by
  cases h
  rfl
private theorem square_iso_hom
    {X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D} (F : X ⟶ Y)
    (x : CategoricalPullback u X.p) :
    (square u F).iso.hom.app x = x.iso.hom ≫
      eqToHom ((FiberedCategoryOver.toBasedFunctor F).w_obj x.snd).symm := by
  dsimp only [square, BasedFunctor.projectionIso]
  erw [Iso.trans_hom, NatTrans.comp_app]
  erw [Iso.trans_hom, NatTrans.comp_app]
  erw [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  erw [Iso.symm_hom, eqToIso.inv, eqToHom_app]
  erw [Iso.symm_hom, Functor.associator_inv_app]
  erw [Category.comp_id]
  rfl

private theorem cell_transport
    {B : Type*} [Category B] {X Y : FiberedCategoryOver B}
    {F G : X ⟶ Y} (h : F = G) (x : X.total) :
    (FiberedCategoryOver.toNatTrans (eqToHom h)).app x =
      eqToHom (congrArg (fun K ↦ (FiberedCategoryOver.toFunctor K).obj x) h) := by
  cases h
  rfl

private theorem basedFunctor_ext
    {B : Type*} [Category B] {X Y : BasedCategory B} {F G : X ⥤ᵇ Y}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases G
  cases h
  rfl


/-- Pullback of fibred-category morphisms preserves identity morphisms. -/
@[simp]
theorem mapCanonical.id (X : FiberedCategoryOver.{uD, vD, w₀, w₁} D) :
    mapCanonical u (𝟙 X) = 𝟙 (FiberedCategoryOver.pullback u X) := by
  apply ObjectProperty.FullSubcategory.ext
  apply basedFunctor_ext
  refine Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · cases x with
    | mk a b e =>
      change CategoricalPullback.mk a b _ = CategoricalPullback.mk a b e
      congr 1
      apply Iso.ext
      change (square u (𝟙 X)).iso.hom.app (CategoricalPullback.mk a b e) = e.hom
      erw [square_iso_hom]
      change e.hom ≫ eqToHom (rfl : X.p.obj b = X.p.obj b) = e.hom
      erw [eqToHom_refl, Category.comp_id]
  · apply CategoricalPullback.hom_ext
    · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
        transport_fst, transport_fst]
      change f.fst = 𝟙 _ ≫ f.fst ≫ 𝟙 _
      simp
    · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd,
        transport_snd, transport_snd]
      change f.snd = 𝟙 _ ≫ f.snd ≫ 𝟙 _
      with_unfolding_all simp

/-- Pullback of fibred-category morphisms preserves composition. -/
@[simp]
theorem mapCanonical.comp
    {X Y Z : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    mapCanonical u (F ≫ G) = mapCanonical u F ≫ mapCanonical u G := by
  apply ObjectProperty.FullSubcategory.ext
  apply basedFunctor_ext
  refine Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · change CategoricalPullback.mk x.fst ((FiberedCategoryOver.toFunctor G).obj
        ((FiberedCategoryOver.toFunctor F).obj x.snd)) _ =
      CategoricalPullback.mk x.fst ((FiberedCategoryOver.toFunctor G).obj
        ((FiberedCategoryOver.toFunctor F).obj x.snd)) _
    congr 1
    apply Iso.ext
    change (square u (F ≫ G)).iso.hom.app x =
      (square u G).iso.hom.app ((totalMap u F).obj x)
    erw [square_iso_hom, square_iso_hom]
    change x.iso.hom ≫ eqToHom
        ((FiberedCategoryOver.toBasedFunctor (F ≫ G)).w_obj x.snd).symm =
      (square u F).iso.hom.app x ≫ eqToHom
        ((FiberedCategoryOver.toBasedFunctor G).w_obj
          ((FiberedCategoryOver.toFunctor F).obj x.snd)).symm
    erw [square_iso_hom]
    erw [Category.assoc, eqToHom_trans]
    rfl
  · apply CategoricalPullback.hom_ext
    · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
        transport_fst, transport_fst]
      change f.fst = 𝟙 _ ≫ f.fst ≫ 𝟙 _
      simp
    · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd,
        transport_snd, transport_snd]
      change (FiberedCategoryOver.toFunctor G).map ((FiberedCategoryOver.toFunctor F).map f.snd) =
        𝟙 _ ≫ (FiberedCategoryOver.toFunctor G).map
          ((FiberedCategoryOver.toFunctor F).map f.snd) ≫ 𝟙 _
      with_unfolding_all simp

/-- Pullback preserves left whiskering up to its canonical composition comparisons. -/
theorem map₂.whiskerLeft
    {X Y Z : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    (F : X ⟶ Y) {G H : Y ⟶ Z} (eta : G ⟶ H) :
    map₂ u (F ◁ eta) =
      eqToHom (mapCanonical.comp u F G) ≫
        mapCanonical u F ◁ map₂ u eta ≫
          eqToHom (mapCanonical.comp u F H).symm := by
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  apply CategoricalPullback.hom_ext
  · change 𝟙 x.fst =
      ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u F G))).app x).fst ≫
        𝟙 x.fst ≫
          ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u F H).symm)).app x).fst
    erw [cell_transport, cell_transport, transport_fst, transport_fst]
    change 𝟙 x.fst = 𝟙 x.fst ≫ 𝟙 x.fst ≫ 𝟙 x.fst
    simp
  · change (FiberedCategoryOver.toNatTrans eta).app
        ((FiberedCategoryOver.toFunctor F).obj x.snd) =
      ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u F G))).app x).snd ≫
        (FiberedCategoryOver.toNatTrans eta).app
          ((FiberedCategoryOver.toFunctor F).obj x.snd) ≫
          ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u F H).symm)).app x).snd
    erw [cell_transport, cell_transport, transport_snd, transport_snd]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Pullback preserves right whiskering up to its canonical composition comparisons. -/
theorem map₂.whiskerRight
    {X Y Z : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    {F G : X ⟶ Y} (eta : F ⟶ G) (H : Y ⟶ Z) :
    map₂ u (eta ▷ H) =
      eqToHom (mapCanonical.comp u F H) ≫
        map₂ u eta ▷ mapCanonical u H ≫
          eqToHom (mapCanonical.comp u G H).symm := by
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  apply CategoricalPullback.hom_ext
  · change 𝟙 x.fst =
      ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u F H))).app x).fst ≫
        𝟙 x.fst ≫
          ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u G H).symm)).app x).fst
    erw [cell_transport, cell_transport, transport_fst, transport_fst]
    change 𝟙 x.fst = 𝟙 x.fst ≫ 𝟙 x.fst ≫ 𝟙 x.fst
    simp
  · change (FiberedCategoryOver.toFunctor H).map ((FiberedCategoryOver.toNatTrans eta).app x.snd) =
      ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u F H))).app x).snd ≫
        (FiberedCategoryOver.toFunctor H).map ((FiberedCategoryOver.toNatTrans eta).app x.snd) ≫
          ((FiberedCategoryOver.toNatTrans (eqToHom (mapCanonical.comp u G H).symm)).app x).snd
    erw [cell_transport, cell_transport, transport_snd, transport_snd]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

namespace pseudofunctorConstruction

/-- The prelax core of fixed-base pullback, assembled from its object action and hom functors. -/
private noncomputable def prelax :
    PrelaxFunctor
      (FiberedCategoryOver.{uD, vD, w₀, w₁} D)
      (FiberedCategoryOver.{uC, vC,
        max uC (max w₀ vD), max vC w₁} C) :=
  PrelaxFunctor.mkOfHomFunctors
    (fun X ↦ FiberedCategoryOver.pullback u X)
    (mapFunctor u)

/-- The identity comparison of the fixed-base pullback prelax core. -/
private noncomputable def mapIdOwner
    (X : FiberedCategoryOver.{uD, vD, w₀, w₁} D) :
    (prelax u).map (𝟙 X) ≅ 𝟙 ((prelax u).obj X) :=
  eqToIso (mapCanonical.id u X)

/-- The composition comparison of the fixed-base pullback prelax core. -/
private noncomputable def mapCompOwner
    {X Y Z : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    (prelax u).map (F ≫ G) ≅ (prelax u).map F ≫ (prelax u).map G :=
  eqToIso (mapCanonical.comp u F G)

/-- Fixed-base pullback carries associators through its composition comparisons. -/
private theorem map₂_associator
    {W X Y Z : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    (F : W ⟶ X) (G : X ⟶ Y) (H : Y ⟶ Z) :
    (prelax u).map₂ (α_ F G H).hom =
      (mapCompOwner u (F ≫ G) H).hom ≫
        (mapCompOwner u F G).hom ▷ (prelax u).map H ≫
          (α_ ((prelax u).map F) ((prelax u).map G) ((prelax u).map H)).hom ≫
            (prelax u).map F ◁ (mapCompOwner u G H).inv ≫
              (mapCompOwner u F (G ≫ H)).inv := by
  change map₂ u (𝟙 ((F ≫ G) ≫ H)) =
    eqToHom (mapCanonical.comp u (F ≫ G) H) ≫
      eqToHom (mapCanonical.comp u F G) ▷ mapCanonical u H ≫
        𝟙 _ ≫ mapCanonical u F ◁ eqToHom (mapCanonical.comp u G H).symm ≫
          eqToHom (mapCanonical.comp u F (G ≫ H)).symm
  simp only [map₂.id, Category.id_comp,
    eqToHom_whiskerRight, whiskerLeft_eqToHom]
  erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rfl

/-- Fixed-base pullback carries left unitors through its identity and composition comparisons. -/
private theorem map₂_left_unitor
    {X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D} (F : X ⟶ Y) :
    (prelax u).map₂ (λ_ F).hom =
      (mapCompOwner u (𝟙 X) F).hom ≫
        (mapIdOwner u X).hom ▷ (prelax u).map F ≫
          (λ_ ((prelax u).map F)).hom := by
  change map₂ u (𝟙 F) = eqToHom (mapCanonical.comp u (𝟙 X) F) ≫
    eqToHom (mapCanonical.id u X) ▷ mapCanonical u F ≫ 𝟙 _
  simp only [map₂.id, Category.comp_id, eqToHom_whiskerRight,
    eqToHom_trans]
  rfl

/-- Fixed-base pullback carries right unitors through its identity and composition comparisons. -/
private theorem map₂_right_unitor
    {X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D} (F : X ⟶ Y) :
    (prelax u).map₂ (ρ_ F).hom =
      (mapCompOwner u F (𝟙 Y)).hom ≫
        (prelax u).map F ◁ (mapIdOwner u Y).hom ≫
          (ρ_ ((prelax u).map F)).hom := by
  change map₂ u (𝟙 F) = eqToHom (mapCanonical.comp u F (𝟙 Y)) ≫
    mapCanonical u F ◁ eqToHom (mapCanonical.id u Y) ≫ 𝟙 _
  simp only [map₂.id, Category.comp_id, whiskerLeft_eqToHom,
    eqToHom_trans]
  rfl

end pseudofunctorConstruction

/-- Pullback along the fixed base functor `u` as a pseudofunctor on fibred categories. Its
object, `1`-cell, and `2`-cell actions are `pullback u`, `mapCanonical u`, and `map₂ u`. -/
noncomputable def pseudofunctor (u : C ⥤ D) :
    Pseudofunctor
      (FiberedCategoryOver.{uD, vD, w₀, w₁} D)
      (FiberedCategoryOver.{uC, vC,
        max uC (max w₀ vD), max vC w₁} C) where
  toPrelaxFunctor := pseudofunctorConstruction.prelax u
  mapId := pseudofunctorConstruction.mapIdOwner u
  mapComp := pseudofunctorConstruction.mapCompOwner u
  map₂_whisker_left := map₂.whiskerLeft u
  map₂_whisker_right := map₂.whiskerRight u
  map₂_associator := pseudofunctorConstruction.map₂_associator u
  map₂_left_unitor := pseudofunctorConstruction.map₂_left_unitor u
  map₂_right_unitor := pseudofunctorConstruction.map₂_right_unitor u

/-- The object action of the fixed-base pullback pseudofunctor is categorical pullback. -/
@[simp]
theorem pseudofunctor.obj (X : FiberedCategoryOver.{uD, vD, w₀, w₁} D) :
    (pseudofunctor u).obj X = FiberedCategoryOver.pullback u X := by
  rfl

/-- The `1`-cell action of the fixed-base pullback pseudofunctor is `mapCanonical`. -/
@[simp]
theorem pseudofunctor.map
    {X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D} (F : X ⟶ Y) :
    (pseudofunctor u).map F = mapCanonical u F := by
  rfl

/-- The `2`-cell action of the fixed-base pullback pseudofunctor is `map₂`. -/
@[simp]
theorem pseudofunctor.map₂
    {X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    {F G : X ⟶ Y} (eta : F ⟶ G) :
    (pseudofunctor u).map₂ eta = map₂ u eta := by
  rfl

/-- The identity comparison of the fixed-base pullback pseudofunctor comes from
`mapCanonical.id`. -/
@[simp]
theorem pseudofunctor.mapId (X : FiberedCategoryOver.{uD, vD, w₀, w₁} D) :
    (pseudofunctor u).mapId X = eqToIso (mapCanonical.id u X) := by
  rfl

/-- The composition comparison of the fixed-base pullback pseudofunctor comes from
`mapCanonical.comp`. -/
@[simp]
theorem pseudofunctor.mapComp
    {X Y Z : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    (pseudofunctor u).mapComp F G = eqToIso (mapCanonical.comp u F G) := by
  rfl

/-- On each hom category, the fixed-base pullback pseudofunctor uses `mapFunctor`. -/
@[simp]
theorem pseudofunctor.mapFunctor
    (X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D) :
    (pseudofunctor u).mapFunctor X Y = mapFunctor u X Y := by
  rfl

/-- The object action of the fixed-base pullback pseudofunctor's hom functor is
`mapCanonical`. -/
@[simp]
theorem pseudofunctor.mapFunctor.obj
    {X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D} (F : X ⟶ Y) :
    ((pseudofunctor u).mapFunctor X Y).obj F = mapCanonical u F := by
  rfl

/-- The morphism action of the fixed-base pullback pseudofunctor's hom functor is pullback on
`2`-cells. -/
@[simp]
theorem pseudofunctor.mapFunctor.map
    {X Y : FiberedCategoryOver.{uD, vD, w₀, w₁} D}
    {F G : X ⟶ Y} (eta : F ⟶ G) :
    ((pseudofunctor u).mapFunctor X Y).map eta =
      _root_.CategoryTheory.FiberedCategoryOver.Pullback.map₂ u eta := by
  rfl

end FiberedCategoryOver.Pullback

end CategoryTheory
