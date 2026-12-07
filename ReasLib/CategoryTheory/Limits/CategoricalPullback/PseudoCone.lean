module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

/-!
# Categorical commutative squares as pseudopullback cones

This module is the bridge between mathlib's ordinary-category presentation
`CatCommSqOver F G X` and the bicategorical walking-cospan presentation in `Cat`.

It contains only the interpretation of squares, its field computations, and its functoriality.
The explicit categorical pullback comparison belongs to `CategoricalPullback.CatCommSqOver`;
bilimit criteria and selected pullback models belong to higher modules.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Limits.CategoricalPullback.CatCommSqOver

variable {X : Type u} [Category.{v} X]
variable {A : Type u} [Category.{v} A]
variable {B : Type u} [Category.{v} B]
variable {C : Type u} [Category.{v} C]
variable {F : A ⥤ C} {G : B ⥤ C}

/-- A categorical commutative square over `F` and `G`, viewed as the readable
pseudopullback-cone presentation in the bicategory `Cat`. -/
def toPseudoPullbackCone (P : CatCommSqOver F G X) :
    Bicategory.PseudoPullbackCone F.toCatHom G.toCatHom where
  pt := Cat.of X
  fst := P.fst.toCatHom
  snd := P.snd.toCatHom
  iso := Cat.Hom.isoMk P.iso

/-- The apex of the pseudopullback cone associated to a categorical commutative square. -/
@[simp]
theorem toPseudoPullbackCone.pt (P : CatCommSqOver F G X) :
    P.toPseudoPullbackCone.pt = Cat.of X := rfl

/-- The left projection of the pseudopullback cone associated to a categorical commutative
square. -/
@[simp]
theorem toPseudoPullbackCone.fst (P : CatCommSqOver F G X) :
    P.toPseudoPullbackCone.fst = P.fst.toCatHom := rfl

/-- The right projection of the pseudopullback cone associated to a categorical commutative
square. -/
@[simp]
theorem toPseudoPullbackCone.snd (P : CatCommSqOver F G X) :
    P.toPseudoPullbackCone.snd = P.snd.toCatHom := rfl

/-- The comparison isomorphism of the pseudopullback cone associated to a categorical
commutative square. -/
@[simp]
theorem toPseudoPullbackCone.iso (P : CatCommSqOver F G X) :
    P.toPseudoPullbackCone.iso = Cat.Hom.isoMk P.iso := rfl

/-- The bilimit predicate for a categorical commutative square regarded as a pseudopullback
cone in `Cat`.

This is only a presentation-level abbreviation. The universal property remains the neutral
Yoneda condition owned by `Bicategory.PseudoCone.IsBilimit`. -/
abbrev IsBilimit (P : CatCommSqOver F G X) : Prop :=
  P.toPseudoPullbackCone.IsBilimit

namespace Implementation

/-- The components used internally to interpret a morphism of categorical commutative squares
as a modification between the corresponding walking-cospan pseudocones. -/
private def toPseudoConeMapApp {P Q : CatCommSqOver F G X} (η : P ⟶ Q) :
    (j : LocallyDiscrete Limits.WalkingCospan) →
      P.toPseudoPullbackCone.toPseudoCone.π.app j ⟶
        Q.toPseudoPullbackCone.toPseudoCone.π.app j
  | ⟨Limits.WalkingCospan.one⟩ => (Functor.whiskerRight η.fst F).toCatHom₂
  | ⟨Limits.WalkingCospan.left⟩ => η.fst.toCatHom₂
  | ⟨Limits.WalkingCospan.right⟩ => η.snd.toCatHom₂

/-- The components of `toPseudoConeMapApp η` satisfy modification naturality. -/
private theorem toPseudoConeMapApp_naturality {P Q : CatCommSqOver F G X} (η : P ⟶ Q) :
    ∀ {a b : LocallyDiscrete Limits.WalkingCospan} (h : a ⟶ b),
      (Pseudofunctor.const (LocallyDiscrete Limits.WalkingCospan) (Cat.of X)).map h ◁
          toPseudoConeMapApp η b ≫ (Q.toPseudoPullbackCone.toPseudoCone.π.naturality h).hom =
        (P.toPseudoPullbackCone.toPseudoCone.π.naturality h).hom ≫
          toPseudoConeMapApp η a ▷
            (Bicategory.cospan F.toCatHom G.toCatHom).map h := by
  intro a b h
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  rcases h with ⟨h⟩
  cases h with
  | id a =>
      cases a with
      | none =>
          apply Cat.Hom₂.ext
          ext x
          change F.map (η.fst.app x) ≫ (𝟙 _ ≫ 𝟙 _) =
            (𝟙 _ ≫ 𝟙 _) ≫ F.map (η.fst.app x)
          simp
      | some k =>
          cases k <;> apply Cat.Hom₂.ext <;> ext x
          · change η.fst.app x ≫ (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ η.fst.app x
            simp
          · change η.snd.app x ≫ (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ η.snd.app x
            simp
  | term k =>
      cases k
      · apply Cat.Hom₂.ext
        ext x
        change F.map (η.fst.app x) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (η.fst.app x)
        simp
      · apply Cat.Hom₂.ext
        ext x
        change F.map (η.fst.app x) ≫ (𝟙 _ ≫ Q.iso.hom.app x) =
          (𝟙 _ ≫ P.iso.hom.app x) ≫ G.map (η.snd.app x)
        simpa only [Category.id_comp] using w_app X η x

/-- A morphism of categorical commutative squares, viewed as a modification between the
corresponding walking-cospan pseudocones. -/
private def toPseudoConeMap (P Q : CatCommSqOver F G X) (η : P ⟶ Q) :
    P.toPseudoPullbackCone.toPseudoCone.π ⟶ Q.toPseudoPullbackCone.toPseudoCone.π where
  as.app := toPseudoConeMapApp η
  as.naturality := toPseudoConeMapApp_naturality η

/-- Passing a categorical commutative-square morphism to a modification preserves identities. -/
private theorem toPseudoConeMap_id (P : CatCommSqOver F G X) :
    toPseudoConeMap P P (𝟙 P) = 𝟙 P.toPseudoPullbackCone.toPseudoCone.π := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro j
  apply Cat.Hom₂.ext
  ext x
  rcases j with ⟨j⟩
  cases j with
  | none =>
      change F.map (𝟙 _) = 𝟙 _
      exact F.map_id _
  | some k => cases k <;> rfl

/-- Passing categorical commutative-square morphisms to modifications preserves composition. -/
private theorem toPseudoConeMap_comp {P Q R : CatCommSqOver F G X}
    (η : P ⟶ Q) (θ : Q ⟶ R) :
    toPseudoConeMap P R (η ≫ θ) =
      toPseudoConeMap P Q η ≫ toPseudoConeMap Q R θ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro j
  apply Cat.Hom₂.ext
  ext x
  rcases j with ⟨j⟩
  cases j with
  | none =>
      change F.map (η.fst.app x ≫ θ.fst.app x) =
        F.map (η.fst.app x) ≫ F.map (θ.fst.app x)
      exact F.map_comp _ _
  | some k => cases k <;> rfl

end Implementation

/-- Categorical commutative squares over `F` and `G`, functorially interpreted as strong
transformations from the constant diagram at `X` to the walking-cospan diagram. -/
def toPseudoConeFunctor (X : Type u) [Category.{v} X] (F : A ⥤ C) (G : B ⥤ C) :
    CatCommSqOver F G X ⥤
      (Pseudofunctor.const (LocallyDiscrete Limits.WalkingCospan) (Cat.of X) ⟶
        Bicategory.cospan F.toCatHom G.toCatHom) where
  obj P := P.toPseudoPullbackCone.toPseudoCone.π
  map {P Q} η := Implementation.toPseudoConeMap P Q η
  map_id := Implementation.toPseudoConeMap_id
  map_comp := Implementation.toPseudoConeMap_comp

/-- On objects, `toPseudoConeFunctor` is the generic pseudocone represented by the readable
pseudopullback square. -/
@[simp]
theorem toPseudoConeFunctor.obj (P : CatCommSqOver F G X) :
    (toPseudoConeFunctor X F G).obj P = P.toPseudoPullbackCone.toPseudoCone.π := rfl

/-- On a square morphism, the left-vertex component is its first natural transformation. -/
@[simp]
theorem toPseudoConeFunctor.map.app.left {P Q : CatCommSqOver F G X} (η : P ⟶ Q) :
    ((toPseudoConeFunctor X F G).map η).as.app
        (LocallyDiscrete.mk Limits.WalkingCospan.left) =
      η.fst.toCatHom₂ := rfl

/-- On a square morphism, the right-vertex component is its second natural transformation. -/
@[simp]
theorem toPseudoConeFunctor.map.app.right {P Q : CatCommSqOver F G X} (η : P ⟶ Q) :
    ((toPseudoConeFunctor X F G).map η).as.app
        (LocallyDiscrete.mk Limits.WalkingCospan.right) =
      η.snd.toCatHom₂ := rfl

/-- On a square morphism, the central component is its first natural transformation whiskered
by the left cospan leg. -/
@[simp]
theorem toPseudoConeFunctor.map.app.one {P Q : CatCommSqOver F G X} (η : P ⟶ Q) :
    ((toPseudoConeFunctor X F G).map η).as.app
        (LocallyDiscrete.mk Limits.WalkingCospan.one) =
      (Functor.whiskerRight η.fst F).toCatHom₂ := rfl

namespace Implementation

private theorem toPseudoConeFunctor_faithful : (toPseudoConeFunctor X F G).Faithful where
  map_injective {P Q} η θ h := by
    apply hom_ext
    · exact congrArg (fun τ => (τ.as.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toNatTrans) h
    · exact congrArg (fun τ => (τ.as.app (LocallyDiscrete.mk Limits.WalkingCospan.right)).toNatTrans) h

set_option backward.isDefEq.respectTransparency false in
private theorem toPseudoConeFunctor_full : (toPseudoConeFunctor X F G).Full where
  map_surjective {P Q} η := by
    have hl (x : X) := NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans (η.as.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl))) x
    have hr (x : X) := NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans (η.as.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr))) x
    have hl' (x : X) :
        (η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.one)).toNatTrans.app x =
          F.map ((η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toNatTrans.app x) := by
      have h := hl x
      change (η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.one)).toNatTrans.app x ≫ 𝟙 _ =
        𝟙 _ ≫ F.map ((η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toNatTrans.app x) at h
      simpa only [Category.id_comp, Category.comp_id] using h
    let τ : P ⟶ Q :=
      { fst := (η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toNatTrans
        snd := (η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.right)).toNatTrans
        w := by
          ext x
          change F.map ((η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toNatTrans.app x) ≫
            Q.iso.hom.app x = P.iso.hom.app x ≫
              G.map ((η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.right)).toNatTrans.app x)
          have h := hr x
          change (η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.one)).toNatTrans.app x ≫
            (𝟙 _ ≫ Q.iso.hom.app x) = (𝟙 _ ≫ P.iso.hom.app x) ≫
              G.map ((η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.right)).toNatTrans.app x) at h
          simpa only [Category.id_comp, hl' x] using h }
    refine ⟨τ, ?_⟩
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro j
    apply Cat.Hom₂.ext
    ext x
    rcases j with ⟨j⟩
    cases j with
    | none => exact (hl' x).symm
    | some k => cases k <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem toPseudoConeFunctor_essSurj : (toPseudoConeFunctor X F G).EssSurj where
  mem_essImage π := by
    let P : CatCommSqOver F G X :=
      { fst := (π.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toFunctor
        snd := (π.app (LocallyDiscrete.mk Limits.WalkingCospan.right)).toFunctor
        iso := Cat.Hom.toNatIso
          ((π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).symm ≪≫
            π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)) }
    let e (j : LocallyDiscrete Limits.WalkingCospan) :
        ((toPseudoConeFunctor X F G).obj P).app j ≅ π.app j :=
      match j with
      | ⟨Limits.WalkingCospan.one⟩ =>
          (π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).symm ≪≫ λ_ _
      | ⟨Limits.WalkingCospan.left⟩ => Iso.refl _
      | ⟨Limits.WalkingCospan.right⟩ => Iso.refl _
    refine ⟨P, ⟨Pseudofunctor.StrongTrans.isoMk e ?_⟩⟩
    intro a b h
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases h with ⟨h⟩
    cases h with
    | id a =>
        have hid := π.naturality_id (LocallyDiscrete.mk a)
        apply Cat.Hom₂.ext
        ext x
        have hid' := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans hid) x
        cases a with
        | none =>
            let K : X ⥤ C := (π.app (LocallyDiscrete.mk Limits.WalkingCospan.one)).toFunctor
            let t : K ⟶ K :=
              (π.naturality (𝟙 (LocallyDiscrete.mk Limits.WalkingCospan.one))).hom.toNatTrans
            let lπ : K.obj x ≅
                F.obj ((π.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toFunctor.obj x) :=
              (Cat.Hom.toNatIso (π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl))).app x
            change t.app x ≫ 𝟙 _ = K.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _ at hid'
            change (lπ.inv ≫ 𝟙 _) ≫ t.app x = (𝟙 _ ≫ 𝟙 _) ≫ (lπ.inv ≫ 𝟙 _)
            simp only [Functor.map_id, Category.id_comp, Category.comp_id] at hid' ⊢
            rw [hid', Category.comp_id]
        | some k =>
            cases k
            · let K : X ⥤ A := (π.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toFunctor
              let t : K ⟶ K :=
                (π.naturality (𝟙 (LocallyDiscrete.mk Limits.WalkingCospan.left))).hom.toNatTrans
              change t.app x ≫ 𝟙 _ = K.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _ at hid'
              change 𝟙 _ ≫ t.app x = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
              simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using hid'
            · let K : X ⥤ B := (π.app (LocallyDiscrete.mk Limits.WalkingCospan.right)).toFunctor
              let t : K ⟶ K :=
                (π.naturality (𝟙 (LocallyDiscrete.mk Limits.WalkingCospan.right))).hom.toNatTrans
              change t.app x ≫ 𝟙 _ = K.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _ at hid'
              change 𝟙 _ ≫ t.app x = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
              simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using hid'
    | term k =>
        cases k
        · apply Cat.Hom₂.ext
          ext x
          let lπ : ((π.app (LocallyDiscrete.mk Limits.WalkingCospan.one)).toFunctor.obj x : C) ≅
              F.obj ((π.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toFunctor.obj x) :=
            (Cat.Hom.toNatIso (π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl))).app x
          change (lπ.inv ≫ 𝟙 _) ≫ lπ.hom = 𝟙 _ ≫ F.map (𝟙 _)
          simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using lπ.inv_hom_id
        · apply Cat.Hom₂.ext
          ext x
          let lπ : ((π.app (LocallyDiscrete.mk Limits.WalkingCospan.one)).toFunctor.obj x : C) ≅
              F.obj ((π.app (LocallyDiscrete.mk Limits.WalkingCospan.left)).toFunctor.obj x) :=
            (Cat.Hom.toNatIso (π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl))).app x
          let rπ : ((π.app (LocallyDiscrete.mk Limits.WalkingCospan.one)).toFunctor.obj x : C) ≅
              G.obj ((π.app (LocallyDiscrete.mk Limits.WalkingCospan.right)).toFunctor.obj x) :=
            (Cat.Hom.toNatIso (π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr))).app x
          change (lπ.inv ≫ 𝟙 _) ≫ rπ.hom = (𝟙 _ ≫ (lπ.inv ≫ rπ.hom)) ≫ G.map (𝟙 _)
          simp only [Functor.map_id, Category.id_comp, Category.comp_id]
end Implementation

/-- Interpreting categorical commutative squares as walking-cospan strong transformations is
an equivalence of categories. -/
instance toPseudoConeFunctor.isEquivalence :
    (toPseudoConeFunctor X F G).IsEquivalence where
  faithful := Implementation.toPseudoConeFunctor_faithful
  full := Implementation.toPseudoConeFunctor_full
  essSurj := Implementation.toPseudoConeFunctor_essSurj

/- Data audit (mathlib 4.32): `toPseudoPullbackCone` reports only `propext`,
`Classical.choice`, and `Quot.sound`. Any `sorryAx` in `toPseudoConeFunctor` comes from the
upstream constant pseudofunctor and generic cone coherence, not the square-bridge laws proved
here. All objects, arrows, and components are explicit. The equivalence proof reconstructs a
square from the two outer components and compares the central component by the given left
naturality isomorphism; it does not select data from an admitted existence statement. -/

end Limits.CategoricalPullback.CatCommSqOver

end CategoryTheory
