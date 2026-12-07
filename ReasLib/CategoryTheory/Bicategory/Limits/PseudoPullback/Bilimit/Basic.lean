module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic bilimit API for pseudopullback squares

This file specializes the neutral conical-bilimit existence and bundle API to readable
pseudopullback squares. Universal lifts, their functoriality, and equivalences between chosen
apices live in downstream leaves.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B}

/-- Two `1`-morphisms with a common target admit a pseudopullback when their canonical
walking-cospan pseudodiagram admits a bilimit.

This is the bicategorical analogue of mathlib's `Limits.HasPullback f g`; it specializes the
neutral `HasBilimit` owner instead of introducing another universal-property class. -/
abbrev HasPseudoPullback (f : x ⟶ z) (g : y ⟶ z) : Prop :=
  HasBilimit (cospan f g)

/-- A bicategory has pseudopullbacks when it has all bilimits of walking-cospan shape.

As with mathlib's `Limits.HasPullbacks`, this is a shape specialization of the general
existence API. -/
abbrev HasPseudoPullbacks (B : Type u) [Bicategory.{w, v} B] : Prop :=
  HasBilimitsOfShape (LocallyDiscrete Limits.WalkingCospan) B

/-- An explicitly supplied readable bilimit square proves existence of a pseudopullback. -/
theorem HasPseudoPullback.mk {f : x ⟶ z} {g : y ⟶ z}
    (S : PseudoPullbackCone f g) [S.IsBilimit] :
    HasPseudoPullback f g :=
  ⟨⟨⟨S.toPseudoCone, inferInstance⟩⟩⟩
/- Proof strategy: bundle `S.toPseudoCone` with `BilimitCone.ofIsBilimit`, then apply
`HasBilimit.mk`. -/

/-- Pointwise existence of readable pseudopullbacks supplies all bilimits of walking-cospan
shape. This is the bicategorical counterpart of constructing `HasPullbacks` from pullbacks of
all pairs of arrows. -/
theorem HasPseudoPullbacks.mk
    (h : ∀ {x y z : B} (f : x ⟶ z) (g : y ⟶ z), HasPseudoPullback f g) :
    HasPseudoPullbacks B := sorry
/- Proof strategy: normalize an arbitrary locally discrete walking-cospan pseudofunctor to the
canonical cospan on its two generating maps, use `h`, and transport the bilimit across the
resulting diagram equivalence. -/

namespace PseudoPullbackCone

variable {f : x ⟶ z} {g : y ⟶ z}

/-- Bundle a readable pseudopullback cone using an explicitly supplied bilimit proof. -/
def toBilimitConeOfIsBilimit (S : PseudoPullbackCone f g) (hS : S.IsBilimit) :
    BilimitCone (cospan f g) where
  cone := S.toPseudoCone
  isBilimit := hS

/- Proof strategy: use the supplied proof as the `BilimitCone` field without selecting any
additional cone data. -/

/-- Bundle a readable bilimit pseudopullback cone as the neutral `BilimitCone` on its
walking-cospan diagram. -/
def toBilimitCone (S : PseudoPullbackCone f g) [S.IsBilimit] :
    BilimitCone (cospan f g) :=
  toBilimitConeOfIsBilimit S inferInstance

/-- The pseudocone underlying the bundled bilimit cone is the canonical normalization of the
readable square. -/
@[simp]
theorem toBilimitCone.cone (S : PseudoPullbackCone f g) [S.IsBilimit] :
    S.toBilimitCone.cone = S.toPseudoCone := rfl
/- Proof strategy: unfold `toBilimitCone` and apply `BilimitCone.ofIsBilimit_cone`. -/

end PseudoPullbackCone

namespace BilimitCone

variable {f : x ⟶ z} {g : y ⟶ z}

/-- The readable pseudopullback-cone presentation of a bilimit cone on a walking cospan.

Only the presentation changes: the underlying readable square is obtained by the canonical
`PseudoPullbackCone.ofPseudoCone` normalization. -/
def toPseudoPullbackCone (L : BilimitCone (cospan f g)) :
    PseudoPullbackCone f g :=
  PseudoPullbackCone.ofPseudoCone L.cone

/-- The readable presentation of a bundled walking-cospan bilimit cone carries the canonical
bilimit instance inherited from the stored generic cone. -/
theorem toPseudoPullbackCone.isBilimit (L : BilimitCone (cospan f g)) :
    L.toPseudoPullbackCone.IsBilimit :=
  (PseudoPullbackCone.ofPseudoCone.isBilimit_iff L.cone).2 L.isBilimit

/-- The readable presentation of a bilimit cone has the same apex as its generic cone. -/
@[simp]
theorem toPseudoPullbackCone.pt (L : BilimitCone (cospan f g)) :
    L.toPseudoPullbackCone.pt = L.cone.pt := rfl
/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.pt`. -/

/-- The first projection of the readable presentation is the left-vertex cone component. -/
@[simp]
theorem toPseudoPullbackCone.fst (L : BilimitCone (cospan f g)) :
    L.toPseudoPullbackCone.fst =
      L.cone.π.app (LocallyDiscrete.mk Limits.WalkingCospan.left) := rfl
/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.fst`. -/

/-- The second projection of the readable presentation is the right-vertex cone component. -/
@[simp]
theorem toPseudoPullbackCone.snd (L : BilimitCone (cospan f g)) :
    L.toPseudoPullbackCone.snd =
      L.cone.π.app (LocallyDiscrete.mk Limits.WalkingCospan.right) := rfl
/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.snd`. -/

/-- The comparison of the readable presentation is assembled from the two generating
naturality isomorphisms of the generic cone. -/
@[simp]
theorem toPseudoPullbackCone.iso (L : BilimitCone (cospan f g)) :
    L.toPseudoPullbackCone.iso =
      (L.cone.π.naturality
          (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).symm ≪≫
        L.cone.π.naturality
          (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr) := rfl
/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.iso`. -/

end BilimitCone

namespace PseudoPullbackCone

variable {f : x ⟶ z} {g : y ⟶ z}

/-- Passing a readable bilimit pseudopullback cone to the generic bundle and back recovers the
original readable cone. -/
@[simp]
theorem toBilimitCone.toPseudoPullbackCone
    (S : PseudoPullbackCone f g) [S.IsBilimit] :
    S.toBilimitCone.toPseudoPullbackCone = S := by
  refine PseudoPullbackCone.ext f g
    (S := S.toBilimitCone.toPseudoPullbackCone) (T := S) rfl rfl rfl ?_
  apply heq_of_eq
  apply Iso.ext
  change (λ_ (S.fst ≫ f)).inv ≫
    ((λ_ (S.fst ≫ f)).hom ≫ S.iso.hom) = S.iso.hom
  simp
/- Proof strategy: unfold both bundle bridges and apply `ofPseudoCone.toPseudoCone`. -/

end PseudoPullbackCone

namespace BilimitCone

variable {f : x ⟶ z} {g : y ⟶ z}

/-- Components of the comparison from the normalized cone to the original cone.

The projections are unchanged. At the centre, the inverse left-generator naturality
isomorphism followed by the left unitor restores the original, independently chosen leg. -/
def toPseudoPullbackCone.toBilimitCone.app (L : BilimitCone (cospan f g)) :
    ∀ a : LocallyDiscrete Limits.WalkingCospan,
      L.toPseudoPullbackCone.toPseudoCone.π.app a ≅ L.cone.π.app a
  | ⟨none⟩ =>
      (L.cone.π.naturality
        (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).symm ≪≫ λ_ _
  | ⟨some Limits.WalkingPair.left⟩ => Iso.refl _
  | ⟨some Limits.WalkingPair.right⟩ => Iso.refl _

/-- The explicit normalization comparison respects all walking-cospan arrows. -/
theorem toPseudoPullbackCone.toBilimitCone.naturality
    (L : BilimitCone (cospan f g))
    {a b : LocallyDiscrete Limits.WalkingCospan} (h : a ⟶ b) :
    (Pseudofunctor.const (LocallyDiscrete Limits.WalkingCospan) L.cone.pt).map h ◁
        (toPseudoPullbackCone.toBilimitCone.app L b).hom ≫
        (L.cone.π.naturality h).hom =
      (L.toPseudoPullbackCone.toPseudoCone.π.naturality h).hom ≫
        (toPseudoPullbackCone.toBilimitCone.app L a).hom ▷ (cospan f g).map h := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨h⟩ := h
  cases h with
  | id a =>
    let p : L.cone.pt ⟶ (cospan f g).obj ⟨a⟩ :=
      L.toPseudoPullbackCone.toPseudoCone.π.app ⟨a⟩
    let q : L.cone.pt ⟶ (cospan f g).obj ⟨a⟩ := L.cone.π.app ⟨a⟩
    let t : p ≅ q := toPseudoPullbackCone.toBilimitCone.app L ⟨a⟩
    have hp := Pseudofunctor.StrongTrans.naturality_id_hom
      L.toPseudoPullbackCone.toPseudoCone.π (LocallyDiscrete.mk a)
    have hq := Pseudofunctor.StrongTrans.naturality_id_hom L.cone.π (LocallyDiscrete.mk a)
    change (L.toPseudoPullbackCone.toPseudoCone.π.naturality (𝟙 _)).hom =
      (𝟙 (𝟙 L.cone.pt)) ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv ≫ p ◁ (𝟙 (𝟙 _)) at hp
    change (L.cone.π.naturality (𝟙 _)).hom =
      (𝟙 (𝟙 L.cone.pt)) ▷ q ≫ (λ_ q).hom ≫ (ρ_ q).inv ≫ q ◁ (𝟙 (𝟙 _)) at hq
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at hp hq
    change (𝟙 L.cone.pt) ◁ t.hom ≫ (L.cone.π.naturality (𝟙 (LocallyDiscrete.mk a))).hom =
      (L.toPseudoPullbackCone.toPseudoCone.π.naturality (𝟙 (LocallyDiscrete.mk a))).hom ≫
        t.hom ▷ (𝟙 ((cospan f g).obj ⟨a⟩))
    rw [hp, hq]
    change (𝟙 L.cone.pt) ◁ t.hom ≫ (λ_ q).hom ≫ (ρ_ q).inv =
      ((λ_ p).hom ≫ (ρ_ p).inv) ≫ t.hom ▷ (𝟙 _)
    simp [id_whiskerLeft, whiskerRight_id, Category.assoc]
  | term j =>
    let p : L.cone.pt ⟶ x := L.cone.π.app ⟨Limits.WalkingCospan.left⟩
    let q : L.cone.pt ⟶ y := L.cone.π.app ⟨Limits.WalkingCospan.right⟩
    let r : L.cone.pt ⟶ z := L.cone.π.app ⟨Limits.WalkingCospan.one⟩
    let n : 𝟙 L.cone.pt ≫ r ≅ p ≫ f :=
      L.cone.π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)
    let m : 𝟙 L.cone.pt ≫ r ≅ q ≫ g :=
      L.cone.π.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)
    cases j with
    | left =>
      change (𝟙 L.cone.pt) ◁ (n.inv ≫ (λ_ r).hom) ≫ n.hom =
        (λ_ (p ≫ f)).hom ≫ (𝟙 p) ▷ f
      simp [Category.assoc]
    | right =>
      change (𝟙 L.cone.pt) ◁ (n.inv ≫ (λ_ r).hom) ≫ m.hom =
        ((λ_ (p ≫ f)).hom ≫ n.inv ≫ m.hom) ≫ (𝟙 q) ▷ g
      simp [Category.assoc]
/- Proof strategy: split the walking-cospan arrow into identities and the two generators.
For identities use strong-transformation identity coherence; for the generators cancel the
left-generator naturality isomorphism and use naturality of the left unitor. -/

/-- Passing a walking-cospan bilimit cone to its readable presentation and back is canonically
isomorphic to the original cone transformation, at the same apex.

This is an invertible modification, not an equality of bundled cones: normalization replaces
an arbitrary central leg by the composite of the left projection with `f`. Compare Stacks 06RL,
where forgetting the independent central object gives an equivalence. -/
def toPseudoPullbackCone.toBilimitCone (L : BilimitCone (cospan f g)) :
    L.toPseudoPullbackCone.toPseudoCone.π ≅ L.cone.π :=
  Pseudofunctor.StrongTrans.isoMk
    (toPseudoPullbackCone.toBilimitCone.app L)
    (toPseudoPullbackCone.toBilimitCone.naturality L)

/-- Forward components of the normalization modification are the explicit component maps. -/
@[simp]
theorem toPseudoPullbackCone.toBilimitCone.hom_app
    (L : BilimitCone (cospan f g)) (a : LocallyDiscrete Limits.WalkingCospan) :
    (toPseudoPullbackCone.toBilimitCone L).hom.as.app a =
      (toPseudoPullbackCone.toBilimitCone.app L a).hom := rfl

/-- Inverse components of the normalization modification are the explicit inverse maps. -/
@[simp]
theorem toPseudoPullbackCone.toBilimitCone.inv_app
    (L : BilimitCone (cospan f g)) (a : LocallyDiscrete Limits.WalkingCospan) :
    (toPseudoPullbackCone.toBilimitCone L).inv.as.app a =
      (toPseudoPullbackCone.toBilimitCone.app L a).inv := rfl

/-- Normalization fixes the left projection, in both directions of the comparison. -/
@[simp]
theorem toPseudoPullbackCone.toBilimitCone.app_left (L : BilimitCone (cospan f g)) :
    toPseudoPullbackCone.toBilimitCone.app L
      (LocallyDiscrete.mk Limits.WalkingCospan.left) = Iso.refl _ := rfl

/-- Normalization fixes the right projection, in both directions of the comparison. -/
@[simp]
theorem toPseudoPullbackCone.toBilimitCone.app_right (L : BilimitCone (cospan f g)) :
    toPseudoPullbackCone.toBilimitCone.app L
      (LocallyDiscrete.mk Limits.WalkingCospan.right) = Iso.refl _ := rfl

/-- At the centre the comparison restores the original leg through the left generator.
Its inverse is the inverse left unitor followed by the original naturality isomorphism. -/
@[simp]
theorem toPseudoPullbackCone.toBilimitCone.app_one (L : BilimitCone (cospan f g)) :
    toPseudoPullbackCone.toBilimitCone.app L
      (LocallyDiscrete.mk Limits.WalkingCospan.one) =
      (L.cone.π.naturality
        (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).symm ≪≫ λ_ _ := rfl

end BilimitCone

/- Data audit (mathlib 4.32): the readable-to-generic bridge retains the apex and projections
and sets the central leg to the left composite. Forgetting it recovers the readable square.
The generic-to-readable-to-generic bridge retains the apex and projections but changes the
central leg; its comparison with the original is the explicit invertible modification above.
Both directions of that modification use the stored naturality isomorphism and unitors;
no existence proof, choice, or `IsIso` instance supplies any comparison data. Deferred proofs
are confined to bilimit evidence and inherited pseudocone coherence; modification naturality
is proved above. -/

end Bicategory

end CategoryTheory
