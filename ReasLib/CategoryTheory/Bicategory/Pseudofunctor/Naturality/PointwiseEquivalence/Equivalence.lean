module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Constructors
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Inverse

/-!
# Assembled equivalences from pointwise equivalence data

This leaf assembles the mate-defined inverse and supplied component units and
counits into a bicategorical equivalence of pseudofunctors, with direct
readout and round-trip APIs.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G : Pseudofunctor B D}

namespace PointwiseEquivalence

variable {η : F ⟶ G}

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pointwise units as a modification from the identity transformation to
the forward transformation followed by its inverse. -/
theorem unitIso.naturality
    (h : PointwiseEquivalence η) {a b : B} (f : a ⟶ b) :
    F.map f ◁ (h.unit b).hom ≫
        ((StrongTrans.vcomp η h.inverse).naturality f).hom =
      ((StrongTrans.id F).naturality f).hom ≫
        (h.unit a).hom ▷ F.map f := by
  have hm := (Bicategory.mateEquiv_eq_iff (h.app a).toAdjunction
    (h.app b).toAdjunction (η.naturality f).hom
    (h.inverse.naturality f).inv).mp rfl
  rw [Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply] at hm
  simp only [Category.assoc] at hm
  change (λ_ (F.map f)).inv ≫ (h.unit a).hom ▷ F.map f ≫
      (α_ _ _ _).hom ≫ η.app a ◁ (h.inverse.naturality f).inv =
    (ρ_ (F.map f)).inv ≫ F.map f ◁ (h.unit b).hom ≫
      (α_ _ _ _).inv ≫ (η.naturality f).hom ▷ h.invApp b ≫
      (α_ _ _ _).hom at hm
  dsimp only [StrongTrans.vcomp, StrongTrans.mkOfOplax,
    Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, StrongTrans.toOplax,
    StrongTrans.id, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
    Bicategory.whiskerRightIso]
  simp only [Category.assoc]
  change F.map f ◁ (h.unit b).hom ≫ (α_ _ _ _).inv ≫
      (η.naturality f).hom ▷ h.invApp b ≫ (α_ _ _ _).hom ≫
      η.app a ◁ (h.inverse.naturality f).hom ≫ (α_ _ _ _).inv =
    (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv ≫
      (h.unit a).hom ▷ F.map f
  rw [← cancel_mono ((α_ (η.app a) (h.invApp a) (F.map f)).hom ≫
    η.app a ◁ (h.inverse.naturality f).inv)]
  dsimp only [inverse] at hm ⊢
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_hom_inv, Category.comp_id] using
      (congrArg (fun z ↦ (ρ_ (F.map f)).hom ≫ z) hm).symm

/-- The pointwise units assemble into the unit isomorphism of strong transformations. -/
@[stacks 0040 "unit modification of a pointwise equivalence"]
def unitIso (h : PointwiseEquivalence η) :
    StrongTrans.id F ≅ StrongTrans.vcomp η h.inverse :=
  StrongTrans.isoMk
    (η := StrongTrans.id F) (θ := StrongTrans.vcomp η h.inverse)
    h.unit (unitIso.naturality h)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pointwise counits as a modification from the inverse transformation
followed by the forward transformation to the identity. -/
theorem counitIso.naturality
    (h : PointwiseEquivalence η) {a b : B} (f : a ⟶ b) :
    G.map f ◁ (h.counit b).hom ≫
        ((StrongTrans.id G).naturality f).hom =
      ((StrongTrans.vcomp h.inverse η).naturality f).hom ≫
        (h.counit a).hom ▷ G.map f := by
  have hm := (Bicategory.mateEquiv_eq_iff (h.app a).symm.toAdjunction
    (h.app b).symm.toAdjunction (h.inverse.naturality f).hom
    (η.naturality f).inv).mp
      ((Bicategory.mateEquiv (h.app a).symm.toAdjunction
        (h.app b).symm.toAdjunction).apply_symm_apply _)
  rw [Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply] at hm
  simp only [Category.assoc] at hm
  change (λ_ (G.map f)).inv ≫ (h.counit a).inv ▷ G.map f ≫
      (α_ _ _ _).hom ≫ h.invApp a ◁ (η.naturality f).inv =
    (ρ_ (G.map f)).inv ≫ G.map f ◁ (h.counit b).inv ≫
      (α_ _ _ _).inv ≫ (h.inverse.naturality f).hom ▷ η.app b ≫
      (α_ _ _ _).hom at hm
  dsimp only [StrongTrans.vcomp, StrongTrans.mkOfOplax,
    Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, StrongTrans.toOplax,
    StrongTrans.id, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
    Bicategory.whiskerRightIso]
  simp only [Category.assoc]
  change G.map f ◁ (h.counit b).hom ≫
      (ρ_ (G.map f)).hom ≫ (λ_ (G.map f)).inv =
    (α_ _ _ _).inv ≫ (h.inverse.naturality f).hom ▷ η.app b ≫
      (α_ _ _ _).hom ≫ h.invApp a ◁ (η.naturality f).hom ≫
      (α_ _ _ _).inv ≫ (h.counit a).hom ▷ G.map f
  dsimp only [inverse] at hm ⊢
  simpa only [Category.assoc, Iso.hom_inv_id_assoc,
    Bicategory.whiskerLeft_inv_hom_assoc,
    Bicategory.whiskerLeft_hom_inv_assoc,
    Bicategory.inv_hom_whiskerRight, Category.comp_id] using
      congrArg (fun z ↦ G.map f ◁ (h.counit b).hom ≫
        (ρ_ (G.map f)).hom ≫ z ≫
        h.invApp a ◁ (η.naturality f).hom ≫
        (α_ (h.invApp a) (η.app a) (G.map f)).inv ≫
        (h.counit a).hom ▷ G.map f) hm

/-- The pointwise counits assemble into the counit isomorphism of strong transformations. -/
@[stacks 0040 "counit modification of a pointwise equivalence"]
def counitIso (h : PointwiseEquivalence η) :
    StrongTrans.vcomp h.inverse η ≅ StrongTrans.id G :=
  StrongTrans.isoMk
    (η := StrongTrans.vcomp h.inverse η) (θ := StrongTrans.id G)
    h.counit (counitIso.naturality h)

/-- The forward unit component of the assembled strong-transformation equivalence. -/
@[simp]
theorem unitIso.hom.app (h : PointwiseEquivalence η) (a : B) :
    h.unitIso.hom.as.app a = (h.unit a).hom := by
  rfl

/-- The inverse unit component of the assembled strong-transformation equivalence. -/
@[simp]
theorem unitIso.inv.app (h : PointwiseEquivalence η) (a : B) :
    h.unitIso.inv.as.app a = (h.unit a).inv := by
  rfl

/-- The forward counit component of the assembled strong-transformation equivalence. -/
@[simp]
theorem counitIso.hom.app (h : PointwiseEquivalence η) (a : B) :
    h.counitIso.hom.as.app a = (h.counit a).hom := by
  rfl

/-- The inverse counit component of the assembled strong-transformation equivalence. -/
@[simp]
theorem counitIso.inv.app (h : PointwiseEquivalence η) (a : B) :
    h.counitIso.inv.as.app a = (h.counit a).inv := by
  rfl

/-- The assembled unit and counit satisfy the left triangle identity in the functor
bicategory. -/
theorem toEquivalence.left_triangle
    (h : PointwiseEquivalence η) :
    Bicategory.leftZigzagIso h.unitIso h.counitIso =
      λ_ η ≪≫ (ρ_ η).symm := by
  apply Iso.ext
  apply StrongTrans.homCategory.ext
  intro a
  exact congrArg Iso.hom (h a).left_triangle

/-- A strong transformation equipped with chosen pointwise equivalence data is an equivalence
in the pseudofunctor bicategory. -/
@[stacks 0040 "pseudofunctor equivalence from pointwise equivalence data"]
def toEquivalence (h : PointwiseEquivalence η) : F ≌ G where
  hom := η
  inv := h.inverse
  unit := h.unitIso
  counit := h.counitIso
  left_triangle := toEquivalence.left_triangle h

/-- The forward strong transformation of the assembled equivalence is the original
transformation. -/
@[simp]
theorem toEquivalence.hom (h : PointwiseEquivalence η) :
    h.toEquivalence.hom = η := by
  rfl

/-- The inverse strong transformation of the assembled equivalence is the mate-defined
pointwise inverse. -/
@[simp]
theorem toEquivalence.inv (h : PointwiseEquivalence η) :
    h.toEquivalence.inv = h.inverse := by
  rfl

/-- The unit of the assembled equivalence is `unitIso`. -/
@[simp]
theorem toEquivalence.unit (h : PointwiseEquivalence η) :
    h.toEquivalence.unit = h.unitIso := by
  rfl

/-- The counit of the assembled equivalence is `counitIso`. -/
@[simp]
theorem toEquivalence.counit (h : PointwiseEquivalence η) :
    h.toEquivalence.counit = h.counitIso := by
  rfl

/-- The forward component of the assembled equivalence is the original strong-transformation
component. -/
@[simp]
theorem toEquivalence.hom.app (h : PointwiseEquivalence η) (a : B) :
    h.toEquivalence.hom.app a = η.app a := by
  rfl

/-- The inverse component of the assembled equivalence is the chosen pointwise inverse. -/
@[simp]
theorem toEquivalence.inv.app (h : PointwiseEquivalence η) (a : B) :
    h.toEquivalence.inv.app a = h.invApp a := by
  rfl

/-- The forward unit cell of the assembled equivalence is the supplied pointwise unit cell. -/
@[simp]
theorem toEquivalence.unit.hom.app (h : PointwiseEquivalence η) (a : B) :
    h.toEquivalence.unit.hom.as.app a = (h.unit a).hom := by
  rfl

/-- The inverse unit cell of the assembled equivalence is the inverse supplied pointwise unit
cell. -/
@[simp]
theorem toEquivalence.unit.inv.app (h : PointwiseEquivalence η) (a : B) :
    h.toEquivalence.unit.inv.as.app a = (h.unit a).inv := by
  rfl

/-- The forward counit cell of the assembled equivalence is the supplied pointwise counit
cell. -/
@[simp]
theorem toEquivalence.counit.hom.app (h : PointwiseEquivalence η) (a : B) :
    h.toEquivalence.counit.hom.as.app a = (h.counit a).hom := by
  rfl

/-- The inverse counit cell of the assembled equivalence is the inverse supplied pointwise
counit cell. -/
@[simp]
theorem toEquivalence.counit.inv.app (h : PointwiseEquivalence η) (a : B) :
    h.toEquivalence.counit.inv.as.app a = (h.counit a).inv := by
  rfl

/-- Evaluating the assembled functor-bicategory equivalence recovers the supplied pointwise
equivalence. -/
@[simp]
theorem toEquivalence.app (h : PointwiseEquivalence η) (a : B) :
    h.toEquivalence.app a = h.app a := by
  have hext : ∀ (e₁ e₂ : F.obj a ≌ G.obj a),
      e₁.hom = e₂.hom → e₁.inv = e₂.inv →
      HEq e₁.unit e₂.unit → HEq e₁.counit e₂.counit → e₁ = e₂ := by
    intro e₁ e₂ hhom hinv hunit hcounit
    cases e₁
    cases e₂
    simp_all
  apply hext
  · simp
  · simp
  · apply heq_of_eq
    apply Iso.ext <;> simp
  · apply heq_of_eq
    apply Iso.ext <;> simp

/-- Extracting pointwise equivalence data from the equivalence assembled from it recovers
the original data. -/
@[simp]
theorem toEquivalence.ofEquivalence (h : PointwiseEquivalence η) :
    ofEquivalence h.toEquivalence = h := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Assembling the pointwise data extracted from a functor-bicategory equivalence recovers
the original equivalence. -/
@[simp]
theorem ofEquivalence.toEquivalence (e : F ≌ G) :
    (ofEquivalence e).toEquivalence = e := by
  have faithful {x y z : D} (l : x ⟶ y) (r : y ⟶ x)
      (ε : r ≫ l ≅ 𝟙 y) {p q : y ⟶ z} (β γ : p ⟶ q)
      (w : l ◁ β = l ◁ γ) : β = γ := by
    have hw := congrArg (fun δ ↦ (α_ r l p).hom ≫ r ◁ δ ≫ (α_ r l q).inv) w
    have hw' : (r ≫ l) ◁ β = (r ≫ l) ◁ γ := by
      simpa only [← Bicategory.comp_whiskerLeft] using hw
    have hh := congrArg (fun δ ↦ ε.inv ▷ p ≫ δ) hw'
    simpa only [← Bicategory.whisker_exchange, cancel_mono,
      Bicategory.whiskerLeft_iff] using hh
  have hnat : ∀ {a b : B} (f : a ⟶ b),
      ((ofEquivalence e).inverse.naturality f).hom =
        (e.inv.naturality f).hom := by
    intro a b f
    have hc := (unitIso.naturality (ofEquivalence e) f).trans
      (e.unit.hom.as.naturality f).symm
    change F.map f ◁ ((ofEquivalence e).unit b).hom ≫
        (α_ _ _ _).inv ≫ (e.hom.naturality f).hom ▷ e.inv.app b ≫
        (α_ _ _ _).hom ≫ e.hom.app a ◁
          ((ofEquivalence e).inverse.naturality f).hom ≫ (α_ _ _ _).inv =
      F.map f ◁ ((ofEquivalence e).unit b).hom ≫
        (α_ _ _ _).inv ≫ (e.hom.naturality f).hom ▷ e.inv.app b ≫
        (α_ _ _ _).hom ≫ e.hom.app a ◁
          (e.inv.naturality f).hom ≫ (α_ _ _ _).inv at hc
    have hc' : e.hom.app a ◁ ((ofEquivalence e).inverse.naturality f).hom =
        e.hom.app a ◁ (e.inv.naturality f).hom := by
      apply (cancel_mono (α_ (e.hom.app a) (e.inv.app a) (F.map f)).inv).mp
      dsimp only [inverse, invApp, onHom, ofEquivalence] at hc ⊢
      simp only [cancel_epi] at hc
      exact hc
    exact faithful (e.hom.app a) (e.inv.app a)
      ((ofEquivalence e).counit a) _ _ hc'
  have hinv : (ofEquivalence e).inverse = e.inv := by
    have hext : ∀ (θ₁ θ₂ : G ⟶ F), θ₁.app = θ₂.app →
        HEq (@StrongTrans.naturality _ _ _ _ _ _ θ₁)
          (@StrongTrans.naturality _ _ _ _ _ _ θ₂) → θ₁ = θ₂ := by
      intro θ₁ θ₂ happ hnat
      cases θ₁
      cases θ₂
      dsimp only at happ hnat
      cases happ
      cases hnat
      rfl
    apply hext (ofEquivalence e).inverse e.inv rfl
    apply heq_of_eq
    funext a b f
    exact Iso.ext (hnat f)
  have hext : ∀ (e₁ e₂ : F ≌ G), e₁.hom = e₂.hom → e₁.inv = e₂.inv →
      (∀ a, HEq (e₁.unit.hom.as.app a) (e₂.unit.hom.as.app a)) →
      (∀ a, HEq (e₁.counit.hom.as.app a) (e₂.counit.hom.as.app a)) → e₁ = e₂ := by
    intro e₁ e₂ hhom hinv hunit hcounit
    cases e₁ with
    | mk hom₁ inv₁ unit₁ counit₁ triangle₁ =>
      cases e₂ with
      | mk hom₂ inv₂ unit₂ counit₂ triangle₂ =>
        dsimp only at hhom hinv hunit hcounit
        cases hhom
        cases hinv
        have hu : unit₁ = unit₂ :=
          Iso.ext (StrongTrans.homCategory.ext (fun a ↦ eq_of_heq (hunit a)))
        have hc : counit₁ = counit₂ :=
          Iso.ext (StrongTrans.homCategory.ext (fun a ↦ eq_of_heq (hcounit a)))
        cases hu
        cases hc
        rfl
  apply hext (ofEquivalence e).toEquivalence e rfl hinv
  · intro a
    rfl
  · intro a
    rfl

/- Data audit (mathlib 4.32): `unitIso` and `counitIso` retain the supplied
pointwise isomorphisms componentwise; `toEquivalence` retains `η` literally as
its forward transformation. Any `sorryAx` is confined to mate compatibility,
inverse coherence, and evaluation proof fields in imported constructions. -/

end PointwiseEquivalence

end Pseudofunctor.StrongTrans

end CategoryTheory
