module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.Order.Closure
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.SaturationAxiom

/-!
# Saturation of a morphism property

The saturation of `S : MorphismProperty C` consists of the morphisms sent to isomorphisms by the
canonical localization functor `S.Q`.  This operation is packaged as a `ClosureOperator`; its
fixed points are the saturated morphism properties.

The construction is meaningful without a calculus of fractions.  The two-sided description and
the inheritance of fraction calculi are exposed separately under their precise additional
hypotheses.
-/

@[expose] public section

universe v v₂ u w

namespace CategoryTheory
namespace MorphismProperty

variable {C : Type u} [Category.{v} C]

/- `saturation` below owns its computational map directly. Its three construction laws are
implementation details; downstream mathematics should use the generic `ClosureOperator`
API. -/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The explicit localization-inversion operation is monotone in the morphism property. -/
theorem saturationMonotone :
    Monotone (fun S : MorphismProperty C =>
      (isomorphisms S.Localization).inverseImage S.Q) := by
  intro S T h X Y f hf
  change IsIso (S.Q.map f) at hf
  change IsIso (T.Q.map f)
  let hST : S.IsInvertedBy T.Q := fun _ _ g hg => T.Q_inverts g (h g hg)
  let F : S.Localization ⥤ T.Localization := Localization.lift T.Q hST S.Q
  let α : S.Q ⋙ F ≅ T.Q := Localization.fac T.Q hST S.Q
  exact (NatIso.isIso_map_iff α f).mp (by
    change IsIso (F.map (S.Q.map f))
    infer_instance)
/- Proof strategy: for `S ≤ T`, factor `T.Q` through the localization at `S`. The comparison
functor carries every morphism inverted by `S.Q` to an isomorphism, and the canonical comparison
with `T.Q` reflects membership in the localization-inversion operation for `T`. -/

/-- Every morphism property is contained in its explicit localization-inversion operation. -/
theorem leSaturation (S : MorphismProperty C) :
    S ≤ (isomorphisms S.Localization).inverseImage S.Q := by
  exact S.Q_inverts
/- Proof strategy: this is exactly `S.Q_inverts`, viewed as the inclusion of `S` in the inverse
image of the isomorphism property along `S.Q`. -/

/-- Applying the explicit localization-inversion operation twice has no further effect. -/
theorem saturationIdempotent (S : MorphismProperty C) :
    let T : MorphismProperty C := (isomorphisms S.Localization).inverseImage S.Q
    (isomorphisms T.Localization).inverseImage T.Q = T := by
  dsimp only
  let T : MorphismProperty C := (isomorphisms S.Localization).inverseImage S.Q
  apply le_antisymm
  · intro X Y f hf
    change IsIso (T.Q.map f) at hf
    letI : IsIso (T.Q.map f) := hf
    change IsIso (S.Q.map f)
    let hT : T.IsInvertedBy S.Q := fun _ _ g hg => hg
    let F : T.Localization ⥤ S.Localization := Localization.lift S.Q hT T.Q
    let α : T.Q ⋙ F ≅ S.Q := Localization.fac S.Q hT T.Q
    exact (NatIso.isIso_map_iff α f).mp (by
      change IsIso (F.map (T.Q.map f))
      infer_instance)
  · exact leSaturation T
/- Proof strategy: localizing at the morphisms already inverted by `S.Q` has the same universal
property as localizing at `S`. Compare both canonical localization models, use preservation and
reflection of isomorphisms by the comparison equivalence for one inclusion, and use
`leSaturation` for the other. -/

end Implementation

/-- Saturation is the closure operator sending a morphism property `S` to the morphisms carried
to isomorphisms by the canonical localization functor `S.Q`.

The two-sided description and the inheritance of fraction calculi are established under their
respective hypotheses. -/
@[stacks 05Q9 "saturation closure operator by the canonical localization"]
def saturation : ClosureOperator (MorphismProperty C) where
  toFun := fun S => (isomorphisms S.Localization).inverseImage S.Q
  monotone' := Implementation.saturationMonotone
  le_closure' := Implementation.leSaturation
  idempotent' := Implementation.saturationIdempotent

/-- Evaluation of the saturation closure operator in its canonical localization model. -/
@[simp]
theorem saturation.apply (S : MorphismProperty C) :
    (saturation (C := C)) S = (isomorphisms S.Localization).inverseImage S.Q := rfl
/- Proof strategy: unfold the explicit computational field of `saturation`. -/

/-- Membership in `saturation S` means that the canonical localization sends the morphism to an
isomorphism. -/
@[simp]
theorem saturation.mem_iff (S : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    (saturation (C := C) S) f ↔ IsIso (S.Q.map f) := by
  rfl
/- Proof strategy: rewrite with `saturation.apply` and unfold membership in `inverseImage` and
`isomorphisms`. -/

/-- Membership in `saturation S` is independent of the chosen localization model. -/
theorem saturation.mem_iff_of_isLocalization (S : MorphismProperty C)
    {D : Type w} [Category.{v₂} D] (L : C ⥤ D) [L.IsLocalization S]
    {X Y : C} (f : X ⟶ Y) :
    (saturation (C := C) S) f ↔ IsIso (L.map f) := by
  rw [saturation.mem_iff]
  let E := Localization.equivalenceFromModel L S
  let α := Localization.qCompEquivalenceFromModelFunctorIso L S
  constructor
  · intro hf
    letI : IsIso (S.Q.map f) := hf
    haveI : IsIso ((S.Q ⋙ E.functor).map f) := by
      change IsIso (E.functor.map (S.Q.map f))
      infer_instance
    haveI : IsIso (α.hom.app Y) := NatIso.hom_app_isIso α Y
    haveI : IsIso ((S.Q ⋙ E.functor).map f ≫ α.hom.app Y) := by infer_instance
    haveI : IsIso (α.hom.app X ≫ L.map f) := by
      rw [← α.hom.naturality f]
      infer_instance
    exact IsIso.of_isIso_comp_left (α.hom.app X) (L.map f)
  · intro hf
    letI : IsIso (L.map f) := hf
    haveI : IsIso (α.hom.app X) := NatIso.hom_app_isIso α X
    haveI : IsIso (α.hom.app X ≫ L.map f) := by infer_instance
    haveI : IsIso (α.hom.app Y) := NatIso.hom_app_isIso α Y
    haveI : IsIso ((S.Q ⋙ E.functor).map f ≫ α.hom.app Y) := by
      rw [α.hom.naturality f]
      infer_instance
    haveI : IsIso ((S.Q ⋙ E.functor).map f) :=
      IsIso.of_isIso_comp_right ((S.Q ⋙ E.functor).map f) (α.hom.app Y)
    haveI : IsIso (E.functor.map (S.Q.map f)) := by
      change IsIso ((S.Q ⋙ E.functor).map f)
      infer_instance
    exact E.fullyFaithfulFunctor.isIso_of_isIso_map (S.Q.map f)
/- Proof strategy: compare `L` with `S.Q` using
`Localization.equivalenceFromModel L S` and
`Localization.qCompEquivalenceFromModelFunctorIso L S`; equivalences and naturally isomorphic
functors preserve and reflect isomorphisms. -/

variable (S : MorphismProperty C)

/-- Assuming both calculi of fractions, a morphism lies in `saturation S` exactly when it admits
a postcomposition and a precomposition lying in `S`. -/
theorem saturation.mem_iff_two_sided [S.HasLeftCalculusOfFractions]
    [S.HasRightCalculusOfFractions] {X Y : C} (f : X ⟶ Y) :
    (saturation (C := C) S) f ↔
      ∃ (Z₁ Z₂ : C) (g : Y ⟶ Z₁) (h : Z₂ ⟶ X), S (f ≫ g) ∧ S (h ≫ f) := by
  rw [saturation.mem_iff]
  constructor
  · intro hf
    letI := hf
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction S.Q S (inv (S.Q.map f))
    have eq₁ : S.Q.map (f ≫ φ.f) = S.Q.map φ.s := by
      rw [S.Q.map_comp, ← φ.map_comp_map_s S.Q (Localization.inverts S.Q S), ← hφ]
      simp [Category.assoc]
    obtain ⟨Z₁, t, ht, eq₁⟩ := (map_eq_iff_postcomp S.Q S _ _).mp eq₁
    obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction S.Q S (inv (S.Q.map f))
    have eq₂ : S.Q.map (ψ.f ≫ f) = S.Q.map ψ.s := by
      rw [S.Q.map_comp, ← ψ.map_s_comp_map S.Q (Localization.inverts S.Q S), ← hψ]
      simp [Category.assoc]
    obtain ⟨Z₂, u, hu, eq₂⟩ := (map_eq_iff_precomp S.Q S _ _).mp eq₂
    refine ⟨Z₁, Z₂, φ.f ≫ t, u ≫ ψ.f, ?_, ?_⟩
    · rw [← Category.assoc, eq₁]
      exact S.comp_mem _ _ φ.hs ht
    · rw [Category.assoc, eq₂]
      exact S.comp_mem _ _ hu ψ.hs
  · rintro ⟨Z₁, Z₂, g, h, hg, hh⟩
    haveI : IsIso (S.Q.map f ≫ S.Q.map g) := by
      rw [← S.Q.map_comp]
      exact S.Q_inverts _ hg
    haveI : IsIso (S.Q.map h ≫ S.Q.map f) := by
      rw [← S.Q.map_comp]
      exact S.Q_inverts _ hh
    let r := S.Q.map g ≫ inv (S.Q.map f ≫ S.Q.map g)
    let l := inv (S.Q.map h ≫ S.Q.map f) ≫ S.Q.map h
    have hr : S.Q.map f ≫ r = 𝟙 _ := by simp [r, ← Category.assoc]
    have hl : l ≫ S.Q.map f = 𝟙 _ := by simp [l, Category.assoc]
    have hrl : l = r := by
      calc
        l = l ≫ (S.Q.map f ≫ r) := by rw [hr, Category.comp_id]
        _ = r := by rw [← Category.assoc, hl, Category.id_comp]
    exact ⟨⟨r, hr, hrl ▸ hl⟩⟩
/- Proof strategy: represent the inverse of `S.Q.map f` once by a left fraction and once by a
right fraction, then clear denominators with `map_eq_iff_postcomp` and
`map_eq_iff_precomp`. Conversely, the two composite witnesses supply a right inverse and a left
inverse for `S.Q.map f`, hence an `IsIso` instance. -/

/-- The left calculus of fractions passes from `S` to `saturation S`. -/
instance saturation.left.hasCalculusOfFractions [S.HasLeftCalculusOfFractions] :
    ((saturation (C := C)) S).HasLeftCalculusOfFractions where
  toIsMultiplicative := by
    change ((isomorphisms S.Localization).inverseImage S.Q).IsMultiplicative
    infer_instance
  exists_leftFraction {X Y} φ := by
    haveI : IsIso (S.Q.map φ.s) := (saturation.mem_iff S φ.s).mp φ.hs
    obtain ⟨ψ, hψ⟩ := Localization.exists_leftFraction S.Q S
      (inv (S.Q.map φ.s) ≫ S.Q.map φ.f)
    have eq : S.Q.map (φ.f ≫ ψ.s) = S.Q.map (φ.s ≫ ψ.f) := by
      simp only [S.Q.map_comp]
      rw [← ψ.map_comp_map_s S.Q (Localization.inverts S.Q S), ← hψ]
      simp [Category.assoc]
    obtain ⟨Z, t, ht, eq⟩ := (map_eq_iff_postcomp S.Q S _ _).mp eq
    refine ⟨⟨ψ.f ≫ t, ψ.s ≫ t,
      saturation.le_closure S _ (S.comp_mem _ _ ψ.hs ht)⟩, ?_⟩
    simpa only [Category.assoc] using eq
  ext {X' X Y} f₁ f₂ s hs eq := by
    haveI : IsIso (S.Q.map s) := (saturation.mem_iff S s).mp hs
    have heq : S.Q.map f₁ = S.Q.map f₂ := by
      apply (cancel_epi (S.Q.map s)).mp
      simpa only [← S.Q.map_comp] using congrArg S.Q.map eq
    obtain ⟨Z, t, ht, heq⟩ := (map_eq_iff_postcomp S.Q S _ _).mp heq
    exact ⟨Z, t, saturation.le_closure S _ ht, heq⟩
/- Proof strategy: represent the required localized arrows by left fractions over `S`. For Ore
squares and cancellation, clear the remaining equality with `map_eq_iff_postcomp`; each resulting
denominator belongs to `S`, hence to `saturation S` by extensivity. -/

/-- The right calculus of fractions passes from `S` to `saturation S`. -/
instance saturation.right.hasCalculusOfFractions [S.HasRightCalculusOfFractions] :
    ((saturation (C := C)) S).HasRightCalculusOfFractions where
  toIsMultiplicative := by
    change ((isomorphisms S.Localization).inverseImage S.Q).IsMultiplicative
    infer_instance
  exists_rightFraction {X Y} φ := by
    haveI : IsIso (S.Q.map φ.s) := (saturation.mem_iff S φ.s).mp φ.hs
    obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction S.Q S
      (S.Q.map φ.f ≫ inv (S.Q.map φ.s))
    have eq : S.Q.map (ψ.s ≫ φ.f) = S.Q.map (ψ.f ≫ φ.s) := by
      simp only [S.Q.map_comp]
      rw [← ψ.map_s_comp_map S.Q (Localization.inverts S.Q S), ← hψ]
      simp [Category.assoc]
    obtain ⟨Z, t, ht, eq⟩ := (map_eq_iff_precomp S.Q S _ _).mp eq
    refine ⟨⟨t ≫ ψ.s, saturation.le_closure S _ (S.comp_mem _ _ ht ψ.hs),
      t ≫ ψ.f⟩, ?_⟩
    simpa only [Category.assoc] using eq
  ext {X Y Y'} f₁ f₂ s hs eq := by
    haveI : IsIso (S.Q.map s) := (saturation.mem_iff S s).mp hs
    have heq : S.Q.map f₁ = S.Q.map f₂ := by
      apply (cancel_mono (S.Q.map s)).mp
      simpa only [← S.Q.map_comp] using congrArg S.Q.map eq
    obtain ⟨Z, t, ht, heq⟩ := (map_eq_iff_precomp S.Q S _ _).mp heq
    exact ⟨Z, t, saturation.le_closure S _ ht, heq⟩
/- Proof strategy: dualize `saturation.left.hasCalculusOfFractions`, using right-fraction
representatives and `map_eq_iff_precomp`; extensivity again puts every old denominator in
`saturation S`. -/

/-- `saturation S` satisfies the saturation axiom. -/
instance saturation.hasSaturationAxiom :
    ((saturation (C := C)) S).HasSaturationAxiom := by
  change ((isomorphisms S.Localization).inverseImage S.Q).HasSaturationAxiom
  infer_instance
/- Proof strategy: rewrite `saturation.apply`; the result is the canonical
`HasSaturationAxiom.inverseImage` instance applied to the isomorphism property and `S.Q`. -/

/-- For a morphism property with both calculi of fractions, being a fixed point of `saturation`
is equivalent to satisfying the saturation axiom. -/
theorem saturation.isClosed_iff [S.HasLeftCalculusOfFractions]
    [S.HasRightCalculusOfFractions] :
    (saturation (C := C)).IsClosed S ↔ S.HasSaturationAxiom := by
  constructor
  · intro h
    refine ⟨?_⟩
    intro X₀ X₁ X₂ X₃ f g k hfg hgk
    have hg : saturation S g :=
      (saturation.mem_iff_two_sided S g).mpr ⟨X₃, X₀, k, f, hgk, hfg⟩
    rwa [h.closure_eq] at hg
  · intro h
    apply (saturation (C := C)).isClosed_iff_closure_le.mpr
    intro X Y f hf
    obtain ⟨Z₁, Z₂, g, k, hg, hk⟩ := (saturation.mem_iff_two_sided S f).mp hf
    exact HasSaturationAxiom.mem_of_comp_mem k f g hk hg
/- Proof strategy: if `S` is fixed, transport `saturation.hasSaturationAxiom S` across
`ClosureOperator.IsClosed.closure_eq`. Conversely, use
`saturation.mem_iff_two_sided`: the saturation axiom applied to `h`, `f`, and `g` proves
`saturation S ≤ S`, while `saturation.le_closure S` supplies the reverse inclusion. -/

/-- Among morphism properties with both calculi and the saturation axiom, `saturation S` is the
least one containing `S`. -/
theorem saturation.le_iff [S.HasLeftCalculusOfFractions]
    [S.HasRightCalculusOfFractions] {T : MorphismProperty C}
    [T.HasLeftCalculusOfFractions] [T.HasRightCalculusOfFractions]
    [T.HasSaturationAxiom] :
    (saturation (C := C)) S ≤ T ↔ S ≤ T := by
  constructor
  · intro h
    exact (saturation.le_closure S).trans h
  · intro h
    exact ClosureOperator.closure_min h ((saturation.isClosed_iff T).2 inferInstance)
/- Proof strategy: the forward implication composes the assumed inclusion with
`saturation.le_closure S`. For the reverse implication, turn the three instances on `T` into
the fixed-point fact given by `saturation.isClosed_iff`, then apply
`saturation.closure_min`. -/

end MorphismProperty
end CategoryTheory
