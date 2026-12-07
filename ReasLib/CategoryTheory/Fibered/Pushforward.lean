module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Property
public import ReasLib.CategoryTheory.Fibered.VerticalMorphism
public import ReasLib.CategoryTheory.Limits.FiniteNonempty

/-!
# Pushforward of fibered categories

For a functor `u : C ⥤ D` and a fibered category `p : S ⥤ C`, the pushforward `u ₚ S` is the
localization of the 2-fibre product `u ₚₚ S` at strongly-cartesian vertical morphisms.
This construction is independent of any topology or stack condition.

## Main declarations

* `CategoryTheory.Functor.pushforwardSource` — the prelocalized category `u ₚₚ S`.
* `CategoryTheory.Functor.pushforwardFractions` — the inverted morphism property.
* `CategoryTheory.Functor.pushforward` — the localized category `u ₚ S`.
* `CategoryTheory.Functor.Pushforward.ProjectionChoice` — raw projection certification.
* `CategoryTheory.Functor.Pushforward.projection` — the projection induced by an explicit
  fraction-inversion proof.
* `CategoryTheory.Functor.pushforwardProjection` — the projection `u ₚ S ⥤ D`.
* `CategoryTheory.FiberedCategoryOver.Pushforward.ProjectionChoice` — bundled fibred
  projection certification.
* `CategoryTheory.FiberedCategoryOver.pushforward` — the explicitly certified bundled
  pushforward.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Limits

namespace Functor

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The prelocalized pushforward category `u ₚₚ S`, the 2-fibre product of the comma projection
with `p`. -/
@[stacks 04WG "prelocalized pushforward source"]
abbrev pushforwardSource (u : C ⥤ D) (p : S ⥤ C) :=
  CategoricalPullback (Comma.snd (𝟭 D) u) p

/-- Notation: `u ₚₚ p` for the prelocalized pushforward source. -/
scoped infixr:100 " ₚₚ " => pushforwardSource

open scoped Functor

namespace Pushforward

/-- The projection from the prelocalized pushforward source to `D`, obtained from the left
component of the comma category. -/
@[stacks 04WG "prelocalized pushforward source projection"]
abbrev sourceProjection (u : C ⥤ D) (p : S ⥤ C) :
    u ₚₚ p ⥤ D :=
  CategoricalPullback.π₁ (Comma.snd (𝟭 D) u) p ⋙ Comma.fst (𝟭 D) u

set_option backward.isDefEq.respectTransparency false in
/-- Verticality for the prelocalized source projection is equivalent to the component condition
that the left comma morphism is an identity transport. -/
@[stacks 04WG "prelocalized pushforward vertical criterion"]
theorem sourceProjection.vertical_iff (u : C ⥤ D) (p : S ⥤ C)
    {X Y : u ₚₚ p} (f : X ⟶ Y) :
    (sourceProjection u p).verticalMorphisms f ↔
      ∃ hV : X.fst.left = Y.fst.left, f.fst.left = eqToHom hV := by
  let q := sourceProjection u p
  constructor
  · rintro ⟨V, hV⟩
    letI := hV
    refine ⟨(IsHomLift.domain_eq q (𝟙 V) f).trans
      (IsHomLift.codomain_eq q (𝟙 V) f).symm, ?_⟩
    change q.map f = _
    rw [IsHomLift.fac' q (𝟙 V) f]
    simp only [Category.id_comp, eqToHom_trans]
  · rintro ⟨h, hf⟩
    refine ⟨Y.fst.left, ?_⟩
    exact IsHomLift.of_fac' q (𝟙 Y.fst.left) f h rfl (by simpa using! hf)

end Pushforward

/-- The morphism property on `u ₚₚ S` selecting vertical strongly-cartesian morphisms. -/
@[stacks 04WF "pushforward fraction class"]
def pushforwardFractions (u : C ⥤ D) (p : S ⥤ C) :
    MorphismProperty (u ₚₚ p) :=
  (Pushforward.sourceProjection u p).verticalMorphisms ⊓
    (IsStronglyCartesian.property p).inverseImage
      (CategoricalPullback.π₂ (Comma.snd (𝟭 D) u) p)

/-- Membership in the pushforward denominator property means verticality for the source
projection together with strong cartesianness of the second categorical-pullback component. -/
@[stacks 04WF "pushforward fraction membership criterion"]
theorem pushforwardFractions.mem_iff (u : C ⥤ D) (p : S ⥤ C)
    {X Y : u ₚₚ p} (f : X ⟶ Y) :
    u.pushforwardFractions p f ↔
      (Pushforward.sourceProjection u p).verticalMorphisms f ∧
        p.IsStronglyCartesian (p.map f.snd) f.snd := Iff.rfl

namespace pushforwardFractions

/-- The pushforward denominator property contains identities and is closed under composition.
No finite-limit hypothesis is needed for this multiplicative part. -/
@[stacks 04WF "pushforward fraction multiplicativity"]
instance isMultiplicative (u : C ⥤ D) (p : S ⥤ C) :
    (u.pushforwardFractions p).IsMultiplicative where
  id_mem X := by
    refine ⟨⟨(Pushforward.sourceProjection u p).obj X, ?_⟩, ?_⟩
    · infer_instance
    · change p.IsStronglyCartesian (p.map (𝟙 X.snd)) (𝟙 X.snd)
      infer_instance
  comp_mem f g hf hg := by
    let q := Pushforward.sourceProjection u p
    obtain ⟨U, hfU⟩ := hf.1
    obtain ⟨V, hgV⟩ := hg.1
    letI := hfU
    letI := hgV
    have hUV : U = V :=
      (IsHomLift.codomain_eq q (𝟙 U) f).symm.trans
        (IsHomLift.domain_eq q (𝟙 V) g)
    subst V
    refine ⟨⟨U, ?_⟩, ?_⟩
    · infer_instance
    · letI : p.IsStronglyCartesian (p.map f.snd) f.snd := hf.2
      letI : p.IsStronglyCartesian (p.map g.snd) g.snd := hg.2
      change p.IsStronglyCartesian (p.map (f.snd ≫ g.snd)) (f.snd ≫ g.snd)
      rw [p.map_comp]
      infer_instance

/-- Strong cartesianness is independent of the displayed endpoints of its base arrow. -/
private theorem stronglyCartesian_over_map (p : S ⥤ C)
    {U V : C} {x y : S} {f : U ⟶ V} {g : x ⟶ y}
    (h : p.IsStronglyCartesian f g) : p.IsStronglyCartesian (p.map g) g := by
  cases h.toIsHomLift
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- If `p` is fibered, `C` has pullbacks and equalizers, and `u` preserves the corresponding
finite shapes, then the vertical strongly-cartesian morphisms in `u ₚₚ p` admit a right calculus
of fractions. This is the full right-multiplicative-system conclusion of Stacks 04WF. -/
@[stacks 04WF "pushforward fractions admit a right calculus"]
instance hasRightCalculus
    (u : C ⥤ D) (p : S ⥤ C) [p.IsFibered]
    [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u] :
    (u.pushforwardFractions p).HasRightCalculusOfFractions where
  exists_rightFraction {X Y} φ := by
    classical
    let f := φ.f
    let s := φ.s
    obtain ⟨hV, hsV⟩ := (Pushforward.sourceProjection.vertical_iff u p s).mp φ.hs.1
    let b := f.fst.left ≫ eqToHom hV.symm
    have hb : b ≫ s.fst.left = f.fst.left := by simp [b, hsV]
    let c := pullback.fst f.fst.right s.fst.right
    let d := pullback.snd f.fst.right s.fst.right
    have comm : X.fst.hom ≫ u.map f.fst.right =
        (b ≫ Y.fst.hom) ≫ u.map s.fst.right := by
      have fw : f.fst.left ≫ φ.Y'.fst.hom = X.fst.hom ≫ u.map f.fst.right := f.fst.w
      have sw : s.fst.left ≫ φ.Y'.fst.hom = Y.fst.hom ≫ u.map s.fst.right := s.fst.w
      rw [← fw, Category.assoc, ← sw, ← Category.assoc, hb]
    let L := isLimitOfHasPullbackOfPreservesLimit u f.fst.right s.fst.right
    let v := PullbackCone.IsLimit.lift L X.fst.hom (b ≫ Y.fst.hom) comm
    have vc : v ≫ u.map c = X.fst.hom := PullbackCone.IsLimit.lift_fst L _ _ comm
    have vd : v ≫ u.map d = b ≫ Y.fst.hom := PullbackCone.IsLimit.lift_snd L _ _ comm
    obtain ⟨z, δ, hδ⟩ := IsPreFibered.exists_isCartesian p rfl (c ≫ X.iso.hom)
    letI := hδ
    let i := eqToIso (IsHomLift.domain_eq p (c ≫ X.iso.hom) δ).symm
    have δw : c ≫ X.iso.hom = i.hom ≫ p.map δ := by
      simpa [i] using IsHomLift.fac p (c ≫ X.iso.hom) δ
    let Z : u ₚₚ p := { fst := ⟨X.fst.left, _, v⟩, snd := z, iso := i }
    let t : Z ⟶ X :=
      { fst := { left := 𝟙 _, right := c, w := by simpa using vc.symm }
        snd := δ
        w := by simpa using δw }
    have ht : u.pushforwardFractions p t := by
      refine ⟨(Pushforward.sourceProjection.vertical_iff u p t).mpr ⟨rfl, rfl⟩, ?_⟩
      change p.IsStronglyCartesian (p.map δ) δ
      exact stronglyCartesian_over_map p
        (inferInstance : p.IsStronglyCartesian (c ≫ X.iso.hom) δ)
    letI : p.IsStronglyCartesian (p.map s.snd) s.snd := φ.hs.2
    have factorBase : p.map (δ ≫ f.snd) =
        (i.inv ≫ d ≫ Y.iso.hom) ≫ p.map s.snd := by
      have fw : f.fst.right ≫ φ.Y'.iso.hom = X.iso.hom ≫ p.map f.snd := f.w
      have sw : s.fst.right ≫ φ.Y'.iso.hom = Y.iso.hom ≫ p.map s.snd := s.w
      calc
        p.map (δ ≫ f.snd) = i.inv ≫ (c ≫ X.iso.hom) ≫ p.map f.snd := by
          rw [δw]
          simp
        _ = i.inv ≫ (c ≫ f.fst.right) ≫ φ.Y'.iso.hom := by
          simp only [Category.assoc, ← fw]
        _ = i.inv ≫ (d ≫ s.fst.right) ≫ φ.Y'.iso.hom := by
          rw [pullback.condition]
        _ = (i.inv ≫ d ≫ Y.iso.hom) ≫ p.map s.snd := by
          simp only [Category.assoc, sw]
    obtain ⟨α, ⟨hα, hαfac⟩, _⟩ := IsStronglyCartesian.universal_property p
      (p.map s.snd) s.snd (i.inv ≫ d ≫ Y.iso.hom)
      (p.map (δ ≫ f.snd)) factorBase (δ ≫ f.snd)
    letI := hα
    have αw : d ≫ Y.iso.hom = i.hom ≫ p.map α := by
      rw [← IsHomLift.eq_of_isHomLift p (i.inv ≫ d ≫ Y.iso.hom) α]
      simp
    let a : Z ⟶ Y :=
      { fst := { left := b, right := d, w := vd.symm }
        snd := α
        w := αw }
    refine ⟨⟨t, ht, a⟩, ?_⟩
    apply CategoricalPullback.hom_ext
    · apply Comma.hom_ext
      · simpa [t, a] using hb.symm
      · exact pullback.condition
    · exact hαfac.symm
  ext {X Y Y'} f₁ f₂ s hs h := by
    classical
    have hb : f₁.fst.left = f₂.fst.left := by
      obtain ⟨hV, hsV⟩ := (Pushforward.sourceProjection.vertical_iff u p s).mp hs.1
      haveI : IsIso s.fst.left := by rw [hsV]; infer_instance
      exact (cancel_mono s.fst.left).mp (congrArg (fun k => k.fst.left) h)
    let a := f₁.fst.right
    let a' := f₂.fst.right
    let d := equalizer.ι a a'
    have comm : X.fst.hom ≫ u.map a = X.fst.hom ≫ u.map a' := by
      rw [← f₁.fst.w, ← f₂.fst.w, hb]
    let L := isLimitOfHasEqualizerOfPreservesLimit u a a'
    let v := Fork.IsLimit.lift L X.fst.hom comm
    have vd : v ≫ u.map d = X.fst.hom := Fork.IsLimit.lift_ι' L _ comm
    obtain ⟨z, δ, hδ⟩ := IsPreFibered.exists_isCartesian p rfl (d ≫ X.iso.hom)
    letI := hδ
    let i := eqToIso (IsHomLift.domain_eq p (d ≫ X.iso.hom) δ).symm
    have δw : d ≫ X.iso.hom = i.hom ≫ p.map δ := by
      simpa [i] using IsHomLift.fac p (d ≫ X.iso.hom) δ
    let Z : u ₚₚ p := { fst := ⟨X.fst.left, _, v⟩, snd := z, iso := i }
    let t : Z ⟶ X :=
      { fst := { left := 𝟙 _, right := d, w := by simpa using vd.symm }
        snd := δ
        w := by simpa using δw }
    have ht : u.pushforwardFractions p t := by
      refine ⟨(Pushforward.sourceProjection.vertical_iff u p t).mpr ⟨rfl, rfl⟩, ?_⟩
      change p.IsStronglyCartesian (p.map δ) δ
      exact stronglyCartesian_over_map p
        (inferInstance : p.IsStronglyCartesian (d ≫ X.iso.hom) δ)
    refine ⟨Z, t, ht, ?_⟩
    apply CategoricalPullback.hom_ext
    · apply Comma.hom_ext
      · simpa [t] using hb
      · exact equalizer.condition a a'
    · letI : p.IsStronglyCartesian (p.map s.snd) s.snd := hs.2
      have baseEq : p.map (δ ≫ f₁.snd) = p.map (δ ≫ f₂.snd) := by
        apply (cancel_epi i.hom).mp
        have w₁ : a ≫ Y.iso.hom = X.iso.hom ≫ p.map f₁.snd := f₁.w
        have w₂ : a' ≫ Y.iso.hom = X.iso.hom ≫ p.map f₂.snd := f₂.w
        calc
          i.hom ≫ p.map (δ ≫ f₁.snd) = (d ≫ a) ≫ Y.iso.hom := by
            simp only [p.map_comp, ← Category.assoc, ← δw]
            simp only [Category.assoc, ← w₁]
          _ = (d ≫ a') ≫ Y.iso.hom := by rw [equalizer.condition]
          _ = i.hom ≫ p.map (δ ≫ f₂.snd) := by
            simp only [p.map_comp, ← Category.assoc, ← δw]
            simp only [Category.assoc, ← w₂]
      letI : p.IsHomLift (p.map (δ ≫ f₁.snd)) (δ ≫ f₂.snd) := by
        rw [baseEq]
        infer_instance
      apply IsStronglyCartesian.ext p (p.map s.snd) s.snd (p.map (δ ≫ f₁.snd))
      change (δ ≫ f₁.snd) ≫ s.snd = (δ ≫ f₂.snd) ≫ s.snd
      have hsnd : f₁.snd ≫ s.snd = f₂.snd ≫ s.snd := congrArg (fun k => k.snd) h
      simpa only [Category.assoc] using congrArg (fun k => δ ≫ k) hsnd

end pushforwardFractions

/-- Lemma 8.12.6 (tag 04WG): the localized pushforward category `u ₚ S`. -/
@[stacks 04WG "localized pushforward category"]
abbrev pushforward (u : C ⥤ D) (p : S ⥤ C) :=
  (pushforwardFractions u p).Localization

/-- Notation: `u ₚ p` for the localized pushforward. -/
scoped infixr:100 " ₚ " => pushforward

namespace Pushforward

/-- The prelocalized projection inverts the vertical strongly-cartesian fraction property. -/
@[stacks 04WG "prelocalized pushforward projection inversion"]
theorem sourceProjection.invertsFractions (u : C ⥤ D) (p : S ⥤ C) :
    (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p) := by
  intro X Y f hf
  rcases hf.1 with ⟨V, hV⟩
  letI := hV
  rw [IsHomLift.fac' (sourceProjection u p) (𝟙 V) f]
  infer_instance

/-- An explicit choice certifying that the prelocalized pushforward projection descends through
the localization. Keeping this proof as an input prevents an unfinished existence theorem from
entering the localized projection functor. -/
@[stacks 04WG "raw pushforward projection choice"]
structure ProjectionChoice (u : C ⥤ D) (p : S ⥤ C) : Prop where
  /-- The source projection inverts every pushforward fraction. -/
  inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)

attribute [stacks 04WF "raw pushforward projection inversion field"]
  Functor.Pushforward.ProjectionChoice.inverts
attribute [stacks 04WG "raw pushforward projection inversion field"]
  Functor.Pushforward.ProjectionChoice.inverts

/-- The canonical raw projection choice supplied by the localization construction itself.

This named constructor is the default for ordinary consumers. The explicit projection-choice
parameter remains available for developments that need to pin a particular proof term or compare
two proof presentations.
-/
@[stacks 04WG "canonical raw pushforward projection choice"]
theorem ProjectionChoice.canonical (u : C ⥤ D) (p : S ⥤ C) :
    ProjectionChoice u p :=
  ⟨sourceProjection.invertsFractions u p⟩

/-- The projection from the localized pushforward induced by an explicit proof that the source
projection inverts the pushforward fractions. The inversion proof remains an input so
computational users can keep proof debt out of their concrete data. -/
@[stacks 04WG "localized pushforward projection"]
noncomputable def projection (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)) :
    u ₚ p ⥤ D :=
  Localization.Construction.lift (sourceProjection u p) h_inverts

/-- The explicit pushforward projection is the canonical localization lifting of the source
projection. Registering this at its owner exposes the comparison isomorphism and its naturality
uniformly through `Localization.Lifting`. -/
@[stacks 04WG "localized pushforward projection lifting"]
noncomputable instance projection.lifting (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)) :
    Localization.Lifting (u.pushforwardFractions p).Q (u.pushforwardFractions p)
      (sourceProjection u p) (projection u p h_inverts) :=
  Localization.liftingConstructionLift (sourceProjection u p) h_inverts

/-- The canonical localization-lifting isomorphism for an explicitly certified pushforward
projection.  This is the projection-level counterpart of `Functor.Pushforward.map.comparisonIso`;
unit and Hom constructions should reuse this owner instead of rebuilding `Localization.Lifting.iso`.
-/
@[stacks 04WG "localized pushforward projection comparison isomorphism"]
noncomputable abbrev projection.comparisonIso (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)) :
    (u.pushforwardFractions p).Q ⋙ projection u p h_inverts ≅ sourceProjection u p :=
  Localization.Lifting.iso
    (u.pushforwardFractions p).Q (u.pushforwardFractions p)
    (sourceProjection u p) (projection u p h_inverts)

/-- The projection constructed from `h_inverts` restricts along the localization functor to the
source projection. -/
@[simp, stacks 04WG "localized pushforward projection computation"]
theorem Q.compProjection (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p)) :
    (u.pushforwardFractions p).Q ⋙ projection u p h_inverts = sourceProjection u p :=
  Localization.Construction.fac _ _

section

set_option backward.isDefEq.respectTransparency false

/-- Restrict a prelocalized object by precomposing its displayed base arrow. -/
def liftSource (u : C ⥤ D) (p : S ⥤ C)
    (x : u ₚₚ p) {V : D} (f : V ⟶ x.fst.left) : u ₚₚ p where
  fst := ⟨V, x.fst.right, f ≫ x.fst.hom⟩
  snd := x.snd
  iso := x.iso

/-- The canonical prelocalized lift keeps the original total-category object. -/
def liftHom (u : C ⥤ D) (p : S ⥤ C)
    (x : u ₚₚ p) {V : D} (f : V ⟶ x.fst.left) : liftSource u p x f ⟶ x where
  fst := { left := f, right := 𝟙 _, w := by simp [liftSource] }
  snd := 𝟙 _
  w := by
    change 𝟙 x.fst.right ≫ x.iso.hom = x.iso.hom ≫ p.map (𝟙 x.snd)
    simp

/-- Factor a prelocalized arrow through the canonical restriction. -/
def liftFactor (u : C ⥤ D) (p : S ⥤ C)
    {x z : u ₚₚ p} {V : D} (f : V ⟶ x.fst.left)
    (g : z.fst.left ⟶ V) (τ : z ⟶ x) (h : τ.fst.left = g ≫ f) :
    z ⟶ liftSource u p x f where
  fst :=
    { left := g
      right := τ.fst.right
      w := by
        change g ≫ (f ≫ x.fst.hom) = z.fst.hom ≫ u.map τ.fst.right
        rw [← Category.assoc, ← h]
        exact τ.fst.w }
  snd := τ.snd
  w := τ.w

@[simp]
theorem liftFactor_fac (u : C ⥤ D) (p : S ⥤ C)
    {x z : u ₚₚ p} {V : D} (f : V ⟶ x.fst.left)
    (g : z.fst.left ⟶ V) (τ : z ⟶ x) (h : τ.fst.left = g ≫ f) :
    liftFactor u p f g τ h ≫ liftHom u p x f = τ := by
  apply CategoricalPullback.hom_ext
  · apply Comma.hom_ext <;> simp [liftSource, liftFactor, liftHom, h]
  · simp [liftSource, liftFactor, liftHom]

/-- The base component and composite determine a factor through the canonical lift. -/
theorem liftHom_ext (u : C ⥤ D) (p : S ⥤ C)
    {x z : u ₚₚ p} {V : D} (f : V ⟶ x.fst.left)
    {α β : z ⟶ liftSource u p x f}
    (hbase : α.fst.left = β.fst.left)
    (h : α ≫ liftHom u p x f = β ≫ liftHom u p x f) : α = β := by
  apply CategoricalPullback.hom_ext
  · apply Comma.hom_ext
    · exact hbase
    · simpa [liftHom, liftSource] using congrArg (fun k => k.fst.right) h
  · simpa [liftHom, liftSource] using congrArg (fun k => k.snd) h

@[simp]
theorem projection.map_Q (u : C ⥤ D) (p : S ⥤ C)
    (hi : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p))
    {x y : u ₚₚ p} (f : x ⟶ y) :
    (projection u p hi).map ((u.pushforwardFractions p).Q.map f) = f.fst.left := by
  simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    using! Functor.congr_hom (Q.compProjection u p hi) f

/-- Cartesian cancellation survives localization, using a common refinement of two fractions. -/
theorem projection.liftHom_ext (u : C ⥤ D) (p : S ⥤ C)
    (hi : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p))
    [(u.pushforwardFractions p).HasRightCalculusOfFractions]
    {x z : u ₚₚ p} {V : D} (f : V ⟶ x.fst.left)
    {α β : (u.pushforwardFractions p).Q.obj z ⟶
      (u.pushforwardFractions p).Q.obj (liftSource u p x f)}
    (hbase : (projection u p hi).map α = (projection u p hi).map β)
    (h : α ≫ (u.pushforwardFractions p).Q.map (liftHom u p x f) =
      β ≫ (u.pushforwardFractions p).Q.map (liftHom u p x f)) : α = β := by
  let W := u.pushforwardFractions p
  let Q := W.Q
  let q := projection u p hi
  obtain ⟨a, ha⟩ := Localization.exists_rightFraction Q W α
  obtain ⟨b, hb⟩ := Localization.exists_rightFraction Q W β
  let a' : W.RightFraction z x := ⟨a.s, a.hs, a.f ≫ liftHom u p x f⟩
  let b' : W.RightFraction z x := ⟨b.s, b.hs, b.f ≫ liftHom u p x f⟩
  have h' : a'.map Q (Localization.inverts Q W) =
      b'.map Q (Localization.inverts Q W) := by
    simpa only [ha, hb, a', b', MorphismProperty.RightFraction.map, Q.map_comp,
      Category.assoc] using h
  obtain ⟨t, t₁, t₂, hs, hf, ht⟩ :=
    (MorphismProperty.RightFraction.map_eq_iff Q W a' b').mp h'
  simpa [← ha, ← hb] using (show a.map Q (Localization.inverts Q W) =
      b.map Q (Localization.inverts Q W) from by
        apply (MorphismProperty.RightFraction.map_eq_iff Q W a b).mpr
        refine ⟨t, t₁, t₂, hs, ?_, ht⟩
        apply Functor.Pushforward.liftHom_ext u p f
        · have h₁ := congrArg q.map (a.map_s_comp_map Q (Localization.inverts Q W))
          have h₂ := congrArg q.map (b.map_s_comp_map Q (Localization.inverts Q W))
          rw [q.map_comp, ← ha] at h₁
          rw [q.map_comp, ← hb] at h₂
          have h₁' : a.f.fst.left = a.s.fst.left ≫ q.map α := by
            simpa [q, Q, W] using h₁.symm
          have h₂' : b.f.fst.left = b.s.fst.left ≫ q.map β := by
            simpa [q, Q, W] using h₂.symm
          change t₁.fst.left ≫ a.f.fst.left = t₂.fst.left ≫ b.f.fst.left
          rw [h₁', h₂', hbase, ← Category.assoc, ← Category.assoc]
          exact congrArg (fun k => k ≫ q.map β)
            (congrArg (fun k => k.fst.left) hs)
        · simpa [a', b', Category.assoc] using hf)

/-- The explicit restriction arrow is strongly cartesian in the localization. -/
theorem projection.liftHom_isStronglyCartesian (u : C ⥤ D) (p : S ⥤ C)
    (hi : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p))
    [(u.pushforwardFractions p).HasRightCalculusOfFractions]
    (x : u ₚₚ p) {V : D} (f : V ⟶ x.fst.left) :
    (projection u p hi).IsStronglyCartesian f
      ((u.pushforwardFractions p).Q.map (liftHom u p x f)) := by
  let W := u.pushforwardFractions p
  let Q := W.Q
  let q := projection u p hi
  have liftBase : q.map (Q.map (liftHom u p x f)) = f := by
    simp [q, Q, W, liftHom]
  have liftLift : q.IsHomLift f (Q.map (liftHom u p x f)) :=
    IsHomLift.of_fac' q f _ rfl rfl (by simpa using liftBase)
  refine { toIsHomLift := liftLift, universal_property' := ?_ }
  intro z g τ hτ
  rcases z with ⟨⟨z⟩⟩
  change z.fst.left ⟶ V at g
  change q.IsHomLift (g ≫ f) τ at hτ
  letI := hτ
  obtain ⟨a, ha⟩ := Localization.exists_rightFraction Q W τ
  have τbase : q.map τ = g ≫ f :=
    (IsHomLift.eq_of_isHomLift q (g ≫ f) τ).symm
  have numBase := congrArg q.map (a.map_s_comp_map Q (Localization.inverts Q W))
  rw [q.map_comp, ← ha, τbase] at numBase
  have numBase' : a.f.fst.left = (a.s.fst.left ≫ g) ≫ f := by
    simpa [q, Q, W, Category.assoc] using numBase.symm
  let b : W.RightFraction z (liftSource u p x f) :=
    ⟨a.s, a.hs, liftFactor u p f (a.s.fst.left ≫ g) a.f numBase'⟩
  let ψ := b.map Q (Localization.inverts Q W)
  have ψfac : ψ ≫ Q.map (liftHom u p x f) = τ := by
    rw [ha]
    simp [ψ, b, MorphismProperty.RightFraction.map, ← Q.map_comp, Category.assoc]
  have ψbase : q.map ψ = g := by
    have hmap := congrArg q.map (b.map_s_comp_map Q (Localization.inverts Q W))
    rw [q.map_comp] at hmap
    haveI := Localization.inverts Q W a.s a.hs
    haveI : IsIso (q.map (Q.map a.s)) := inferInstance
    apply (cancel_epi (q.map (Q.map a.s))).mp
    simpa [ψ, b, q, Q, W, liftFactor] using hmap
  refine ⟨ψ, ⟨?_, ψfac⟩, ?_⟩
  · exact IsHomLift.of_fac' q g ψ rfl rfl (by simpa using ψbase)
  · intro ψ' hψ'
    letI := hψ'.1
    apply projection.liftHom_ext u p hi f
    · have ψ'base : q.map ψ' = g := by
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id]
          using! IsHomLift.fac' q g ψ'
      exact ψ'base.trans ψbase.symm
    · exact hψ'.2.trans ψfac.symm

/-- A cleavage whose objects and arrows are given by precomposition, without selecting lifts
from a fibredness theorem. -/
noncomputable def projection.cleavage (u : C ⥤ D) (p : S ⥤ C)
    (hi : (u.pushforwardFractions p).IsInvertedBy (sourceProjection u p))
    [(u.pushforwardFractions p).HasRightCalculusOfFractions] :
    (projection u p hi).Cleavage where
  lift {x} {_V} f :=
    { source := (u.pushforwardFractions p).Q.obj (liftSource u p x.as.obj f)
      hom := (u.pushforwardFractions p).Q.map (liftHom u p x.as.obj f)
      isStronglyCartesian := projection.liftHom_isStronglyCartesian u p hi x.as.obj f }

end

end Pushforward

/-- The projection from the localized pushforward to `D`, formed from an explicit inversion
choice. -/
@[stacks 04WG "chosen localized pushforward projection"]
noncomputable abbrev pushforwardProjection (u : C ⥤ D) (p : S ⥤ C)
    (h : Pushforward.ProjectionChoice u p) :
    u ₚ p ⥤ D :=
  Pushforward.projection u p h.inverts

/-- An explicitly chosen pushforward projection restricts along the localization functor to the
prelocalized source projection. -/
@[simp, stacks 04WG "chosen pushforward projection computation"]
theorem Pushforward.Q.compPushforwardProjection (u : C ⥤ D) (p : S ⥤ C)
    (h : Pushforward.ProjectionChoice u p) :
    (u.pushforwardFractions p).Q ⋙ u.pushforwardProjection p h =
      Pushforward.sourceProjection u p :=
  Pushforward.Q.compProjection u p h.inverts

end Functor

namespace Functor

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The projection induced by an explicit fraction-inversion proof is fibered under the
finite-limit hypotheses for pushforward. This is a theorem rather than a global instance because
its projection depends on the explicitly supplied proof. -/
@[stacks 04WG "localized pushforward projection fibredness"]
theorem Pushforward.projection.isFibered
    (u : C ⥤ D) (p : S ⥤ C)
    (h_inverts : (u.pushforwardFractions p).IsInvertedBy (Pushforward.sourceProjection u p))
    [p.IsFibered] [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u] :
    (Pushforward.projection u p h_inverts).IsFibered :=
  (Pushforward.projection.cleavage u p h_inverts).isFibered

/-- Lemma 8.12.6 (tag 04WG): under the finite-limit hypotheses of Lemma 8.12.5, an explicitly
chosen localized pushforward projection is fibered. The projection type retains the supplied
choice `h`, so this instance reuses that choice rather than selecting new localization data. -/
@[stacks 04WG]
instance Pushforward.projectionIsFibered
    (u : C ⥤ D) (p : S ⥤ C) [p.IsFibered]
    [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u]
    (h : Pushforward.ProjectionChoice u p) :
    (u.pushforwardProjection p h).IsFibered :=
  Pushforward.projection.isFibered u p h.inverts

end Functor

namespace FiberedCategoryOver

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace Pushforward

/-- The explicit projection choice needed to bundle a localized pushforward as a fibred
category. It records both fraction inversion and fibredness of the resulting projection. -/
@[stacks 04WG "bundled pushforward projection choice"]
structure ProjectionChoice (u : C ⥤ D) (X : FiberedCategoryOver C) : Prop where
  /-- The prelocalized projection inverts the pushforward fractions. -/
  inverts : (u.pushforwardFractions X.p).IsInvertedBy
    (Functor.Pushforward.sourceProjection u X.p)
  /-- The explicitly induced localized projection is fibered. -/
  isFibered : (Functor.Pushforward.projection u X.p inverts).IsFibered

attribute [stacks 04WG "bundled pushforward fraction inversion field"]
  FiberedCategoryOver.Pushforward.ProjectionChoice.inverts
attribute [stacks 04WG "bundled pushforward fibredness field"]
  FiberedCategoryOver.Pushforward.ProjectionChoice.isFibered

/-- Forget a bundled projection choice to its raw fraction-inversion component. -/
@[stacks 04WG "raw pushforward projection choice"]
theorem ProjectionChoice.raw {u : C ⥤ D} {X : FiberedCategoryOver C}
    (h : ProjectionChoice u X) : Functor.Pushforward.ProjectionChoice u X.p :=
  ⟨h.inverts⟩

/-- Enrich a raw pushforward projection choice with an explicitly supplied proof that the
selected projection is fibered. -/
@[stacks 04WG "bundled pushforward choice from raw data"]
theorem ProjectionChoice.ofRawWith {u : C ⥤ D} (X : FiberedCategoryOver C)
    (h : Functor.Pushforward.ProjectionChoice u X.p)
    (h_fibered : (u.pushforwardProjection X.p h).IsFibered) : ProjectionChoice u X :=
  ⟨h.inverts, h_fibered⟩

/-- Enrich a raw pushforward projection choice using the canonical fibredness theorem for the
localized projection under the finite-limit hypotheses. -/
@[stacks 04WG "canonical bundled pushforward choice from raw data"]
theorem ProjectionChoice.ofRaw {u : C ⥤ D} (X : FiberedCategoryOver C)
    [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u]
    (h : Functor.Pushforward.ProjectionChoice u X.p) : ProjectionChoice u X :=
  ProjectionChoice.ofRawWith X h (Functor.Pushforward.projection.isFibered u X.p h.inverts)

/-- The canonical bundled projection choice obtained from the raw localization choice and the
finite-limit fibredness theorem.
-/
@[stacks 04WG "canonical bundled pushforward projection choice"]
theorem ProjectionChoice.canonical (u : C ⥤ D) (X : FiberedCategoryOver C)
    [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u] :
    ProjectionChoice u X where
  inverts := Functor.Pushforward.sourceProjection.invertsFractions u X.p
  isFibered := Functor.Pushforward.projection.isFibered u X.p _

end Pushforward

/-- The bundled fibred category obtained from the localized pushforward projection supplied by an
explicit choice. -/
@[stacks 04WG "bundled pushforward fibred category"]
noncomputable abbrev pushforward (u : C ⥤ D) (X : FiberedCategoryOver C)
    (h : Pushforward.ProjectionChoice u X) :
    FiberedCategoryOver D :=
  @FiberedCategoryOver.ofFunctor _ _ _ _
    (Functor.Pushforward.projection u X.p h.inverts) h.isFibered

/-- The total category of a bundled pushforward is the localization at the pushforward
fractions. -/
@[simp, stacks 04WG "bundled pushforward total computation"]
theorem pushforward.total (u : C ⥤ D) (X : FiberedCategoryOver C)
    (h : Pushforward.ProjectionChoice u X) :
    (pushforward u X h).total = Functor.pushforward u X.p := rfl

/-- The projection of the bundled pushforward is the explicitly chosen localized pushforward
projection. -/
@[simp, stacks 04WG "bundled pushforward projection computation"]
theorem pushforward.p (u : C ⥤ D) (X : FiberedCategoryOver C)
    (h : Pushforward.ProjectionChoice u X) :
    (pushforward u X h).p = Functor.Pushforward.projection u X.p h.inverts := rfl

end FiberedCategoryOver

end CategoryTheory

-- Data audit: the projection is the actual localization lift. The cleavage's source and
-- arrow are the precomposition formulas, not witnesses selected from fibredness. Its universal
-- property is proved with a supplied right calculus; the finite-limit specialization supplies
-- that calculus by the pullback and equalizer arguments of Stacks 04WF.
