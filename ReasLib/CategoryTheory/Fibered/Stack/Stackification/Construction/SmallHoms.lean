module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import Mathlib.Logic.Small.Basic

/-!
# Small codes for morphisms of descent objects

An actual small covering family and actual small local Hom codes give an
injection from completion morphisms into a small product. Smallness is derived
from that specified injection, with no existence-based size placeholder.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uF vF w

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- A concrete small family refining a supplied actual covering sieve. -/
structure SmallRefinement {U : C} (R : J.Cover U) where
  Index : Type w
  object : Index → C
  arrow : ∀ i, object i ⟶ U
  member : ∀ i, R (arrow i)
  covering : Sieve.ofArrows object arrow ∈ J U

variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

set_option backward.isDefEq.respectTransparency false in
/-- Completion morphisms are detected by their actual restrictions to a covering
family. The witnesses of local quotient equality are bound to one common cover;
no inverse or fullness witness for the completion is used. -/
theorem hom_ext_of_cover {ι : Type w} {U : C} {a b : Object J F U}
    (V : ι → C) (f : ∀ i, V i ⟶ U) (hcover : Sieve.ofArrows V f ∈ J U)
    (φ ψ : a ⟶ b)
    (h : ∀ i, (pullbackFunctor J F (f i)).map φ = (pullbackFunctor J F (f i)).map ψ) :
    φ = ψ := by
  classical
  revert h
  refine _root_.Quotient.inductionOn₂ φ ψ ?_
  intro φ ψ h
  have hi (i : ι) : RawHom.Equivalent J F (pullbackRawHom J F (f i) φ)
      (pullbackRawHom J F (f i) ψ) := _root_.Quotient.exact (h i)
  choose Ri li ri ei using hi
  let T : J.Cover U := ⟨Sieve.generate
    (Presieve.bindOfArrows V f (fun i ↦ (Ri i : Sieve (V i)).arrows)),
      J.bindOfArrows hcover (fun i ↦ by simpa using (Ri i).2)⟩
  have hleft : T ≤ φ.cover := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W g ⟨i, g, hg⟩
    exact li i g hg
  have hright : T ≤ ψ.cover := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W g ⟨i, g, hg⟩
    exact ri i g hg
  apply _root_.Quotient.sound
  refine ⟨T, hleft, hright, ?_⟩
  apply Pseudofunctor.DescentData.hom_ext
  rintro ⟨W, g, hg⟩
  obtain ⟨Z, k, l, hl, hkl⟩ := hg
  cases hl with
  | mk i l hl =>
    have hk := (Ri i : Sieve (V i)).downward_closed hl k
    have heq := congrArg (fun δ ↦ δ.hom (⟨W, k ≫ l, hk⟩ : (Ri i).Arrow)) (ei i)
    rw [← Category.assoc] at hkl
    subst g
    let P : {t : W ⟶ U // φ.cover t ∧ ψ.cover t} → Prop := fun t ↦
      φ.arrow.hom ⟨W, t.1, t.2.1⟩ = ψ.arrow.hom ⟨W, t.1, t.2.2⟩
    let t₁ : {t : W ⟶ U // φ.cover t ∧ ψ.cover t} :=
      ⟨(k ≫ l) ≫ f i, li i (k ≫ l) hk, ri i (k ≫ l) hk⟩
    let t₂ : {t : W ⟶ U // φ.cover t ∧ ψ.cover t} :=
      ⟨k ≫ l ≫ f i, (Category.assoc k l (f i)) ▸ t₁.2.1,
        (Category.assoc k l (f i)) ▸ t₁.2.2⟩
    have ht : t₁ = t₂ := Subtype.ext (Category.assoc k l (f i))
    have heq' : P t₁ := heq
    exact (show P t₂ from ht ▸ heq')

/-- Restrict an actual completion morphism and compare its local endpoints
to the original local models stored by the two descent objects. -/
def localHom {U : C} {a b : Object J F U} (φ : a ⟶ b)
    {V : C} (f : V ⟶ U) (ha : a.cover f) (hb : b.cover f) :
    (unitFunctor J F V).obj (a.datum.obj ⟨V, f, ha⟩) ⟶
      (unitFunctor J F V).obj (b.datum.obj ⟨V, f, hb⟩) :=
  (localComparisonIso J F a ⟨V, f, ha⟩).hom ≫
    (pullbackFunctor J F f).map φ ≫ (localComparisonIso J F b ⟨V, f, hb⟩).inv

/-- The original supplied prestack's actual descent preimage recovers the local Hom. -/
def localHomPreimage (hF : F.IsPrestack J) {U : C} {a b : Object J F U}
    (φ : a ⟶ b) {V : C} (f : V ⟶ U) (ha : a.cover f) (hb : b.cover f) :
    a.datum.obj ⟨V, f, ha⟩ ⟶ b.datum.obj ⟨V, f, hb⟩ :=
  unitPreimage J F hF (localHom J F φ f ha hb)

/-- The actual small local code product on the specified original covering family. -/
def HomCode {U : C} (a b : Object J F U) (R : SmallRefinement.{u, v, w} J (a.cover ⊓ b.cover))
    [∀ i, Small.{w} (a.datum.obj ⟨R.object i, R.arrow i, (R.member i).1⟩ ⟶
      b.datum.obj ⟨R.object i, R.arrow i, (R.member i).2⟩)] : Type w :=
  ∀ i : R.Index, Shrink.{w} (a.datum.obj ⟨R.object i, R.arrow i, (R.member i).1⟩ ⟶
    b.datum.obj ⟨R.object i, R.arrow i, (R.member i).2⟩)

/-- Encode an actual morphism using actual original local preimages and the
supplied actual local Hom shrink equivalences. -/
def encodeHom (hF : F.IsPrestack J) {U : C} {a b : Object J F U}
    (R : SmallRefinement.{u, v, w} J (a.cover ⊓ b.cover))
    [∀ i, Small.{w} (a.datum.obj ⟨R.object i, R.arrow i, (R.member i).1⟩ ⟶
      b.datum.obj ⟨R.object i, R.arrow i, (R.member i).2⟩)] (φ : a ⟶ b) :
    HomCode J F a b R :=
  fun i ↦ (equivShrink _) (localHomPreimage J F hF φ (R.arrow i)
    (R.member i).1 (R.member i).2)

set_option backward.isDefEq.respectTransparency false in
/-- Equality of original local preimages on an actual covering family detects
the original completion morphism. The supplied prestack hypothesis is retained. -/
theorem encodeHom_injective (hF : F.IsPrestack J) {U : C} {a b : Object J F U}
    (R : SmallRefinement.{u, v, w} J (a.cover ⊓ b.cover))
    [∀ i, Small.{w} (a.datum.obj ⟨R.object i, R.arrow i, (R.member i).1⟩ ⟶
      b.datum.obj ⟨R.object i, R.arrow i, (R.member i).2⟩)] :
    Function.Injective (encodeHom J F hF R) := by
  intro φ ψ h
  apply hom_ext_of_cover J F R.object R.arrow R.covering φ ψ
  intro i
  have hi : localHomPreimage J F hF φ (R.arrow i) (R.member i).1 (R.member i).2 =
      localHomPreimage J F hF ψ (R.arrow i) (R.member i).1 (R.member i).2 :=
    (equivShrink _).injective (congrFun h i)
  have hi' := congrArg ((unitFunctor J F (R.object i)).map) hi
  simp only [localHomPreimage, unitPreimage_map_preimage] at hi'
  dsimp only [localHom] at hi'
  simpa only [cancel_epi, cancel_mono] using hi'

/-- Completion Hom smallness is witnessed by the specified injection into
the concrete small product, rather than an admitted size assertion. -/
theorem homSmall (hF : F.IsPrestack J) {U : C} (a b : Object J F U)
    (R : SmallRefinement.{u, v, w} J (a.cover ⊓ b.cover))
    [∀ i, Small.{w} (a.datum.obj ⟨R.object i, R.arrow i, (R.member i).1⟩ ⟶
      b.datum.obj ⟨R.object i, R.arrow i, (R.member i).2⟩)] : Small.{w} (a ⟶ b) :=
  small_of_injective (encodeHom_injective J F hF R)

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion
