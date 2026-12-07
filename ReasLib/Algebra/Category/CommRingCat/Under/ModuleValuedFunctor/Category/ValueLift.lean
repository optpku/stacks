module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.RingTheory.SimpleRing.DivisionRing
public import Mathlib.SetTheory.Cardinal.Rat
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Category
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge

/-!
# Value universes and the size obstruction

For `A : CommRingCat.{u}`, `Under A : Type (u + 1)` and its Homs are in
`Type u`. A value `F.obj B : ModuleCat.{v} B.right` has carrier in `Type v`;
the module category has objects in `Type (max u (v + 1))` and Homs in `Type v`.
Consequently `bundled.{u,v} A` has objects in `Type (max (u + 1) (v + 1))`
and Homs in `Type (max (u + 1) v)`. These are universe levels, not assertions
that arbitrary natural-transformation Homs can be shrunk.

The large-site provider below uses site objects in `Type (u + 1)`, site Homs
in `Type u`, and coefficients and module carriers in `Type (u + 1)`.
Coinduction over all algebras has the same bound: its value at `B` is a product
indexed by `(D : Under A)` and `(B ⟶ D)`. No `Small.{u} (Under A)` is asserted.

## Set-theoretic obstruction for the original value universe

The declarations below formalize this obstruction at `A = ℚ`, `u = 0`,
culminating in `ValueLift.RationalFunctionObstruction.not_enoughInjectives`.
Thus the all-base-rings assertion `ambientEnoughInjectives` cannot hold in its
original universes. The enlarged-value provider has a different signature.

Take `A = ℚ`. For every infinite small cardinal `κ`, let `Kκ` be the rational
function field over `ℚ` on `κ` indeterminates. Inside the coefficient module
functor `O(B) = B`, put `Sκ(B) = B` if there is a `ℚ`-algebra map `Kκ → B`,
and `Sκ(B) = 0` otherwise. Composition of algebra maps makes this a subfunctor.
If `κ ≤ λ`, then `Sλ ≤ Sκ`. Since a field map into a nonzero ring is
injective and `|Kλ| = λ`, no `Kκ → Kλ` exists when `κ > λ`.
In particular, `Sκ(Kκ) = Kκ` and `Sκ⁺(Kκ) = 0`, where `κ⁺` is the successor
cardinal. Put `Tκ = Sκ / Sκ⁺`.

The formal sum `F = ⊕κ Tκ` is still small-valued: at any nonzero algebra `B`,
a nonzero summand requires `κ ≤ |B|`, and there is at most one nonzero summand,
since each `Sκ(B)` is either `0` or `B` and the family is decreasing. Thus one
can construct each value as either `B` or the zero module. On an algebra map,
the component at `κ` is the quotient-induced map; it is zero unless both
nonzero values have the same index. If a composite has that index at its two
ends, monotonicity forces the middle algebra to have that index too. This
also verifies composition without any large coproduct assumption.

There are nonzero maps `qκ : Sκ → F`, given by the quotient to `Tκ` and its
summand inclusion. For `κ < λ`, their restrictions to `Sλ` vanish. If
`j : F → I` were monic with `I` injective, extend `j qκ` along `Sκ ↪ O` to
`tκ : O → I`. For `κ < λ`, restriction to `Sλ` distinguishes `tκ` from `tλ`:
the former is zero and the latter is nonzero by monicity of `j`. But
`coefficientModuleHomEquiv` below identifies `Hom(O,I)` with the small set
`I(ℚ)`. There are not small-set-many infinite small cardinals (their successor
cardinals are unbounded), giving a contradiction. This obstructs enough
injectives for all small-valued functors on all small `ℚ`-algebras.

Stacks 06Z3 instead fixes a set of schemes in a chosen big site; see
`topologies.tex`, "The general procedure". Its `Alg_A` is restricted to
coordinate rings from that site. A site whose object index fits the module
universe, or the enlarged-value model below, supports the usual provider.
Neither is identified here with all small-valued functors on `Under A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace ModuleValuedFunctor

/-- The coefficient rings, viewed as a module-valued functor. This is the free
module-valued functor on one generator at the identity `A`-algebra. -/
def coefficientModuleFunctor (A : CommRingCat.{u}) : bundled.{u, u} A where
  obj B := ModuleCat.of B.right B.right
  map {B B'} f := ModuleCat.ofHom
    (X := ModuleCat.of B.right B.right)
    (Y := (ModuleCat.restrictScalars f.right.hom).obj (ModuleCat.of B'.right B'.right))
    { toFun := f.right.hom
      map_add' := f.right.hom.map_add
      map_smul' := f.right.hom.map_mul }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Maps from the coefficient functor are determined by one section over `A`.
In particular this Hom is `u`-small even though general natural-transformation
Homs have universe `u + 1`. Both directions are explicit. -/
def coefficientModuleHomEquiv {A : CommRingCat.{u}} (F : bundled.{u, u} A) :
    (coefficientModuleFunctor A ⟶ F) ≃ F.obj (Under.mk (𝟙 A)) where
  toFun f := f.app (Under.mk (𝟙 A)) (1 : A)
  invFun x :=
    { app B := ModuleCat.ofHom (X := ModuleCat.of B.right B.right) (Y := F.obj B)
        { toFun := fun (b : B.right) ↦ b • F.map (Under.homMk B.hom : Under.mk (𝟙 A) ⟶ B) x
          map_add' := fun b c ↦ add_smul b c _
          map_smul' := fun b c ↦ mul_smul b c _ }
      naturality {B B'} f b := by
        change F.map f (b • F.map (Under.homMk B.hom : Under.mk (𝟙 A) ⟶ B) x) =
          f.right.hom b • F.map (Under.homMk B'.hom : Under.mk (𝟙 A) ⟶ B') x
        calc
          _ = f.right.hom b • F.map f
              (F.map (Under.homMk B.hom : Under.mk (𝟙 A) ⟶ B) x) :=
            (F.map f).hom.map_smul b _
          _ = _ := by
            have h : (Under.homMk B.hom : Under.mk (𝟙 A) ⟶ B) ≫ f =
                (Under.homMk B'.hom : Under.mk (𝟙 A) ⟶ B') := by
              apply Under.UnderMorphism.ext
              exact Under.w f
            rw [← F.map_comp, h] }
  left_inv f := by
    apply hom_ext
    intro B
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change b • F.map (Under.homMk B.hom : Under.mk (𝟙 A) ⟶ B)
      (f.app (Under.mk (𝟙 A)) (1 : A)) = f.app B b
    rw [f.naturality]
    have h : (coefficientModuleFunctor A).map
        (Under.homMk B.hom : Under.mk (𝟙 A) ⟶ B) (1 : A) =
        (1 : B.right) := B.hom.hom.map_one
    rw [h]
    simpa using ((f.app B).hom.map_smul b (1 : B.right)).symm
  right_inv x := by
    change (1 : A) • F.map (Under.homMk (𝟙 A)) x = x
    have h : (Under.homMk (𝟙 A) : Under.mk (𝟙 A) ⟶ Under.mk (𝟙 A)) = 𝟙 _ := by
      apply Under.UnderMorphism.ext
      rfl
    rw [h, F.map_id, one_smul]

@[simp] theorem coefficientModuleHomEquiv_apply {A : CommRingCat.{u}}
    (F : bundled.{u, u} A) (f : coefficientModuleFunctor A ⟶ F) :
    coefficientModuleHomEquiv F f = f.app (Under.mk (𝟙 A)) (1 : A) := rfl

/-- The inverse sends a section to its scalar multiples after base change. -/
@[simp] theorem coefficientModuleHomEquiv_symm_app {A : CommRingCat.{u}}
    (F : bundled.{u, u} A) (x : F.obj (Under.mk (𝟙 A))) (B : Under A) (b : B.right) :
    ((coefficientModuleHomEquiv F).symm x).app B b =
      b • F.map (Under.homMk B.hom : Under.mk (𝟙 A) ⟶ B) x := rfl

/-- The coefficient functor has small outgoing Homs in the original value universe.
This special bound does not imply smallness of arbitrary natural transformations. -/
theorem coefficientModuleHom_small {A : CommRingCat.{u}} (F : bundled.{u, u} A) :
    Small.{u} (coefficientModuleFunctor A ⟶ F) :=
  small_of_injective (coefficientModuleHomEquiv F).injective

/-! ## Small-valued strata and the injective-presentation obstruction

A disjoint family of convex predicates on the algebra category gives a small-valued
functor, even when its index type is large. Its values are submodules of the
coefficient rings; no large direct sum or choice of an index is needed.
-/

namespace Strata

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe w

variable {A : CommRingCat.{u}} {ι : Type w}
variable (P : ι → Under A → Prop)

open Classical in
/-- The coefficient submodule supported where at least one stratum is active. -/
def support (B : Under A) : Submodule B.right B.right :=
  if ∃ i, P i B then ⊤ else ⊥

/-- Two algebras lie in the same stratum. This only records a proposition,
not a chosen index. -/
def Same (B C : Under A) : Prop := ∃ i, P i B ∧ P i C

/-- The module values remain in the ring-carrier universe, independently of
 the universe of the stratum index. -/
abbrev value (B : Under A) : ModuleCat.{u} B.right :=
  ModuleCat.of B.right (support P B)

open Classical in
/-- A map acts by its ring homomorphism within a stratum and by zero otherwise. -/
def map {B C : Under A} (f : B ⟶ C) :
    value P B ⟶ (ModuleCat.restrictScalars f.right.hom).obj (value P C) :=
  ModuleCat.ofHom
    (X := value P B)
    (Y := (ModuleCat.restrictScalars f.right.hom).obj (value P C))
    { toFun := fun x ↦ if h : Same P B C then
        ⟨f.right.hom x.1, by
          obtain ⟨i, _, hi⟩ := h
          simp [support, show ∃ j, P j C from ⟨i, hi⟩]⟩ else 0
      map_add' := by
        intro x y
        apply Subtype.ext
        by_cases h : Same P B C
        · simp only [dif_pos h]
          exact f.right.hom.map_add x.1 y.1
        · simp [h]
      map_smul' := by
        intro r x
        apply Subtype.ext
        by_cases h : Same P B C
        · simp only [dif_pos h]
          exact f.right.hom.map_mul r x.1
        · simp [h] }

open Classical in
@[simp] theorem map_coe {B C : Under A} (f : B ⟶ C) (x : value P B) :
    (map P f x : support P C).val =
      if Same P B C then f.right.hom x.1 else 0 := by
  by_cases h : Same P B C <;> simp [map, h]

/-- Same-stratum transitions compose because the strata are disjoint. -/
theorem same_trans
    (unique : ∀ (i j : ι) (B : Under A), P i B → P j B → i = j)
    {B C D : Under A} (hBC : Same P B C) (hCD : Same P C D) :
    Same P B D := by
  obtain ⟨i, hiB, hiC⟩ := hBC
  obtain ⟨j, hjC, hjD⟩ := hCD
  obtain rfl := unique i j C hiC hjC
  exact ⟨i, hiB, hjD⟩

/-- If a composite stays in a stratum, each of its factors does too. -/
theorem same_factors
    (convex : ∀ (i : ι) {B C D : Under A}, (B ⟶ C) → (C ⟶ D) →
      P i B → P i D → P i C) {B C D : Under A} (f : B ⟶ C) (g : C ⟶ D)
    (hBD : Same P B D) : Same P B C ∧ Same P C D := by
  obtain ⟨i, hiB, hiD⟩ := hBD
  have hiC := convex i f g hiB hiD
  exact ⟨⟨i, hiB, hiC⟩, ⟨i, hiC, hiD⟩⟩

/-- Explicit small-valued realization of a disjoint family of convex strata.
The index is used only in propositions; values are submodules of `B`, not
large coproducts. -/
def functor
    (unique : ∀ (i j : ι) (B : Under A), P i B → P j B → i = j)
    (convex : ∀ (i : ι) {B C D : Under A}, (B ⟶ C) → (C ⟶ D) →
      P i B → P i D → P i C) : bundled.{u, u} A where
  obj := value P
  map := map P
  map_id B x := by
    classical
    apply Subtype.ext
    rw [map_coe P (𝟙 B) x]
    by_cases h : ∃ i, P i B
    · have hh : Same P B B := by obtain ⟨i, hi⟩ := h; exact ⟨i, hi, hi⟩
      rw [if_pos hh]
      rfl
    · have hx : (x : B.right) = 0 := by
        simpa [value, support, h] using x.2
      have hh : ¬ Same P B B := fun ⟨i, hi, _⟩ ↦ h ⟨i, hi⟩
      simp only [if_neg hh, hx]
  map_comp {B C D} f g x := by
    classical
    apply Subtype.ext
    rw [map_coe P (f ≫ g) x, map_coe P g (map P f x), map_coe P f x]
    by_cases h : Same P B D
    · have hs := same_factors P convex f g h
      simp only [if_pos h, if_pos hs.1, if_pos hs.2]
      rfl
    · by_cases h₁ : Same P B C
      · have h₂ : ¬ Same P C D := fun hh ↦ h (same_trans P unique h₁ hh)
        simp only [if_neg h, if_pos h₁, if_neg h₂]
      · simp only [if_neg h, if_neg h₁]
        split_ifs <;> simp

variable
  (unique : ∀ (i j : ι) (B : Under A), P i B → P j B → i = j)
  (convex : ∀ (i : ι) {B C D : Under A}, (B ⟶ C) → (C ⟶ D) →
    P i B → P i D → P i C)

/-- Object computation for the small-valued stratum functor. -/
@[simp] theorem functor_obj (B : Under A) :
    (functor P unique convex).obj B = value P B := rfl

open Classical in
/-- Map computation exposes the actual ring map or zero, without selecting a label. -/
@[simp] theorem functor_map_coe {B C : Under A} (f : B ⟶ C) (x : value P B) :
    ((functor P unique convex).map f x : support P C).val =
      if Same P B C then f.right.hom x.1 else 0 := map_coe P f x

/-- A difference of two cosieves is convex. Applied to existence of maps from
`Kκ` and `Kκ⁺`, this is the composition argument needed by the obstruction. -/
theorem difference_convex (Q R : ι → Under A → Prop)
    (hQ : ∀ (i : ι) {B C : Under A}, (B ⟶ C) → Q i B → Q i C)
    (hR : ∀ (i : ι) {B C : Under A}, (B ⟶ C) → R i B → R i C)
    (i : ι) {B C D : Under A} (f : B ⟶ C) (g : C ⟶ D)
    (hB : Q i B ∧ ¬ R i B) (hD : Q i D ∧ ¬ R i D) : Q i C ∧ ¬ R i C :=
  ⟨hQ i f hB.1, fun h ↦ hD.2 (hR i g h)⟩

/-- Strata defined by existence of a map from `K i`, but no map from `L i`.
For the set-theoretic obstruction these are the two successive function fields. -/
def algebraJump (K L : ι → Under A) (i : ι) (B : Under A) : Prop :=
  Nonempty (K i ⟶ B) ∧ ¬ Nonempty (L i ⟶ B)

/-- Jump predicates are convex by composition of algebra maps. -/
theorem algebraJump_convex (K L : ι → Under A)
    (i : ι) {B C D : Under A} (f : B ⟶ C) (g : C ⟶ D)
    (hB : algebraJump K L i B) (hD : algebraJump K L i D) : algebraJump K L i C := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a⟩ := hB.1
    exact ⟨a ≫ f⟩
  · rintro ⟨a⟩
    exact hD.2 ⟨a ≫ g⟩

/-- Ordered successive source algebras make the jump predicates disjoint.
No field or cardinality assumption is needed for this part. -/
theorem algebraJump_unique [LinearOrder ι] (K L : ι → Under A)
    (cross : ∀ i j, i < j → Nonempty (L i ⟶ K j))
    (i j : ι) (B : Under A) (hi : algebraJump K L i B)
    (hj : algebraJump K L j B) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨a⟩ := cross i j hij
    obtain ⟨b⟩ := hj.1
    exact False.elim (hi.2 ⟨a ≫ b⟩)
  · exact hij
  · obtain ⟨a⟩ := cross j i hij
    obtain ⟨b⟩ := hi.1
    exact False.elim (hj.2 ⟨a ≫ b⟩)

/-- The explicit small-valued functor associated to successive source algebras.
Even a large family `K,L` gives values in `Type u`; the cross-map hypothesis
is used for functor laws, never to select objects or transition maps. -/
def algebraJumpFunctor [LinearOrder ι] (K L : ι → Under A)
    (cross : ∀ i j, i < j → Nonempty (L i ⟶ K j)) : bundled.{u, u} A :=
  functor (algebraJump K L) (algebraJump_unique K L cross) (algebraJump_convex K L)

/-- The jump at `K i` is nonempty when `L i` has no map back to `K i`. -/
theorem algebraJump_self (K L : ι → Under A) (i : ι)
    (gap : ¬ Nonempty (L i ⟶ K i)) : algebraJump K L i (K i) :=
  ⟨⟨𝟙 (K i)⟩, gap⟩

/-- At a strict jump the explicit value is the whole coefficient ring. -/
theorem algebraJump_support_self (K L : ι → Under A) (i : ι)
    (gap : ¬ Nonempty (L i ⟶ K i)) : support (algebraJump K L) (K i) = ⊤ := by
  simp only [support, if_pos (show ∃ j, algebraJump K L j (K i) from
    ⟨i, algebraJump_self K L i gap⟩)]

end Strata

/-- A family of maps into `F` that can be distinguished on common subobjects of
`O` has a small index whenever `F` has an injective presentation `p` and
`Hom(O,p.J)` is small. All existence hypotheses are explicit; this theorem does
not construct an injective object from an unproved existence statement. -/
theorem small_index_of_injectivePresentation {A : CommRingCat.{u}} {ι : Type v}
    {O F : bundled.{u, u} A} (p : InjectivePresentation F)
    (homSmall : Small.{u} (O ⟶ p.J))
    (S : ι → bundled.{u, u} A) (s : ∀ i, S i ⟶ O) (q : ∀ i, S i ⟶ F)
    [∀ i, Mono (s i)]
    (separate : ∀ i j, i ≠ j → ∃ (T : bundled.{u, u} A)
      (a : T ⟶ S i) (b : T ⟶ S j), a ≫ s i = b ≫ s j ∧ a ≫ q i ≠ b ≫ q j) :
    Small.{u} ι := by
  classical
  let t (i : ι) : O ⟶ p.J := Injective.factorThru (q i ≫ p.f) (s i)
  have ht (i : ι) : s i ≫ t i = q i ≫ p.f := Injective.comp_factorThru _ _
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hne
    obtain ⟨T, a, b, hab, hneq⟩ := separate i j hne
    apply hneq
    apply (cancel_mono p.f).1
    calc
      (a ≫ q i) ≫ p.f = a ≫ s i ≫ t i := by rw [ht i, Category.assoc]
      _ = b ≫ s j ≫ t j := by rw [← Category.assoc, hab, hij, Category.assoc]
      _ = (b ≫ q j) ≫ p.f := by rw [ht j, Category.assoc]
  letI := homSmall
  exact small_of_injective hinj

/-- The explicit coefficient-Hom equivalence turns a nonsmall separated family
into an obstruction to an injective presentation in the original value universe. -/
theorem no_injectivePresentation_of_nonsmall_family {A : CommRingCat.{u}} {ι : Type v}
    (large : ¬ Small.{u} ι) (F : bundled.{u, u} A)
    (S : ι → bundled.{u, u} A) (s : ∀ i, S i ⟶ coefficientModuleFunctor A)
    (q : ∀ i, S i ⟶ F) [∀ i, Mono (s i)]
    (separate : ∀ i j, i ≠ j → ∃ (T : bundled.{u, u} A)
      (a : T ⟶ S i) (b : T ⟶ S j), a ≫ s i = b ≫ s j ∧ a ≫ q i ≠ b ≫ q j) :
    ¬ Nonempty (InjectivePresentation F) := by
  rintro ⟨p⟩
  exact large (small_index_of_injectivePresentation p (coefficientModuleHom_small p.J) S s q separate)

/-- The same separated family rules out enough injectives; no universe-lowering
instance or equivalence with a smaller site is involved. -/
theorem not_enoughInjectives_of_nonsmall_family {A : CommRingCat.{u}} {ι : Type v}
    (large : ¬ Small.{u} ι) (F : bundled.{u, u} A)
    (S : ι → bundled.{u, u} A) (s : ∀ i, S i ⟶ coefficientModuleFunctor A)
    (q : ∀ i, S i ⟶ F) [∀ i, Mono (s i)]
    (separate : ∀ i j, i ≠ j → ∃ (T : bundled.{u, u} A)
      (a : T ⟶ S i) (b : T ⟶ S j), a ≫ s i = b ≫ s j ∧ a ≫ q i ≠ b ≫ q j) :
    ¬ EnoughInjectives (bundled.{u, u} A) := by
  intro h
  exact no_injectivePresentation_of_nonsmall_family large F S s q separate (h.presentation F)

/-- The component of the value lift over an `A`-algebra `B`. -/
def valueLiftObj {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    (B : Under A) : ModuleCat.{u + 1} B.right :=
  (ModuleCat.uliftFunctor.{u + 1, u} B.right).obj (F.obj B)

/-- The lifted transition map, with the scalar restriction comparison made explicit. -/
def valueLiftMap {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    {B B' : Under A} (f : B ⟶ B') :
    valueLiftObj F B ⟶
      (ModuleCat.restrictScalars f.right.hom).obj (valueLiftObj F B') :=
  ModuleCat.ofHom
    (X := valueLiftObj F B)
    (Y := (ModuleCat.restrictScalars f.right.hom).obj (valueLiftObj F B'))
    { toFun := fun x ↦ ULift.up (F.map f x.down)
      map_add' := by
        intro x y
        apply ULift.ext
        change F.map f (x.down + y.down) = F.map f x.down + F.map f y.down
        rw [(F.map f).hom.map_add]
      map_smul' := by
        intro r x
        apply ULift.ext
        change F.map f (r • x.down) = r • F.map f x.down
        rw [(F.map f).hom.map_smul] }

/-- Identity transition for the explicit value lift. -/
theorem valueLift_map_id {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    (B : Under A) (x : valueLiftObj F B) :
    valueLiftMap F (𝟙 B) x = x := by
  change ULift.up (F.map (𝟙 B) x.down) = x
  rw [F.map_id]
  cases x
  rfl

/-- Composite transition for the explicit value lift. -/
theorem valueLift_map_comp {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    {B B' B'' : Under A} (f : B ⟶ B') (g : B' ⟶ B'') (x : valueLiftObj F B) :
    valueLiftMap F (f ≫ g) x = valueLiftMap F g (valueLiftMap F f x) := by
  change ULift.up (F.map (f ≫ g) x.down) =
    ULift.up (F.map g (F.map f x.down))
  rw [F.map_comp]
  rfl

/-- One-way lift of module values from the exact scheme universe to the next universe.

This preserves the indexing category and all transition maps.  It is intentionally not
an equivalence of module-valued-functor categories: its codomain has a larger value
universe and no inverse is supplied. -/
def valueLift {A : CommRingCat.{u}} :
    ModuleValuedFunctor.{u, u} A → ModuleValuedFunctor.{u, u + 1} A := fun F =>
  { obj := valueLiftObj F
    map := valueLiftMap F
    map_id := valueLift_map_id F
    map_comp := valueLift_map_comp F }

@[simp] theorem valueLift_obj {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    (B : Under A) : (valueLift F).obj B = valueLiftObj F B := rfl

@[simp] theorem valueLift_map {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    {B B' : Under A} (f : B ⟶ B') : (valueLift F).map f = valueLiftMap F f := rfl

namespace ValueLift

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The original coordinate rings, before forgetting commutativity. The index remains
the opposite of all `u`-universe `A`-algebras, with objects in `Type (u + 1)`. -/
def coordinatePresheaf (A : CommRingCat.{u}) : (Under A)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  (opOpEquivalence (Under A)).functor ⋙ Under.forget A

/-- Lift the coefficient rings to the universe containing the algebra-object index. -/
def coefficients (A : CommRingCat.{u}) : (Under A)ᵒᵖᵒᵖ ⥤ RingCat.{u + 1} where
  obj X := RingCat.of (ULift.{u + 1} ((coordinatePresheaf A).obj X))
  map f := RingCat.ofHom ((coordinatePresheaf A).map f).hom.ulift
  map_id X := by ext x; rfl
  map_comp f g := by ext x; rfl

@[simp] theorem coefficients_map_up (A : CommRingCat.{u}) {B D : Under A}
    (f : B ⟶ D) (r : B.right) :
    (coefficients A).map f.op.op (ULift.up r) = ULift.up (f.right.hom r) := rfl

/-- Change the coefficient representation along `ULift.down`, keeping the actual
module values and transition functions. This construction does not lower module universes. -/
def coefficientTransportObj {A : CommRingCat.{u}} (F : bundled.{u, v} A) :
    PresheafOfModules.{v} (coefficients A) where
  obj X := (ModuleCat.restrictScalars
    (ULift.ringEquiv : (coefficients A).obj X ≃+* X.unop.unop.right).toRingHom).obj
      (F.obj X.unop.unop)
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((coefficients A).map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : (coefficients A).obj Y ≃+* Y.unop.unop.right).toRingHom).obj
          (F.obj Y.unop.unop)))
    { toFun := F.map f.unop.unop
      map_add' := (F.map f.unop.unop).hom.map_add
      map_smul' := fun r x ↦ (F.map f.unop.unop).hom.map_smul r.down x }
  map_id X := by ext x; exact F.map_id X.unop.unop x
  map_comp f g := by ext x; exact F.map_comp f.unop.unop g.unop.unop x

/-- Coefficient transport on linear natural transformations, without changing sections. -/
def coefficientTransportFunctor (A : CommRingCat.{u}) :
    bundled.{u, v} A ⥤ PresheafOfModules.{v} (coefficients A) where
  obj := coefficientTransportObj
  map f :=
    { app X := (ModuleCat.restrictScalars
        (ULift.ringEquiv : (coefficients A).obj X ≃+* X.unop.unop.right).toRingHom).map
          (f.app X.unop.unop)
      naturality g := by ext x; exact (f.naturality g.unop.unop x).symm }
  map_id F := by ext X x; rfl
  map_comp f g := by ext X x; rfl

@[simp] theorem coefficientTransport_map_app (A : CommRingCat.{u})
    {F G : bundled.{u, v} A} (f : F ⟶ G) (B : Under A) (x : F.obj B) :
    ((coefficientTransportFunctor A).map f).app (op (op B)) x = f.app B x := rfl

/-- The existing explicit value lift, with its pointwise action on morphisms. -/
def sectionFunctor (A : CommRingCat.{u}) : bundled.{u, u} A ⥤ bundled.{u, u + 1} A where
  obj := valueLift
  map f :=
    { app B := (ModuleCat.uliftFunctor.{u + 1, u} B.right).map (f.app B)
      naturality g x := by
        apply ULift.ext
        exact f.naturality g x.down }
  map_id F := by apply hom_ext; intro B; ext x; rfl
  map_comp f g := by apply hom_ext; intro B; ext x; rfl

/-- The proved large-site provider applies with site-object universe `u + 1`,
Hom universe `u`, and both coefficient and module-value universes `u + 1`.
This is not an enough-injectives assertion for `bundled.{u, u} A`. -/
theorem enoughInjectives (A : CommRingCat.{u}) :
    EnoughInjectives (PresheafOfModules.{u + 1} (coefficients A)) :=
  PresheafOfModules.LargeSite.enoughInjectives (coefficients A)

/-- The one-way lift of the original model into the supported large-site model.
Section lifting uses `ULift.up`, and coefficient transport acts through `ULift.down`.
No inverse lowering the module-value universe is supplied. -/
def toLargePresheaf (A : CommRingCat.{u}) :
    bundled.{u, u} A ⥤ PresheafOfModules.{u + 1} (coefficients A) :=
  sectionFunctor A ⋙ coefficientTransportFunctor A

@[simp] theorem toLargePresheaf_obj_map_up (A : CommRingCat.{u}) (F : bundled.{u, u} A)
    {B D : Under A} (f : B ⟶ D) (x : F.obj B) :
    ((toLargePresheaf A).obj F).map f.op.op (ULift.up x) = ULift.up (F.map f x) := rfl

@[simp] theorem toLargePresheaf_map_app_up (A : CommRingCat.{u})
    {F G : bundled.{u, u} A} (f : F ⟶ G) (B : Under A) (x : F.obj B) :
    ((toLargePresheaf A).map f).app (op (op B)) (ULift.up x) =
      ULift.up (f.app B x) := rfl

/-! ## A concrete cardinal-indexed test family

The declarations in this section make the obstruction family explicit. The
cardinality, field-theoretic facts, naturality, and separation are proved below.
No object or morphism is chosen from an unproved existence proposition.
-/

namespace RationalFunctionObstruction

/-- The index of all infinite cardinals in the ambient universe. -/
abbrev InfiniteCardinal := {κ : Cardinal // Cardinal.aleph0 ≤ κ}

instance : LinearOrder InfiniteCardinal := inferInstance

/-- Rational functions in a family of indeterminates. -/
def rationalFunctionRing (X : Type) : Type := FractionRing (MvPolynomial X ℚ)

instance (X : Type) : Field (rationalFunctionRing X) := by
  dsimp [rationalFunctionRing]
  infer_instance

/-- The corresponding `ℚ`-algebra as an object of `Under ℚ`. -/
def rationalFunctionUnder (X : Type) : Under (CommRingCat.of ℚ) :=
  Under.mk (CommRingCat.ofHom (algebraMap ℚ (FractionRing (MvPolynomial X ℚ))))

/-- The source field associated with an infinite cardinal. -/
def K (κ : InfiniteCardinal) : Under (CommRingCat.of ℚ) :=
  rationalFunctionUnder κ.1.out

/-- The successor-cardinal source field. -/
def Kplus (κ : InfiniteCardinal) : Under (CommRingCat.of ℚ) :=
  rationalFunctionUnder (Order.succ κ.1).out

/-! The maps between the rational-function fields are obtained by the explicit
renaming of polynomial variables, followed by localization.  This keeps the
embedding data visible and avoids choosing a field homomorphism from a bare
existence proposition. -/

noncomputable def renameFractionRingMap {X Y : Type} (e : X ↪ Y) :
    FractionRing (MvPolynomial X ℚ) →+* FractionRing (MvPolynomial Y ℚ) :=
  IsLocalization.map (R := MvPolynomial X ℚ)
    (M := nonZeroDivisors (MvPolynomial X ℚ))
    (S := FractionRing (MvPolynomial X ℚ))
    (P := MvPolynomial Y ℚ)
    (T := nonZeroDivisors (MvPolynomial Y ℚ))
    (Q := FractionRing (MvPolynomial Y ℚ))
    (MvPolynomial.rename e).toRingHom (by
      intro x hx
      change (MvPolynomial.rename e).toRingHom x ∈
        nonZeroDivisors (MvPolynomial Y ℚ)
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun hzero ↦
        mem_nonZeroDivisors_iff_ne_zero.mp hx
          ((MvPolynomial.rename_injective _ e.injective) (by simpa using hzero))))

noncomputable def rationalFunctionMap {X Y : Type} (e : X ↪ Y) :
    rationalFunctionUnder X ⟶ rationalFunctionUnder Y :=
  Under.homMk (CommRingCat.ofHom (renameFractionRingMap e)) (by
    apply CommRingCat.hom_ext
    ext r
    change renameFractionRingMap e
        (algebraMap ℚ (FractionRing (MvPolynomial X ℚ)) r) =
      algebraMap ℚ (FractionRing (MvPolynomial Y ℚ)) r
    simp [renameFractionRingMap, IsLocalization.map_eq])

/- The following statements are the precise size and order obligations for the
   rational-function construction.  They are propositions, and are deliberately
   exposed rather than hidden in a data definition. -/

theorem rationalFunctionRing_mk (κ : InfiniteCardinal) :
    Cardinal.mk (rationalFunctionRing κ.1.out) = κ.1 := by
  letI : Nonempty κ.1.out :=
    Cardinal.nonempty_out (by
      exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos κ.2))
  change Cardinal.mk (FractionRing (MvPolynomial κ.1.out ℚ)) = κ.1
  rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max]
  rw [Cardinal.mkRat, Cardinal.mk_out]
  rw [max_eq_right κ.2, max_eq_left κ.2]

theorem rationalFunctionRing_plus_mk (κ : InfiniteCardinal) :
    Cardinal.mk (rationalFunctionRing (Order.succ κ.1).out) = Order.succ κ.1 := by
  letI : Nonempty (Order.succ κ.1).out :=
    Cardinal.nonempty_out (by
      exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos
        (le_trans κ.2 (Order.le_succ _))))
  change Cardinal.mk (FractionRing (MvPolynomial (Order.succ κ.1).out ℚ)) =
    Order.succ κ.1
  rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max]
  rw [Cardinal.mkRat, Cardinal.mk_out]
  rw [max_eq_right (le_trans κ.2 (Order.le_succ _)),
    max_eq_left (le_trans κ.2 (Order.le_succ _))]

theorem rationalFunctionRing_orderEmbedding (i j : InfiniteCardinal) (h : i ≤ j) :
    Nonempty (K i ⟶ K j) := by
  rcases (Cardinal.out_embedding (c := i.1) (c' := j.1)).mp h with ⟨e⟩
  exact ⟨rationalFunctionMap e⟩

theorem rationalFunctionRing_successor_no_map (κ : InfiniteCardinal) :
    ¬ Nonempty (Kplus κ ⟶ K κ) := by
  rintro ⟨f⟩
  letI : IsSimpleRing (Kplus κ).right := by
    change IsSimpleRing (FractionRing (MvPolynomial (Order.succ κ.1).out ℚ))
    infer_instance
  letI : Nontrivial (K κ).right := by
    change Nontrivial (FractionRing (MvPolynomial κ.1.out ℚ))
    infer_instance
  have hinj : Function.Injective f.right.hom := RingHom.injective _
  have hcard : Cardinal.mk (rationalFunctionRing (Order.succ κ.1).out) ≤
      Cardinal.mk (rationalFunctionRing κ.1.out) :=
    Cardinal.mk_le_of_injective hinj
  rw [rationalFunctionRing_plus_mk, rationalFunctionRing_mk] at hcard
  exact (not_le_of_gt (Order.lt_succ κ.1)) hcard

theorem rationalFunctionRing_cross (i j : InfiniteCardinal) (h : i < j) :
    Nonempty (Kplus i ⟶ K j) := by
  have hs : Order.succ i.1 ≤ j.1 := Order.succ_le_of_lt h
  rcases (Cardinal.out_embedding (c := Order.succ i.1) (c' := j.1)).mp hs with ⟨e⟩
  exact ⟨rationalFunctionMap e⟩

/-! The jump functor is parameterized by the cross-map proposition; the
proved field-theoretic proposition above supplies the concrete instantiation. -/

def jumpFunctor
    (cross : ∀ i j : InfiniteCardinal, i < j → Nonempty (Kplus i ⟶ K j)) :
    bundled.{0, 0} (CommRingCat.of ℚ) :=
  Strata.algebraJumpFunctor K Kplus cross

/-! A single cosieve `Sκ`.  Its values are submodules of the coefficient ring,
so this is an honest small-valued object even though the family of indices is
not small. -/

def principalPredicate (κ : InfiniteCardinal) (B : Under (CommRingCat.of ℚ)) : Prop :=
  Nonempty (K κ ⟶ B)

def principalFunctor (κ : InfiniteCardinal) : bundled.{0, 0} (CommRingCat.of ℚ) :=
  Strata.functor (fun (_ : Unit) B => principalPredicate κ B)
    (fun i j B _ _ => Subsingleton.elim _ _)
    (fun _ B C D f g hB _ => by
      obtain ⟨a⟩ := hB
      exact ⟨a ≫ f⟩)

def principalToCoefficientApp (κ : InfiniteCardinal) (B : Under (CommRingCat.of ℚ)) :
    (principalFunctor κ).obj B ⟶ (coefficientModuleFunctor (CommRingCat.of ℚ)).obj B :=
  ModuleCat.ofHom
    { toFun := fun x => x.1
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }

theorem principalToCoefficient_naturality (κ : InfiniteCardinal)
    {B C : Under (CommRingCat.of ℚ)} (f : B ⟶ C) (x : (principalFunctor κ).obj B) :
    (coefficientModuleFunctor (CommRingCat.of ℚ)).map f
        (principalToCoefficientApp κ B x) =
      principalToCoefficientApp κ C ((principalFunctor κ).map f x) := by
  change f.right.hom x.1 = ((principalFunctor κ).map f x).1
  change f.right.hom x.1 = ((Strata.functor (fun (_ : Unit) B => principalPredicate κ B)
    (fun i j B _ _ => Subsingleton.elim _ _)
    (fun _ B C D f g hB _ => by
      obtain ⟨a⟩ := hB
      exact ⟨a ≫ f⟩)).map f x).1
  rw [Strata.functor_map_coe]
  by_cases hB : principalPredicate κ B
  · have hC : principalPredicate κ C := by
      obtain ⟨a⟩ := hB
      exact ⟨a ≫ f⟩
    simp [Strata.Same, hB, hC]
  · have hx : (x.1 : B.right) = 0 := by
      simpa [principalFunctor, Strata.value, Strata.support, hB] using x.2
    simp [Strata.Same, hB, hx]

def principalToCoefficient (κ : InfiniteCardinal) :
    principalFunctor κ ⟶ coefficientModuleFunctor (CommRingCat.of ℚ) where
  app := principalToCoefficientApp κ
  naturality := by
    intro B C f
    exact principalToCoefficient_naturality κ f

theorem principalToCoefficient_mono (κ : InfiniteCardinal) :
    Mono (principalToCoefficient κ) := by
  constructor
  intro Z g h w
  apply hom_ext
  intro B
  letI : Mono (principalToCoefficientApp κ B) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y hxy
    apply Subtype.ext
    change x.1 = y.1 at hxy
    exact hxy
  apply (cancel_mono (principalToCoefficientApp κ B)).1
  exact congrArg (fun k => k.app B) w

/-! The canonical quotient from `Sκ` to the jump summand.  The component is
the identity on the support when the jump is active and zero otherwise. -/

open Classical in
def principalToJumpApp
    (cross : ∀ i j : InfiniteCardinal, i < j → Nonempty (Kplus i ⟶ K j))
    (κ : InfiniteCardinal) (B : Under (CommRingCat.of ℚ)) :
    (principalFunctor κ).obj B ⟶ (jumpFunctor cross).obj B :=
  ModuleCat.ofHom
    (X := (principalFunctor κ).obj B)
    (Y := (jumpFunctor cross).obj B)
    { toFun := fun x => if h : Strata.algebraJump K Kplus κ B then
          ⟨x.1, by
            have he : ∃ i, Strata.algebraJump K Kplus i B := ⟨κ, h⟩
            simp [Strata.support, he]⟩ else 0
      map_add' := by
        intro x y
        by_cases h : Strata.algebraJump K Kplus κ B
        · apply Subtype.ext
          simp only [dif_pos h]
          rfl
        · simp [h]
      map_smul' := by
        intro r x
        by_cases h : Strata.algebraJump K Kplus κ B
        · apply Subtype.ext
          simp only [dif_pos h]
          rfl
        · simp [h] }

open Classical in
@[simp] theorem principalToJumpApp_coe
    (cross : ∀ i j : InfiniteCardinal, i < j → Nonempty (Kplus i ⟶ K j))
    (κ : InfiniteCardinal) (B : Under (CommRingCat.of ℚ))
    (x : (principalFunctor κ).obj B) :
    (principalToJumpApp cross κ B x).val =
      if Strata.algebraJump K Kplus κ B then x.val else 0 := by
  by_cases h : Strata.algebraJump K Kplus κ B <;> simp [principalToJumpApp, h]

theorem principalToJump_naturality
    (cross : ∀ i j : InfiniteCardinal, i < j → Nonempty (Kplus i ⟶ K j))
    (κ : InfiniteCardinal) {B C : Under (CommRingCat.of ℚ)} (f : B ⟶ C)
    (x : (principalFunctor κ).obj B) :
    (jumpFunctor cross).map f (principalToJumpApp cross κ B x) =
      principalToJumpApp cross κ C ((principalFunctor κ).map f x) := by
  classical
  apply Subtype.ext
  change (Strata.map (Strata.algebraJump K Kplus) f
      (principalToJumpApp cross κ B x)).val = _
  rw [Strata.map_coe, principalToJumpApp_coe, principalToJumpApp_coe]
  have hmap : ((principalFunctor κ).map f x).val = f.right.hom x.val :=
    (principalToCoefficient_naturality κ f x).symm
  rw [hmap]
  by_cases hB : Strata.algebraJump K Kplus κ B
  · by_cases hC : Strata.algebraJump K Kplus κ C
    · have hs : Strata.Same (Strata.algebraJump K Kplus) B C := ⟨κ, hB, hC⟩
      simp [hB, hC, hs]
    · have hs : ¬ Strata.Same (Strata.algebraJump K Kplus) B C := by
        rintro ⟨i, hiB, hiC⟩
        obtain rfl := Strata.algebraJump_unique K Kplus cross i κ B hiB hB
        exact hC hiC
      simp [hC, hs]
  · by_cases hC : Strata.algebraJump K Kplus κ C
    · have hn : ¬ principalPredicate κ B := by
        intro hp
        apply hB
        exact ⟨hp, fun ⟨a⟩ ↦ hC.2 ⟨a ≫ f⟩⟩
      have hx : x.val = 0 := by
        simpa [principalFunctor, Strata.value, Strata.support, hn] using x.2
      simp [hB, hC, hx]
    · simp [hB, hC]


def principalToJump
    (cross : ∀ i j : InfiniteCardinal, i < j → Nonempty (Kplus i ⟶ K j))
    (κ : InfiniteCardinal) :
    principalFunctor κ ⟶ jumpFunctor cross where
  app := principalToJumpApp cross κ
  naturality := by
    intro B C f
    exact principalToJump_naturality cross κ f

/-- The canonical inclusion of nested principal cosieves, acting identically
on the coefficient submodules. Only membership proofs use the field embedding. -/
def principalRestriction (i j : InfiniteCardinal) (h : i ≤ j) :
    principalFunctor j ⟶ principalFunctor i where
  app B := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.val, by
        classical
        by_cases hj : principalPredicate j B
        · have hi : principalPredicate i B := by
            obtain ⟨a⟩ := rationalFunctionRing_orderEmbedding i j h
            obtain ⟨b⟩ := hj
            exact ⟨a ≫ b⟩
          simp [Strata.support, hi]
        · have hx : x.val = 0 := by
            simpa [principalFunctor, Strata.value, Strata.support, hj] using x.2
          rw [hx]
          exact Submodule.zero_mem _⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  naturality {B C} f x := by
    apply Subtype.ext
    exact (principalToCoefficient_naturality i f _).symm.trans
      (principalToCoefficient_naturality j f x)

/-- Restriction does not change the underlying coefficient. -/
@[simp] theorem principalRestriction_coe (i j : InfiniteCardinal) (h : i ≤ j)
    (B : Under (CommRingCat.of ℚ)) (x : (principalFunctor j).obj B) :
    ((principalRestriction i j h).app B x).val = x.val := rfl

/-- The larger principal cosieve separates the two quotient maps: at `K j`,
the `i`-jump vanishes while the `j`-jump sends the unit to the unit. -/
theorem principal_separate_of_lt
    (cross : ∀ i j : InfiniteCardinal, i < j → Nonempty (Kplus i ⟶ K j))
    (i j : InfiniteCardinal) (h : i < j) :
    ∃ (T : bundled.{0, 0} (CommRingCat.of ℚ))
      (a : T ⟶ principalFunctor i) (b : T ⟶ principalFunctor j),
      a ≫ principalToCoefficient i = b ≫ principalToCoefficient j ∧
        a ≫ principalToJump cross i ≠ b ≫ principalToJump cross j := by
  refine ⟨principalFunctor j, principalRestriction i j (le_of_lt h), 𝟙 _, ?_, ?_⟩
  · apply hom_ext
    intro B
    rfl
  · intro heq
    let x : (principalFunctor j).obj (K j) :=
      ⟨1, by
        have hj : principalPredicate j (K j) := ⟨𝟙 _⟩
        simp [Strata.support, hj]⟩
    have he := congrArg
      (fun (k : principalFunctor j ⟶ jumpFunctor cross) ↦ (k.app (K j) x).val) heq
    change (principalToJumpApp cross i (K j)
        ((principalRestriction i j (le_of_lt h)).app (K j) x)).val =
      (principalToJumpApp cross j (K j) x).val at he
    have hi : ¬ Strata.algebraJump K Kplus i (K j) := fun hh ↦ hh.2 (cross i j h)
    have hj : Strata.algebraJump K Kplus j (K j) :=
      Strata.algebraJump_self K Kplus j (rationalFunctionRing_successor_no_map j)
    classical
    rw [principalToJumpApp_coe, principalToJumpApp_coe, if_neg hi, if_pos hj] at he
    letI : Nontrivial (K j).right := by
      change Nontrivial (FractionRing (MvPolynomial j.1.out ℚ))
      infer_instance
    exact (zero_ne_one : (0 : (K j).right) ≠ 1) he

/-- Canonical restrictions distinguish any two principal quotient maps. -/
theorem principal_separate
    (cross : ∀ i j : InfiniteCardinal, i < j → Nonempty (Kplus i ⟶ K j)) :
    ∀ i j : InfiniteCardinal, i ≠ j →
      ∃ (T : bundled.{0, 0} (CommRingCat.of ℚ))
        (a : T ⟶ principalFunctor i) (b : T ⟶ principalFunctor j),
        a ≫ principalToCoefficient i = b ≫ principalToCoefficient j ∧
          a ≫ principalToJump cross i ≠ b ≫ principalToJump cross j := by
  intro i j h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact principal_separate_of_lt cross i j hij
  · obtain ⟨T, a, b, heq, hne⟩ := principal_separate_of_lt cross j i hji
    exact ⟨T, b, a, heq.symm, Ne.symm hne⟩

/-- Infinite small cardinals form a genuinely nonsmall index: a small family
would have a cardinal upper bound, contradicted by its successor. -/
theorem infiniteCardinal_not_small : ¬ Small.{u} InfiniteCardinal.{u} := by
  intro h
  have hb : BddAbove {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ} :=
    Cardinal.bddAbove_iff_small.mpr h
  obtain ⟨c, hc⟩ := hb
  have hlarge : Order.succ (max c Cardinal.aleph0) ≤ c :=
    hc (show Cardinal.aleph0 ≤ Order.succ (max c Cardinal.aleph0) from
      le_trans (le_max_right _ _) (Order.le_succ _))
  exact (not_le_of_gt (Order.lt_succ (max c Cardinal.aleph0)))
    (le_trans hlarge (le_max_left _ _))

/-- The explicit small-valued jump functor has no injective presentation in
its original value universe. This is a counterexample, not a synthesis failure. -/
theorem jumpFunctor_no_injectivePresentation :
    ¬ Nonempty (InjectivePresentation (jumpFunctor rationalFunctionRing_cross)) := by
  letI (i : InfiniteCardinal) : Mono (principalToCoefficient i) :=
    principalToCoefficient_mono i
  exact no_injectivePresentation_of_nonsmall_family infiniteCardinal_not_small
    (jumpFunctor rationalFunctionRing_cross) principalFunctor principalToCoefficient
    (principalToJump rationalFunctionRing_cross) (principal_separate rationalFunctionRing_cross)

/-- All small-valued functors on all small rational algebras do not have enough
injectives. Increasing the value universe or restricting the site is essential. -/
theorem not_enoughInjectives :
    ¬ EnoughInjectives (bundled.{0, 0} (CommRingCat.of ℚ)) := by
  intro h
  exact jumpFunctor_no_injectivePresentation
    (h.presentation (jumpFunctor rationalFunctionRing_cross))

end RationalFunctionObstruction

end ValueLift

end ModuleValuedFunctor
