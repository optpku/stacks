module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Complex.SmallSubcomplex
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Approximation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Complex.Cardinal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.ChaoticClosure
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability.Bounded
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability.SmallSet
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cardinal-bounded sources for quasi-coherent derived modules

This file specializes the cardinal-bounded Brown criterion to the canonical quasi-coherent
subcategory of derived modules on a category with the chaotic topology.
-/

@[expose] public section

noncomputable section

-- Local instance justification (defeq pin): the cardinal function uses the actual
-- ring-sheaf presentation of the existing standard derived localization.
attribute [local instance] RingedSite.Hom.RingPresentation.moduleHasDerivedCategory

open CategoryTheory Limits Opposite
open SheafOfModules.RingedSite

universe u v w s

namespace CategoryTheory.ModulesOnCategory.Chaotic

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

/-- The least section-cardinality of a complex representing a canonically quasi-coherent
derived module. -/
@[stacks 0GYZ "size of a quasi-coherent derived module"]
def objectCardinal (K : QC 𝒪) : Cardinal.{max (max u v) w} :=
  SheafOfModules.CochainComplex.derivedObjectCardinal
    (ringSheaf (⊥ : GrothendieckTopology C) 𝒪) K.obj

/-- Canonically quasi-coherent derived modules of section-cardinality at most `kappa`. -/
@[stacks 0GYZ "cardinal-bounded quasi-coherent objects"]
def boundedObjects (kappa : Cardinal.{max (max u v) w}) : Set (QC 𝒪) :=
  BrownRepresentability.Bounded.objects (objectCardinal 𝒪) kappa

/-- Every nonzero canonically quasi-coherent derived module receives a nonzero morphism from a
bounded one. -/
def BoundedObjectsDetectNonzero (kappa : Cardinal.{max (max u v) w}) : Prop :=
  BrownRepresentability.Bounded.DetectsNonzeroObjects (objectCardinal 𝒪) kappa

/-- Maps from bounded quasi-coherent objects into countable coproducts factor through
countable coproducts of bounded quasi-coherent objects. -/
def BoundedObjectsFactorCountableCoproducts
    (kappa : Cardinal.{max (max u v) w}) : Prop :=
  BrownRepresentability.Bounded.FactorsThroughCountableCoproducts
    (objectCardinal 𝒪) kappa

/-- The explicit cardinal of Lemma 21.43.8 (0GYZ): `ℵ₀ + |Arrows(C)| + |∐_U 𝒪(U)|`.

It dominates the three cardinals listed in the source proof: the sizes
`|∐_V j_{U!}𝒪_U(V)|`, the cardinals `max(|𝒪(V)|, |𝒪(U)|, ℵ₀)` of More on Algebra,
`lemma-enlarge`, for all `U ⟶ V`, and the cardinal
`max(ℵ₀, |𝒪(U)|, |Arrows(C)|)` of the subcomplex-generation lemma used by
`lemma-qis-small`. -/
@[stacks 0GYZ "explicit cardinal"]
def sizeBound : Cardinal.{max (max u v) w} :=
  Cardinal.aleph0 + Cardinal.lift.{max (max u v) w} (Cardinal.mk (Σ U V : C, U ⟶ V)) +
    Cardinal.lift.{max (max u v) w} (Cardinal.mk (Σ U : C, 𝒪.val.obj (op U)))

/-- The specified bound is infinite. -/
theorem aleph0_le_sizeBound : Cardinal.aleph0 ≤ sizeBound 𝒪 :=
  (self_le_add_right _ _).trans (self_le_add_right _ _)

/-- The specified bound controls the arrows of the site. -/
theorem arrowsCardinal_le_sizeBound :
    Cardinal.lift.{max (max u v) w} (Cardinal.mk (Σ U V : C, U ⟶ V)) ≤ sizeBound 𝒪 :=
  (self_le_add_left _ _).trans (self_le_add_right _ _)

/-- Objects inject into arrows by their identity morphisms. -/
theorem objectsCardinal_le_sizeBound :
    Cardinal.lift.{max (max u v) w} (Cardinal.mk C) ≤ sizeBound 𝒪 := by
  apply le_trans _ (arrowsCardinal_le_sizeBound 𝒪)
  exact Cardinal.lift_mk_le.{max (max u v) w, u, max u v}.mpr
    ⟨⟨fun U : C ↦ (⟨U, U, 𝟙 U⟩ : Σ U V : C, U ⟶ V),
      fun _ _ h ↦ congrArg Sigma.fst h⟩⟩

/-- Each ring of coefficients is bounded by the specified bound. -/
theorem coefficientsCardinal_le_sizeBound (U : C) :
    Cardinal.mk (𝒪.val.obj (op U)) ≤ sizeBound 𝒪 := by
  have h : Cardinal.mk (𝒪.val.obj (op U)) ≤
      Cardinal.mk (Σ V : C, 𝒪.val.obj (op V)) :=
    Cardinal.mk_le_of_injective
      (Function.Embedding.sigmaMk (β := fun V : C ↦ 𝒪.val.obj (op V)) U).injective
  exact h.trans (by simpa only [Cardinal.lift_id] using
    (show Cardinal.lift.{max (max u v) w}
      (Cardinal.mk (Σ V : C, 𝒪.val.obj (op V))) ≤ sizeBound 𝒪 from self_le_add_left _ _))

/-- The specified bound dominates every single-arrow approximation bound, in the
universe used by `DerivedExtension.ApproximationAt`. -/
theorem mapCardinal_le_lift_sizeBound {U V : C} (f : U ⟶ V) :
    ModuleCat.DerivedExtension.mapCardinal ((𝒪.val.map f.op).hom) ≤
      Cardinal.lift.{max (max u v) w + 1, max (max u v) w} (sizeBound 𝒪) := by
  apply max_le
  · exact Cardinal.lift_le.mpr (coefficientsCardinal_le_sizeBound 𝒪 V)
  · apply max_le
    · exact Cardinal.lift_le.mpr (coefficientsCardinal_le_sizeBound 𝒪 U)
    · exact Cardinal.lift_le.mpr (aleph0_le_sizeBound 𝒪)

/-- Finite linear combinations give a cardinal bound for a span. This uses a surjection
from lists of coefficient-generator pairs, with no selection of a small carrier. -/
private theorem span_cardinal_le {R M : Type s} [Ring R]
    [AddCommGroup M] [Module R M] (A : Set M)
    (κ : Cardinal.{s}) (hω : Cardinal.aleph0 ≤ κ)
    (hR : Cardinal.mk R ≤ κ) (hA : Cardinal.mk A ≤ κ) :
    Cardinal.mk (_root_.Submodule.span R A) ≤ κ := by
  let eval : List (R × A) → M := fun l ↦ (l.map (fun a ↦ a.1 • a.2.val)).sum
  have heval : ∀ l, eval l ∈ _root_.Submodule.span R A := by
    intro l
    induction l with
    | nil => exact (_root_.Submodule.span R A).zero_mem
    | cons a l ih =>
      exact (_root_.Submodule.span R A).add_mem
        ((_root_.Submodule.span R A).smul_mem a.1 (_root_.Submodule.subset_span a.2.property)) ih
  let f : List (R × A) → _root_.Submodule.span R A := fun l ↦ ⟨eval l, heval l⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    suffices ∃ l, eval l = x by
      obtain ⟨l, hl⟩ := this
      exact ⟨l, Subtype.ext hl⟩
    induction hx using _root_.Submodule.span_induction with
    | mem x hx => exact ⟨[(1, ⟨x, hx⟩)], by simp [eval]⟩
    | zero => exact ⟨[], rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨m, rfl⟩ := hy
      exact ⟨l ++ m, by simp [eval]⟩
    | smul r x _ hx =>
      obtain ⟨l, rfl⟩ := hx
      have hlist : ∀ l : List (R × A),
          eval (l.map (fun a ↦ (r * a.1, a.2))) = r • eval l := by
        intro l
        induction l with
        | nil => simp [eval]
        | cons a l ih =>
          simpa [eval, smul_add, mul_smul] using congrArg (r • a.1 • a.2.val + ·) ih
      exact ⟨l.map (fun a ↦ (r * a.1, a.2)), hlist l⟩
  calc
    _ ≤ Cardinal.mk (List (R × A)) := Cardinal.mk_le_of_surjective hf
    _ ≤ max Cardinal.aleph0 (Cardinal.mk (R × A)) := Cardinal.mk_list_le_max _
    _ ≤ κ := max_le hω (by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hω] using
        mul_le_mul' hR hA)

section Generated

open PresheafOfModules.Cochain

variable (F : _root_.CochainComplex
  (SheafOfModules.{max (max u v) w} (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)) ℤ)

/-- Forget the sheaf condition while keeping all sections and differentials. -/
abbrev underlyingComplex : PresheafOfModules.Cochain
    (ringSheaf (⊥ : GrothendieckTopology C) 𝒪).obj :=
  ((SheafOfModules.forget _).mapHomologicalComplex (ComplexShape.up ℤ)).obj F

variable (Ω : SectionFamily (underlyingComplex 𝒪 F))

/-- The index of restricted seeds and their differentials has the prescribed bound. -/
theorem generatorIndex_cardinal_le_sizeBound
    (hΩ : Ω.cardinal ≤ sizeBound 𝒪) (i : ℤ) (U : C) :
    Cardinal.mk (GeneratorIndex Ω i U) ≤ sizeBound 𝒪 := by
  let T := (Σ V W : C, V ⟶ W) × (Σ j : ℤ, Σ V : C, Ω j V)
  let f : GeneratorIndex Ω i U → T ⊕ T
    | .inl ⟨V, g, x⟩ => .inl (⟨U, V, g⟩, ⟨i, V, x⟩)
    | .inr ⟨j, V, g, x⟩ => .inr (⟨U, V, g⟩, ⟨j, V, x⟩)
  have hf : Function.Injective f := by
    intro a b h
    cases a with
    | inl a =>
      rcases a with ⟨V, g, x⟩
      cases b with
      | inl b =>
        rcases b with ⟨W, k, y⟩
        cases h
        rfl
      | inr b => cases h
    | inr a =>
      rcases a with ⟨j, V, g, x⟩
      cases b with
      | inl b => cases h
      | inr b =>
        rcases b with ⟨k, W, q, y⟩
        cases h
        rfl
  have hseed : Cardinal.lift.{max u v}
      (Cardinal.mk (Σ j : ℤ, Σ V : C, Ω j V)) =
        Cardinal.mk (Σ j : ℤ, Σ V : C, Ω j V) := Cardinal.lift_id'.{max u v, w} _
  have hT : Cardinal.mk T ≤ sizeBound 𝒪 := by
    simpa only [T, Cardinal.mk_prod, Cardinal.lift_id,
      SectionFamily.cardinal, hseed] using
      (mul_le_mul' (arrowsCardinal_le_sizeBound 𝒪) hΩ).trans_eq
        (Cardinal.mul_eq_self (aleph0_le_sizeBound 𝒪))
  calc
    _ ≤ Cardinal.mk (T ⊕ T) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.mk T + Cardinal.mk T := by simp only [Cardinal.mk_sum, Cardinal.lift_id]
    _ ≤ sizeBound 𝒪 + sizeBound 𝒪 := add_le_add hT hT
    _ = sizeBound 𝒪 := Cardinal.add_eq_self (aleph0_le_sizeBound 𝒪)

/-- The actual submodule generated by prescribed sections has the specified bound. -/
theorem generatedSubmodule_cardinal_le_sizeBound
    (hΩ : Ω.cardinal ≤ sizeBound 𝒪) (i : ℤ) (U : C) :
    Cardinal.mk (generatedSubmodule Ω i U) ≤ sizeBound 𝒪 := by
  apply span_cardinal_le _ _ (aleph0_le_sizeBound 𝒪)
    (coefficientsCardinal_le_sizeBound 𝒪 U)
  exact Cardinal.mk_range_le.trans (generatorIndex_cardinal_le_sizeBound 𝒪 F Ω hΩ i U)

/-- A concrete presheaf subcomplex is a complex of sheaves for the chaotic topology.
The sections are the original submodules, without shrinking or choosing representatives. -/
def sectionSubcomplexToSheaf
    (S : SectionSubcomplex (underlyingComplex 𝒪 F)) :
    _root_.CochainComplex
      (SheafOfModules.{max (max u v) w} (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)) ℤ where
  X i := ⟨S.toCochain.X i, Presheaf.isSheaf_bot _⟩
  d i j := ⟨S.toCochain.d i j⟩
  shape i j h := by
    apply SheafOfModules.hom_ext
    exact S.toCochain.shape i j h
  d_comp_d' i j k _ _ := by
    apply SheafOfModules.hom_ext
    exact S.toCochain.d_comp_d i j k

/-- The inclusion of the concrete sheaf subcomplex. -/
def sectionSubcomplexSheafι
    (S : SectionSubcomplex (underlyingComplex 𝒪 F)) :
    sectionSubcomplexToSheaf 𝒪 F S ⟶ F where
  f i := ⟨S.ι.f i⟩
  comm' i j _ := by
    apply SheafOfModules.hom_ext
    exact S.ι.comm i j

@[simp] theorem sectionSubcomplexSheafι_apply
    (S : SectionSubcomplex (underlyingComplex 𝒪 F)) (i : ℤ) (U : C) (x : S.obj i U) :
    ((sectionSubcomplexSheafι 𝒪 F S).f i).val.app (op U) x = x.val := rfl

instance sectionSubcomplexSheafι_mono
    (S : SectionSubcomplex (underlyingComplex 𝒪 F)) :
    Mono (sectionSubcomplexSheafι 𝒪 F S) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  apply (SheafOfModules.forget _).mono_of_mono_map
  exact inferInstanceAs (Mono (S.ι.f i))

/-- A termwise specified bound gives a bound on all sections together, since the bound
also controls the set of objects and the countably many cochain degrees. -/
theorem sectionSubcomplexToSheaf_cardinal_le_sizeBound
    (S : SectionSubcomplex (underlyingComplex 𝒪 F))
    (hS : ∀ i U, Cardinal.mk (S.obj i U) ≤ sizeBound 𝒪) :
    SheafOfModules.CochainComplex.representativeSectionsCardinal
      (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)
      (sectionSubcomplexToSheaf 𝒪 F S) ≤ sizeBound 𝒪 := by
  have hU (i : ℤ) : Cardinal.mk (Σ U : C, S.obj i U) ≤ sizeBound 𝒪 := by
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : C ↦ sizeBound 𝒪) :=
        Cardinal.sum_le_sum _ _ (hS i)
      _ = Cardinal.lift.{max (max u v) w} (Cardinal.mk C) * sizeBound 𝒪 := by
        rw [Cardinal.sum_const, Cardinal.lift_id'.{u, max v w}]
      _ ≤ sizeBound 𝒪 * sizeBound 𝒪 :=
        mul_le_mul_right' (objectsCardinal_le_sizeBound 𝒪) _
      _ = sizeBound 𝒪 := Cardinal.mul_eq_self (aleph0_le_sizeBound 𝒪)
  change Cardinal.lift.{max (max u v) w}
    (Cardinal.mk (Σ i : ℤ, Σ U : C, S.obj i U)) ≤ sizeBound 𝒪
  rw [Cardinal.lift_id, Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : ℤ ↦ sizeBound 𝒪) := Cardinal.sum_le_sum _ _ hU
    _ = Cardinal.aleph0 * sizeBound 𝒪 := by
      simp only [Cardinal.sum_const, Cardinal.mk_int, Cardinal.lift_aleph0,
        Cardinal.lift_id'.{0, max (max u v) w}]
      rfl
    _ ≤ sizeBound 𝒪 * sizeBound 𝒪 :=
      mul_le_mul_right' (aleph0_le_sizeBound 𝒪) _
    _ = sizeBound 𝒪 := Cardinal.mul_eq_self (aleph0_le_sizeBound 𝒪)

/-- The complex of sheaves generated by the prescribed sections. -/
def generatedSheafComplex := sectionSubcomplexToSheaf 𝒪 F (generatedSections Ω)

/-- The specified inclusion of the generated sheaf complex. -/
def generatedSheafι : generatedSheafComplex 𝒪 F Ω ⟶ F :=
  sectionSubcomplexSheafι 𝒪 F (generatedSections Ω)

/-- Every seed is in the actual objectwise image of the generated sheaf complex. -/
theorem seed_mem_generatedSheaf (i : ℤ) (U : C)
    {x : (F.X i).val.obj (op U)} (hx : x ∈ Ω i U) :
    x ∈ Set.range (((generatedSheafι 𝒪 F Ω).f i).val.app (op U)) :=
  ⟨⟨x, seed_mem_generated Ω i U hx⟩, rfl⟩

/-- Generation preserves the specified bound on the cardinal of all sections, not only
smallness in the coefficient universe. -/
theorem generatedSheafComplex_cardinal_le_sizeBound
    (hΩ : Ω.cardinal ≤ sizeBound 𝒪) :
    SheafOfModules.CochainComplex.representativeSectionsCardinal
      (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)
      (generatedSheafComplex 𝒪 F Ω) ≤ sizeBound 𝒪 :=
  sectionSubcomplexToSheaf_cardinal_le_sizeBound 𝒪 F _
    (generatedSubmodule_cardinal_le_sizeBound 𝒪 F Ω hΩ)

/-- The generated subcomplex is the least concrete subcomplex containing all seeds. -/
theorem generatedSubmodule_le_of_contains
    (S : SectionSubcomplex (underlyingComplex 𝒪 F))
    (hS : ∀ i U, Ω i U ⊆ S.obj i U) (i : ℤ) (U : C) :
    generatedSubmodule Ω i U ≤ S.obj i U := by
  apply _root_.Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  cases g with
  | inl g =>
    rcases g with ⟨V, f, x⟩
    exact S.restriction f (hS i V x.property)
  | inr g =>
    rcases g with ⟨j, V, f, x⟩
    exact S.differential j i U (S.restriction f (hS j V x.property))

/-- A single prescribed section, remembering its degree and object. -/
def singletonSections (i : ℤ) (U : C) (x : (F.X i).val.obj (op U)) :
    SectionFamily (underlyingComplex 𝒪 F) :=
  fun j V ↦ {y | (⟨j, V, y⟩ : Σ k : ℤ, Σ W : C, (F.X k).val.obj (op W)) = ⟨i, U, x⟩}

/-- A single seed has total cardinal at most one, even when there are many site objects. -/
theorem singletonSections_cardinal_le (i : ℤ) (U : C)
    (x : (F.X i).val.obj (op U)) : (singletonSections 𝒪 F i U x).cardinal ≤ 1 := by
  let Ω := singletonSections 𝒪 F i U x
  let T := Σ j : ℤ, Σ V : C, Ω j V
  let f : T → (Σ j : ℤ, Σ V : C, (F.X j).val.obj (op V)) :=
    fun a ↦ ⟨a.1, a.2.1, a.2.2.val⟩
  have hf : Function.Injective f := by
    rintro ⟨j, V, y, hy⟩ ⟨k, W, z, hz⟩ h
    cases h
    rfl
  have hT : Subsingleton T := ⟨fun a b ↦ hf (a.2.2.property.trans b.2.2.property.symm)⟩
  simpa only [SectionFamily.cardinal, Cardinal.lift_id] using
    (Cardinal.le_one_iff_subsingleton.mpr hT)

/-- The generated complex containing a single section satisfies the fixed bound. A closed
section stays closed because its inclusion is a chain map; no cohomology representative is
selected to define this complex. -/
theorem singleton_generatedSheafComplex_cardinal_le_sizeBound (i : ℤ) (U : C)
    (x : (F.X i).val.obj (op U)) :
    SheafOfModules.CochainComplex.representativeSectionsCardinal
      (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)
      (generatedSheafComplex 𝒪 F (singletonSections 𝒪 F i U x)) ≤ sizeBound 𝒪 := by
  apply generatedSheafComplex_cardinal_le_sizeBound
  exact (singletonSections_cardinal_le 𝒪 F i U x).trans
    (Cardinal.one_le_aleph0.trans (aleph0_le_sizeBound 𝒪))

/-- The actual lift of the seed to its generated complex. -/
def singletonGeneratedSection (i : ℤ) (U : C) (x : (F.X i).val.obj (op U)) :
    ((generatedSheafComplex 𝒪 F (singletonSections 𝒪 F i U x)).X i).val.obj (op U) :=
  ⟨x, seed_mem_generated _ i U rfl⟩

@[simp] theorem singletonGeneratedSection_ι (i : ℤ) (U : C)
    (x : (F.X i).val.obj (op U)) :
    (((generatedSheafι 𝒪 F (singletonSections 𝒪 F i U x)).f i).val.app (op U))
      (singletonGeneratedSection 𝒪 F i U x) = x := rfl

/-- A closed seed is closed in the specified bounded subcomplex. -/
theorem singletonGeneratedSection_closed (i : ℤ) (U : C)
    (x : (F.X i).val.obj (op U)) (hx : (F.d i (i + 1)).val.app (op U) x = 0) :
    (((generatedSheafComplex 𝒪 F (singletonSections 𝒪 F i U x)).d i (i + 1)).val.app
      (op U)) (singletonGeneratedSection 𝒪 F i U x) = 0 :=
  Subtype.ext hx

/-- A closed section representing a nonzero cohomology class cannot become a boundary in
its generated subcomplex: applying the inclusion would make it a boundary in `F`. -/
theorem singletonGeneratedSection_not_boundary (i : ℤ) (U : C)
    (x : (F.X i).val.obj (op U))
    (hx : ¬ ∃ y : (F.X (i - 1)).val.obj (op U),
      (F.d (i - 1) i).val.app (op U) y = x) :
    ¬ ∃ y : ((generatedSheafComplex 𝒪 F (singletonSections 𝒪 F i U x)).X
        (i - 1)).val.obj (op U),
      (((generatedSheafComplex 𝒪 F (singletonSections 𝒪 F i U x)).d (i - 1) i).val.app
        (op U)) y = singletonGeneratedSection 𝒪 F i U x := by
  rintro ⟨y, hy⟩
  exact hx ⟨y.val, congrArg Subtype.val hy⟩

end Generated

/-- Lemma 21.43.8 (0GYZ) (1) at the explicit cardinal: every nonzero object of `QC 𝒪`
receives a nonzero morphism from an object of size at most `sizeBound 𝒪`. -/
@[stacks 0GYZ "(1)"]
theorem sizeBound_detectNonzero : BoundedObjectsDetectNonzero 𝒪 (sizeBound 𝒪) := sorry

/-- Lemma 21.43.8 (0GYZ) (2) at the explicit cardinal: maps from objects of size at most
`sizeBound 𝒪` into countable coproducts factor through countable coproducts of such
objects. -/
@[stacks 0GYZ "(2)"]
theorem sizeBound_factorCountableCoproducts :
    BoundedObjectsFactorCountableCoproducts 𝒪 (sizeBound 𝒪) := sorry

/-- Lemma 21.43.8 (0GYZ): one cardinal simultaneously supplies nonzero bounded sources for
all nonzero objects of `QC 𝒪` and bounded componentwise factorizations of maps into countable
coproducts.  The witness is the explicit cardinal `sizeBound 𝒪`. -/
@[stacks 0GYZ]
theorem exists_cardinal_for_small_sources :
    ∃ kappa : Cardinal.{max (max u v) w},
      BoundedObjectsDetectNonzero 𝒪 kappa ∧
        BoundedObjectsFactorCountableCoproducts 𝒪 kappa :=
  ⟨sizeBound 𝒪, sizeBound_detectNonzero 𝒪, sizeBound_factorCountableCoproducts 𝒪⟩

/-- The two boundedness clauses identify `boundedObjects 𝒪 kappa` as a
Brown-representability set. -/
theorem boundedObjects_isSet
    {kappa : Cardinal.{max (max u v) w}}
    (hdetect : BoundedObjectsDetectNonzero 𝒪 kappa)
    (hfactor : BoundedObjectsFactorCountableCoproducts 𝒪 kappa) :
    BrownRepresentability.IsSet (boundedObjects 𝒪 kappa) :=
  BrownRepresentability.Bounded.isSet (objectCardinal 𝒪) kappa hdetect hfactor

/-- Raw data of a cochain complex of `𝒪`-modules on the chaotic site whose sections in degree
`i` over `U` form a subset `carrier i U` of a fixed type `X`.  Every field is either data of
the complex (sections, module structures, restrictions, differentials) or one of its laws.
Since `X` and `C` are small, so is the type of all such data; this is how the representatives
of cardinal-bounded objects form a set. -/
structure SectionComplexData (X : Type (max (max u v) w)) where
  /-- The sections in degree `i` over `U`, as a subset of `X`. -/
  carrier : ℤ → C → Set X
  /-- The additive group structure on the sections. -/
  addCommGroup (i : ℤ) (U : C) : AddCommGroup (carrier i U)
  /-- The `𝒪(U)`-module structure on the sections over `U`. -/
  module (i : ℤ) (U : C) :
    letI := addCommGroup i U
    Module ((ringSheaf (⊥ : GrothendieckTopology C) 𝒪).val.obj (op U)) (carrier i U)
  /-- Restriction of sections along `f : U ⟶ V`. -/
  restrict (i : ℤ) {U V : C} (f : U ⟶ V) :
    letI := addCommGroup i V
    letI := addCommGroup i U
    carrier i V →+ carrier i U
  restrict_id (i : ℤ) (U : C) (x : carrier i U) : restrict i (𝟙 U) x = x
  restrict_comp (i : ℤ) {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (x : carrier i W) :
    restrict i (f ≫ g) x = restrict i f (restrict i g x)
  restrict_smul (i : ℤ) {U V : C} (f : U ⟶ V)
      (r : (ringSheaf (⊥ : GrothendieckTopology C) 𝒪).val.obj (op V)) (x : carrier i V) :
    letI := addCommGroup i V
    letI := addCommGroup i U
    letI := module i V
    letI := module i U
    restrict i f (r • x) = (ringSheaf (⊥ : GrothendieckTopology C) 𝒪).val.map f.op r •
      restrict i f x
  /-- The differential in degree `i` over `U`. -/
  diff (i : ℤ) (U : C) :
    letI := addCommGroup i U
    letI := addCommGroup (i + 1) U
    carrier i U →+ carrier (i + 1) U
  diff_smul (i : ℤ) (U : C)
      (r : (ringSheaf (⊥ : GrothendieckTopology C) 𝒪).val.obj (op U)) (x : carrier i U) :
    letI := addCommGroup i U
    letI := addCommGroup (i + 1) U
    letI := module i U
    letI := module (i + 1) U
    diff i U (r • x) = r • diff i U x
  diff_restrict (i : ℤ) {U V : C} (f : U ⟶ V) (x : carrier i V) :
    diff i U (restrict i f x) = restrict (i + 1) f (diff i V x)
  diff_diff (i : ℤ) (U : C) (x : carrier i U) :
    letI := addCommGroup (i + 1 + 1) U
    diff (i + 1) U (diff i U x) = 0

namespace SectionComplexData

variable {𝒪} {X : Type (max (max u v) w)} (d : SectionComplexData 𝒪 X)

/-- The abelian presheaf of degree-`i` sections. -/
def presheaf (i : ℤ) : Cᵒᵖ ⥤ AddCommGrpCat.{max (max u v) w} where
  obj U := @AddCommGrpCat.of (d.carrier i U.unop) (d.addCommGroup i U.unop)
  map {U V} f := by
    letI := d.addCommGroup i U.unop
    letI := d.addCommGroup i V.unop
    exact AddCommGrpCat.ofHom (d.restrict i f.unop)
  map_id U := AddCommGrpCat.ext (fun x ↦ d.restrict_id i U.unop x)
  map_comp f g := AddCommGrpCat.ext (fun x ↦ d.restrict_comp i g.unop f.unop x)

instance (i : ℤ) (U : Cᵒᵖ) :
    Module ((ringSheaf (⊥ : GrothendieckTopology C) 𝒪).val.obj U) ((d.presheaf i).obj U) :=
  d.module i U.unop

/-- The degree-`i` term, a sheaf of `𝒪`-modules (every presheaf is a sheaf for the chaotic
topology). -/
def term (i : ℤ) : SheafOfModules.{max (max u v) w} (ringSheaf (⊥ : GrothendieckTopology C) 𝒪) where
  val := PresheafOfModules.ofPresheaf (d.presheaf i)
    (fun _ _ f r x ↦ d.restrict_smul i f.unop r x)
  isSheaf := Presheaf.isSheaf_bot _

/-- The degree-`i` differential of the complex. -/
def termDiff (i : ℤ) : d.term i ⟶ d.term (i + 1) where
  val := PresheafOfModules.homMk
    { app U := by
        letI := d.addCommGroup i U.unop
        letI := d.addCommGroup (i + 1) U.unop
        exact AddCommGrpCat.ofHom (d.diff i U.unop)
      naturality U V f :=
        AddCommGrpCat.ext (fun x ↦ d.diff_restrict i f.unop x) }
    (fun U r x ↦ d.diff_smul i U.unop r x)

/-- The cochain complex of `𝒪`-modules described by the data. -/
def complex :
    _root_.CochainComplex
      (SheafOfModules.{max (max u v) w} (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)) ℤ :=
  CochainComplex.of d.term d.termDiff (fun i ↦ by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    ext x
    exact d.diff_diff i U.unop x)

/-- The section count of an encoded complex is bounded by the indexing types and the
ambient carrier. -/
theorem representativeSectionsCardinal_le :
    SheafOfModules.CochainComplex.representativeSectionsCardinal
      (ringSheaf (⊥ : GrothendieckTopology C) 𝒪) d.complex ≤
      Cardinal.aleph0 * (Cardinal.lift.{max (max u v) w} (Cardinal.mk C) *
        Cardinal.mk X) := by
  let f : (Σ i : ℤ, Σ U : C, d.carrier i U) → ℤ × (C × X) :=
    fun x ↦ (x.1, x.2.1, x.2.2.val)
  have hf : Function.Injective f := by
    rintro ⟨i, U, x⟩ ⟨j, V, y⟩ h
    have hi : i = j := congrArg (fun z : ℤ × (C × X) ↦ z.1) h
    have hU : U = V := congrArg (fun z ↦ z.2.1) h
    subst j V
    have hx : x = y := Subtype.ext (congrArg (fun z ↦ z.2.2) h)
    subst y
    rfl
  have hX : Cardinal.lift.{u} (Cardinal.mk X) = Cardinal.mk X :=
    Cardinal.lift_id'.{u, max v w} _
  simpa [SheafOfModules.CochainComplex.representativeSectionsCardinal,
    complex, term, presheaf, Cardinal.mk_prod, Cardinal.lift_mul,
    Cardinal.mk_int, hX] using Cardinal.lift_mk_le_lift_mk_of_injective hf

section Transport

variable (F : _root_.CochainComplex
  (SheafOfModules.{max (max u v) w} (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)) ℤ)
variable (carrier : ℤ → C → Set X)
variable (e : ∀ i U, carrier i U ≃ (F.X i).val.obj (op U))

/-- Transport sections, restrictions and differentials along the given section equivalences. -/
def ofEquiv : SectionComplexData 𝒪 X := by
  letI (i : ℤ) (U : C) : AddCommGroup (carrier i U) := (e i U).addCommGroup
  letI (i : ℤ) (U : C) :
      Module ((ringSheaf (⊥ : GrothendieckTopology C) 𝒪).val.obj (op U)) (carrier i U) :=
    Equiv.module _ (e i U)
  let a (i : ℤ) (U : C) : carrier i U ≃+ (F.X i).val.obj (op U) := (e i U).addEquiv
  refine
    { carrier := carrier
      addCommGroup := fun i U ↦ inferInstance
      module := fun i U ↦ inferInstance
      restrict := fun i {U V} f ↦ (a i U).symm.toAddMonoidHom.comp
        (((F.X i).val.map f.op).hom.toAddMonoidHom.comp (a i V).toAddMonoidHom)
      restrict_id := ?_
      restrict_comp := ?_
      restrict_smul := ?_
      diff := fun i U ↦ (a (i + 1) U).symm.toAddMonoidHom.comp
        (((F.d i (i + 1)).val.app (op U)).hom.toAddMonoidHom.comp (a i U).toAddMonoidHom)
      diff_smul := ?_
      diff_restrict := ?_
      diff_diff := ?_ }
  · intro i U x
    apply (e i U).injective
    change (e i U) ((e i U).symm ((F.X i).val.map (𝟙 U).op ((e i U) x))) = _
    simp
  · intro i U V W f g x
    apply (e i U).injective
    change (e i U) ((e i U).symm ((F.X i).val.map (f ≫ g).op ((e i W) x))) =
      (e i U) ((e i U).symm ((F.X i).val.map f.op
        ((e i V) ((e i V).symm ((F.X i).val.map g.op ((e i W) x))))))
    simp only [Equiv.apply_symm_apply, op_comp]
    exact (F.X i).val.map_comp_apply g.op f.op _
  · intro i U V f r x
    apply (e i U).injective
    change (e i U) ((e i U).symm ((F.X i).val.map f.op
      ((e i V) ((e i V).symm (r • (e i V) x))))) =
        (e i U) ((e i U).symm (_ • (e i U)
          ((e i U).symm ((F.X i).val.map f.op ((e i V) x)))))
    simp only [Equiv.apply_symm_apply]
    exact (F.X i).val.map_smul f.op r _
  · intro i U r x
    apply (e (i + 1) U).injective
    change (e (i + 1) U) ((e (i + 1) U).symm
      ((F.d i (i + 1)).val.app (op U)
        ((e i U) ((e i U).symm (r • (e i U) x))))) =
      (e (i + 1) U) ((e (i + 1) U).symm
        (r • (e (i + 1) U) ((e (i + 1) U).symm
          ((F.d i (i + 1)).val.app (op U) ((e i U) x)))))
    simp only [Equiv.apply_symm_apply]
    exact ((F.d i (i + 1)).val.app (op U)).hom.map_smul r _
  · intro i U V f x
    apply (e (i + 1) U).injective
    change (e (i + 1) U) ((e (i + 1) U).symm
      ((F.d i (i + 1)).val.app (op U)
        ((e i U) ((e i U).symm ((F.X i).val.map f.op ((e i V) x)))))) =
      (e (i + 1) U) ((e (i + 1) U).symm ((F.X (i + 1)).val.map f.op
        ((e (i + 1) V) ((e (i + 1) V).symm
          ((F.d i (i + 1)).val.app (op V) ((e i V) x))))))
    simp only [Equiv.apply_symm_apply]
    exact PresheafOfModules.naturality_apply (F.d i (i + 1)).val f.op _
  · intro i U x
    apply (e (i + 1 + 1) U).injective
    change (e (i + 1 + 1) U) ((e (i + 1 + 1) U).symm
      ((F.d (i + 1) (i + 1 + 1)).val.app (op U)
        ((e (i + 1) U) ((e (i + 1) U).symm
          ((F.d i (i + 1)).val.app (op U) ((e i U) x)))))) =
      (e (i + 1 + 1) U) ((e (i + 1 + 1) U).symm 0)
    simp only [Equiv.apply_symm_apply]
    exact congrArg (fun f : F.X i ⟶ F.X (i + 1 + 1) ↦ f.val.app (op U) ((e i U) x))
      (F.d_comp_d i (i + 1) (i + 1 + 1))

/-- The degreewise comparison, with both directions supplied by the given equivalences. -/
def ofEquivTermIso (i : ℤ) : (ofEquiv F carrier e).term i ≅ F.X i := by
  let d := ofEquiv F carrier e
  let a (U : C) := Equiv.linearEquiv
    ((ringSheaf (⊥ : GrothendieckTopology C) 𝒪).val.obj (op U)) (e i U)
  let p : (d.term i).val ≅ (F.X i).val := PresheafOfModules.isoMk
    (fun U ↦ (a U.unop).toModuleIso)
    (fun {U V} f ↦ by
      ext x
      exact (e i V.unop).apply_symm_apply _)
  exact
    { hom := ⟨p.hom⟩
      inv := ⟨p.inv⟩
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        exact p.hom_inv_id
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        exact p.inv_hom_id }

/-- The transported complex is isomorphic to the original complex. -/
def ofEquivComplexIso : (ofEquiv F carrier e).complex ≅ F := by
  refine HomologicalComplex.Hom.isoOfComponents (ofEquivTermIso F carrier e) ?_
  intro i j hij
  have hj : i + 1 = j := hij
  subst j
  simp only [complex, CochainComplex.of_d]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  change (F.d i (i + 1)).val.app U ((e i U.unop) x) =
    (e (i + 1) U.unop) ((e (i + 1) U.unop).symm
      ((F.d i (i + 1)).val.app U ((e i U.unop) x)))
  exact ((e (i + 1) U.unop).apply_symm_apply _).symm

end Transport

end SectionComplexData

/-- The infimum defining the object cardinal is attained: the set of bounds is nonempty
and cardinals are well ordered. No representative-existence axiom is used here. -/
theorem exists_representative_of_mem_boundedObjects {K : QC 𝒪}
    (hK : K ∈ boundedObjects 𝒪 (sizeBound 𝒪)) :
    ∃ (F : _root_.CochainComplex
      (SheafOfModules.{max (max u v) w} (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)) ℤ)
      (e : DerivedCategory.Q.obj F ≅ K.obj),
      SheafOfModules.CochainComplex.representativeSectionsCardinal
        (ringSheaf (⊥ : GrothendieckTopology C) 𝒪) F ≤ sizeBound 𝒪 := by
  let R := ringSheaf (⊥ : GrothendieckTopology C) 𝒪
  let S : Set Cardinal.{max (max u v) w} := {κ | ∃ (F : _root_.CochainComplex
    (SheafOfModules.{max (max u v) w} R) ℤ)
    (_ : DerivedCategory.Q.obj F ≅ K.obj),
    SheafOfModules.CochainComplex.representativeSectionsCardinal R F ≤ κ}
  have hS : S.Nonempty := by
    let F := DerivedCategory.Q.objPreimage K.obj
    exact ⟨_, F, DerivedCategory.Q.objObjPreimageIso K.obj, le_rfl⟩
  obtain ⟨F, e, hF⟩ := csInf_mem hS
  exact ⟨F, e, hF.trans hK⟩

/-- Lemma 21.43.8 (0GYZ): an explicit set of representatives of the canonically
quasi-coherent derived modules of size at most `sizeBound 𝒪`.  Its members are the
quasi-coherent derived objects of complexes whose sections are subsets of
`(sizeBound 𝒪).out`. -/
@[stacks 0GYZ "small Brown-representability set"]
def smallBrownSet : Set (QC 𝒪) :=
  Set.range fun d : {d : SectionComplexData 𝒪 (sizeBound 𝒪).out //
      isQuasiCoherent 𝒪 (DerivedCategory.Q.obj d.complex)} ↦
    (⟨DerivedCategory.Q.obj d.1.complex, d.2⟩ : QC 𝒪)

/-- The explicit representative set is indexed by a type in the coefficient universe. -/
instance smallBrownSet_small : Small.{max (max u v) w} (smallBrownSet 𝒪) := by
  unfold smallBrownSet
  infer_instance

/-- Every explicit representative has size at most `sizeBound 𝒪`. -/
theorem smallBrownSet_subset_boundedObjects :
    smallBrownSet 𝒪 ⊆ boundedObjects 𝒪 (sizeBound 𝒪) := by
  rintro K ⟨d, rfl⟩
  change objectCardinal 𝒪 _ ≤ sizeBound 𝒪
  have hω : Cardinal.aleph0 ≤ sizeBound 𝒪 :=
    (self_le_add_right _ _).trans (self_le_add_right _ _)
  have hC : Cardinal.lift.{max (max u v) w} (Cardinal.mk C) ≤ sizeBound 𝒪 := by
    have h : Cardinal.lift.{max (max u v) w} (Cardinal.mk C) ≤
        Cardinal.lift.{max (max u v) w} (Cardinal.mk (Σ U V : C, U ⟶ V)) :=
      Cardinal.lift_mk_le.{max (max u v) w, u, max u v}.mpr
        ⟨⟨fun U : C ↦ (⟨U, U, 𝟙 U⟩ : Σ U V : C, U ⟶ V),
          fun _ _ h ↦ congrArg Sigma.fst h⟩⟩
    exact h.trans ((self_le_add_left _ _).trans (self_le_add_right _ _))
  have hd := d.1.representativeSectionsCardinal_le
  rw [Cardinal.mk_out] at hd
  calc
    _ ≤ SheafOfModules.CochainComplex.representativeSectionsCardinal
        (ringSheaf (⊥ : GrothendieckTopology C) 𝒪) d.1.complex := by
      unfold objectCardinal SheafOfModules.CochainComplex.derivedObjectCardinal
      exact csInf_le (OrderBot.bddBelow _) ⟨d.1.complex, Iso.refl _, le_rfl⟩
    _ ≤ Cardinal.aleph0 *
        (Cardinal.lift.{max (max u v) w} (Cardinal.mk C) * sizeBound 𝒪) := hd
    _ ≤ sizeBound 𝒪 * (sizeBound 𝒪 * sizeBound 𝒪) :=
      mul_le_mul' hω (mul_le_mul_right' hC _)
    _ = sizeBound 𝒪 := by rw [Cardinal.mul_eq_self hω, Cardinal.mul_eq_self hω]

/-- Every quasi-coherent derived module of size at most `sizeBound 𝒪` is isomorphic to an
explicit representative. -/
theorem exists_mem_smallBrownSet_iso {K : QC 𝒪}
    (hK : K ∈ boundedObjects 𝒪 (sizeBound 𝒪)) :
    ∃ E ∈ smallBrownSet 𝒪, Nonempty (E ≅ K) := by
  obtain ⟨F, eF, hF⟩ := exists_representative_of_mem_boundedObjects 𝒪 hK
  have htotal : Cardinal.mk (Σ i : ℤ, Σ U : C, (F.X i).val.obj (op U)) ≤
      Cardinal.mk (sizeBound 𝒪).out := by
    simpa [SheafOfModules.CochainComplex.representativeSectionsCardinal] using hF
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp htotal
  let b' (i : ℤ) (U : C) : (F.X i).val.obj (op U) ↪ (sizeBound 𝒪).out :=
    ((Function.Embedding.sigmaMk (β := fun V : C ↦ (F.X i).val.obj (op V)) U).trans
      (Function.Embedding.sigmaMk
        (β := fun j : ℤ ↦ Σ V : C, (F.X j).val.obj (op V)) i)).trans b
  let carrier (i : ℤ) (U : C) : Set (sizeBound 𝒪).out := Set.range (b' i U)
  let e (i : ℤ) (U : C) : carrier i U ≃ (F.X i).val.obj (op U) :=
    (Equiv.ofInjective (b' i U) (b' i U).injective).symm
  let d := SectionComplexData.ofEquiv F carrier e
  let ed : DerivedCategory.Q.obj d.complex ≅ K.obj :=
    DerivedCategory.Q.mapIso (SectionComplexData.ofEquivComplexIso F carrier e) ≪≫ eF
  have hd : isQuasiCoherent 𝒪 (DerivedCategory.Q.obj d.complex) :=
    (isQuasiCoherent 𝒪).prop_of_iso ed.symm K.property
  refine ⟨⟨_, hd⟩, ⟨⟨d, hd⟩, rfl⟩, ?_⟩
  exact ⟨ObjectProperty.isoMk _ ed⟩

/-- The explicit representatives form a Brown-representability set. -/
@[stacks 0GYZ "Brown-representability set"]
theorem smallBrownSet_isSet : BrownRepresentability.IsSet (smallBrownSet 𝒪) := sorry

/-- The canonical quasi-coherent derived category admits a Brown-representability set. -/
theorem exists_brownSet :
    ∃ S : Set (QC 𝒪), BrownRepresentability.IsSet S :=
  ⟨smallBrownSet 𝒪, smallBrownSet_isSet 𝒪⟩

/-- The cardinal construction supplies representatives forming a Brown set small in the
coefficient universe.  This is the universe-sensitive input used by Brown representability for
the large category `QC 𝒪`. -/
theorem exists_smallBrownSet :
    ∃ S : Set (QC 𝒪), Small.{max (max u v) w} S ∧
      BrownRepresentability.IsSet S :=
  ⟨smallBrownSet 𝒪, smallBrownSet_small 𝒪, smallBrownSet_isSet 𝒪⟩

end CategoryTheory.ModulesOnCategory.Chaotic
