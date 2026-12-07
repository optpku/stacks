module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
public import ReasLib.RingTheory.Sequence.Koszul.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ReasLib.Algebra.Homology.HomologicalComplex.Products

/-!
# Finite-family Koszul complexes

This file presents the Koszul complex of a finite family through its canonical linear form on a
finite free module.

@stack 0623
@stack 0GZJ
-/

@[expose] public section

noncomputable section

universe u v

open Module

variable {R : Type u} [CommRing R]

/-- The linear form on the finite free module `ι → R` determined by a finite family `f`. -/
@[stacks 0623 "linear form associated to a finite family"]
abbrev koszulLinearForm {ι : Type v} [Finite ι] (f : ι → R) :
    (ι → R) →ₗ[R] R :=
  piEquiv ι R R f

/-- The finite-family linear form evaluates to the chosen coefficient on a standard basis vector.
The basis binder is explicit only where a finite coordinate model is actually used. -/
@[simp, stacks 0623 "finite-family linear form on a basis vector"]
theorem koszulLinearForm_basis {ι : Type v} [Fintype ι] (f : ι → R) (i : ι) :
    koszulLinearForm f (Pi.basisFun R ι i) = f i := sorry

namespace KoszulComplex

/-- The Koszul complex attached to a finite family of elements of a commutative ring.

This named declaration is the reusable owner of the finite-family construction.  The Unicode
notation below is only a short scoped view of this named API. -/
@[stacks 0623 "Koszul complex attached to a finite family"]
noncomputable abbrev family {ι : Type v} [Finite ι] (f : ι → R) :
    ChainComplex (ModuleCat R) ℕ :=
  koszulComplex (koszulLinearForm f)

/-- The degree `n` term of a finite-family Koszul complex is the corresponding exterior power. -/
@[simp, stacks 0623 "finite-family Koszul term"]
theorem family_X {ι : Type v} [Finite ι] (f : ι → R) (n : ℕ) :
    (family f).X n = (ModuleCat.of R (ι → R)).exteriorPower n := sorry

/-- Every term of a finite-family Koszul complex is free. -/
@[stacks 0623 "finite-family Koszul termwise free"]
theorem family_isTermwiseFree {ι : Type v} [Finite ι] (f : ι → R) :
    ChainComplex.IsTermwiseFree (family f) := sorry

/-- Every term of a finite-family Koszul complex is finite. -/
@[stacks 0623 "finite-family Koszul termwise finite"]
theorem family_isTermwiseFinite {ι : Type v} [Finite ι] (f : ι → R) :
    ChainComplex.IsTermwiseFinite (family f) := sorry

/-- The zero-based powered Koszul complex whose stage `n` uses the family `f i ^ (n + 1)`. -/
@[stacks 0623 "powered Koszul complex attached to a finite family",
  stacks 0GZJ "powered Koszul complex"]
noncomputable abbrev powerComplex {ι : Type v} [Finite ι] (f : ι → R) (n : ℕ) :
    ChainComplex (ModuleCat R) ℕ :=
  family fun i ↦ f i ^ (n + 1)

/-- Stable Unicode shorthand for the finite-family Koszul complex. -/
scoped notation:max "K•(" f ")" => family f

/-- Stable Unicode shorthand for the zero-based powered Koszul complex. -/
scoped notation:max "K•[" n "](" f ")" => powerComplex f n

end KoszulComplex

/-! A finite coordinate model for tensoring with a Koszul complex. Unlike the
ambient monoidal structure on `ModuleCat`, this works for an arbitrary universe
of coefficient modules: each term is a finite product of terms of `M`. -/

namespace KoszulComplex.TensorFamily

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {r : ℕ}

/-- The finite subset coordinates of the total Koszul tensor complex. The subset
`s` represents the wedge of its basis vectors in increasing order. -/
def term (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R ((s : Finset (Fin r)) → M.X (i + (s.card : ℤ)))

/-- Deleting a basis vector in the Koszul differential has this sign. -/
def deletionCoefficient (f : Fin r → R) (n : ℕ) (s : Finset (Fin r)) (e : Fin r) : R :=
  (-1) ^ (s.filter (· < e)).card * f e ^ (n + 1)

/-- The output coordinate of the total differential. The first summand is the
signed differential of `M`; the other summands contract a Koszul basis vector. -/
def differentialCoordinate (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (s : Finset (Fin r)) :
    (term (r := r) M i) →ₗ[R] M.X ((i + 1) + (s.card : ℤ)) :=
  (-1 : R) ^ s.card • ((M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ))).hom.comp
    (LinearMap.proj s)) +
  ∑ e : Fin r, if he : e ∈ s then 0 else
    deletionCoefficient f n s e •
      ((eqToHom (congrArg M.X (show i + ((insert e s).card : ℤ) =
          (i + 1) + (s.card : ℤ) by
        rw [Finset.card_insert_of_notMem he]
        push_cast
        omega))).hom.comp (LinearMap.proj (insert e s)))

/-- The concrete total differential on the finite subset coordinates. -/
def differential (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    term (r := r) M i ⟶ term (r := r) M (i + 1) :=
  ModuleCat.ofHom (LinearMap.pi (differentialCoordinate f n M i))

/-- The Koszul deletion terms anticommute, and the totalization sign cancels
mixed terms with the differential of `M`. -/
theorem differential_sq (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    differential f n M i ≫ differential f n M (i + 1) = 0 := sorry

/-- The powered-Koszul tensor stage in finite subset coordinates. -/
def stage (f : Fin r → R) (n : ℕ) (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (term M) (differential f n M) (differential_sq f n M)

/-- A chain map acts coordinate by coordinate. -/
def mapComponent {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (i : ℤ) :
    term (r := r) M i ⟶ term (r := r) N i :=
  ModuleCat.ofHom (LinearMap.pi fun s ↦ (g.f (i + (s.card : ℤ))).hom.comp (LinearMap.proj s))

/-- Coordinatewise maps commute with the total differential. -/
theorem mapComponent_comm (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    mapComponent g i ≫ (stage f n N).d i j =
      (stage f n M).d i j ≫ mapComponent g j := by
  change i + 1 = j at hij
  subst j
  simp only [stage, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext s
  change differentialCoordinate f n N i s ((mapComponent g i) x) =
    (g.f ((i + 1) + (s.card : ℤ))).hom (differentialCoordinate f n M i s x)
  simp only [differentialCoordinate, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, map_add, map_sum, map_smul]
  congr 1
  · change (-1 : R) ^ s.card •
      ((N.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ)))
        ((g.f (i + (s.card : ℤ))) (x s))) =
      (-1 : R) ^ s.card • ((g.f ((i + 1) + (s.card : ℤ)))
        ((M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ))) (x s)))
    exact congrArg (fun h : M.X (i + (s.card : ℤ)) ⟶ N.X ((i + 1) + (s.card : ℤ)) =>
      (-1 : R) ^ s.card • h (x s)) (g.comm _ _)
  · apply Finset.sum_congr rfl
    intro e _
    split_ifs with he
    · simp
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj, map_smul]
      congr 1
      change ((g.f (i + ((insert e s).card : ℤ))) ≫ eqToHom _) (x (insert e s)) =
        (eqToHom _ ≫ g.f ((i + 1) + (s.card : ℤ))) (x (insert e s))
      exact ConcreteCategory.congr_hom
        (eqToHom_naturality (f := M.X) (g := N.X) g.f
          (show i + ((insert e s).card : ℤ) = (i + 1) + (s.card : ℤ) by
            rw [Finset.card_insert_of_notMem he]
            push_cast
            omega)) (x (insert e s))

/-- Functoriality of a powered-Koszul stage in its coefficient complex. -/
def stageMap (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) :
    stage f n M ⟶ stage f n N where
  f := mapComponent g
  comm' := mapComponent_comm f n g

/-- Coordinatewise maps preserve identities. -/
@[simp]
theorem stageMap_id (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    stageMap f n (𝟙 M) = 𝟙 (stage f n M) := by
  ext i x s
  rfl

/-- Coordinatewise maps preserve composition. -/
@[simp]
theorem stageMap_comp (f : Fin r → R) (n : ℕ)
    {M N P : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (h : N ⟶ P) :
    stageMap f n (g ≫ h) = stageMap f n g ≫ stageMap f n h := by
  ext i x s
  rfl

/-- The power transition multiplies the `s`-coordinate by `∏ e ∈ s, f e`. -/
def stepComponent (f : Fin r → R) (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    term (r := r) M i ⟶ term (r := r) M i :=
  ModuleCat.ofHom (LinearMap.pi fun s ↦ (∏ e ∈ s, f e) • LinearMap.proj s)

/-- The power-transition matrix intertwines successive powered differentials. -/
theorem stepComponent_comm (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    stepComponent f M i ≫ (stage f n M).d i j =
      (stage f (n + 1) M).d i j ≫ stepComponent f M j := by
  change i + 1 = j at hij
  subst j
  simp only [stage, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext s
  change (differentialCoordinate f n M i s) ((stepComponent f M i).hom x) =
    (∏ e ∈ s, f e) • (differentialCoordinate f (n + 1) M i s) x
  simp only [differentialCoordinate, stepComponent, ModuleCat.hom_ofHom,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.sum_apply,
    map_smul, smul_add, Finset.smul_sum]
  congr 1
  · change (-1 : R) ^ s.card •
      ((M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ))).hom
        ((∏ e ∈ s, f e) • x s)) =
      (∏ e ∈ s, f e) • ((-1 : R) ^ s.card •
        (M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ))).hom (x s))
    rw [map_smul, smul_smul, smul_smul, mul_comm]
  · apply Finset.sum_congr rfl
    intro e _
    split_ifs with he
    · simp
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj]
      change deletionCoefficient f n s e •
        ((eqToHom _ : M.X (i + ((insert e s).card : ℤ)) ⟶
          M.X ((i + 1) + (s.card : ℤ))).hom
          ((∏ a ∈ insert e s, f a) • x (insert e s))) =
        (∏ a ∈ s, f a) • (deletionCoefficient f (n + 1) s e •
          (eqToHom _ : M.X (i + ((insert e s).card : ℤ)) ⟶
            M.X ((i + 1) + (s.card : ℤ))).hom (x (insert e s)))
      rw [map_smul, smul_smul, smul_smul]
      congr 1
      simp only [deletionCoefficient, Finset.prod_insert he, pow_succ]
      ring

/-- The explicit successor transition of the powered-Koszul tensor tower. -/
def step (f : Fin r → R) (M : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℕ) :
    stage f (n + 1) M ⟶ stage f n M where
  f := stepComponent f M
  comm' := stepComponent_comm f n M

/-- The unit includes `M` in the empty-subset (Koszul degree zero) coordinate. -/
def unitComponent (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    M.X i ⟶ term (r := r) M i :=
  eqToHom (congrArg M.X (show i = i + ((∅ : Finset (Fin r)).card : ℤ) by simp)) ≫
    ModuleCat.ofHom (LinearMap.single R (fun s : Finset (Fin r) ↦ M.X (i + (s.card : ℤ)))
      (∅ : Finset (Fin r)))

/-- The empty-subset inclusion is a chain map. -/
theorem unitComponent_comm (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    unitComponent M i ≫ (stage f n M).d i j = M.d i j ≫ unitComponent M j := sorry

/-- The actual chain map from `M` to a powered-Koszul tensor stage. -/
def unit (f : Fin r → R) (n : ℕ) (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    M ⟶ stage f n M where
  f := unitComponent M
  comm' := unitComponent_comm f n M

/-- The stage terms are precisely the finite subset coordinates. -/
@[simp]
theorem stage_X (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (stage f n M).X i = term (r := r) M i := rfl

/-- The stage map is coordinatewise application of the input chain map. -/
@[simp]
theorem stageMap_f (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (i : ℤ) :
    (stageMap f n g).f i = mapComponent (r := r) g i := rfl

/-- The transition is the explicit diagonal power matrix. -/
@[simp]
theorem step_f (f : Fin r → R) (M : CochainComplex (ModuleCat.{v} R) ℤ)
    (n : ℕ) (i : ℤ) : (step f M n).f i = stepComponent f M i := rfl

/-- The stage unit is the empty-subset inclusion. -/
@[simp]
theorem unit_f (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (unit f n M).f i = unitComponent (r := r) M i := rfl

/-! The increasing finite filtration by Koszul subset cardinality. -/

/-- Coordinates of Koszul degree strictly less than `k`. -/
def filtrationTerm (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ) :
    Submodule R ((s : Finset (Fin r)) → M.X (i + (s.card : ℤ))) where
  carrier := {x | ∀ s, k ≤ s.card → x s = 0}
  zero_mem' := by
    change ∀ s, k ≤ s.card → (0 : (s : Finset (Fin r)) → M.X (i + (s.card : ℤ))) s = 0
    intros
    rfl
  add_mem' := by
    intro x y hx hy
    change ∀ s, k ≤ s.card → x s + y s = 0
    intro s hs
    rw [hx s hs, hy s hs, add_zero]
  smul_mem' := by
    intro a x hx
    change ∀ s, k ≤ s.card → a • x s = 0
    intro s hs
    rw [hx s hs, smul_zero]

/-- Koszul deletion lowers subset cardinality, so the total differential preserves
the finite coordinate filtration. -/
theorem differential_mem_filtration (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ)
    (x : filtrationTerm (r := r) M k i) :
    differential f n M i x.val ∈ filtrationTerm M k (i + 1) := by
  intro s hs
  have hx := x.property s hs
  have hi (e : Fin r) : x.val (insert e s) = 0 :=
    x.property _ (le_trans hs (Finset.card_le_card (Finset.subset_insert e s)))
  change (differentialCoordinate f n M i s) x.val = 0
  simp only [differentialCoordinate, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj, LinearMap.sum_apply, hx, map_zero,
    smul_zero, zero_add]
  change (-1 : R) ^ s.card •
    ((M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ))).hom (x.val s)) + _ = 0
  rw [hx, map_zero, smul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with he
  · rfl
  · simp [LinearMap.proj, hi e]

/-- All components of the actual stage differential preserve this filtration. -/
theorem stage_d_mem_filtration (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i j : ℤ)
    (x : filtrationTerm (r := r) M k i) :
    (stage f n M).d i j x.val ∈ filtrationTerm M k j := by
  by_cases h : i + 1 = j
  · subst j
    simpa only [stage, CochainComplex.of_d] using differential_mem_filtration f n M k i x
  · rw [(stage f n M).shape i j h]
    exact (filtrationTerm M k j).zero_mem

/-- Restrict the actual powered-Koszul tensor differential to coordinates of degree `< k`. -/
def filtrationStage (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (filtrationTerm (r := r) M k i)
  d i j := ModuleCat.ofHom
    (((stage f n M).d i j).hom.domRestrict (filtrationTerm M k i) |>.codRestrict
      (filtrationTerm M k j) (stage_d_mem_filtration f n M k i j))
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (stage f n M).d i j x.val = 0
    rw [(stage f n M).shape i j h]
    rfl
  d_comp_d' i j l _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun q : (stage f n M).X i ⟶ (stage f n M).X l ↦ q x.val)
      ((stage f n M).d_comp_d i j l)

/-- The finite filtration is a filtration of the displayed stage, with the literal
coordinate inclusions. -/
def filtrationInclusion (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) :
    filtrationStage f n M k ⟶ stage f n M where
  f i := ModuleCat.ofHom (filtrationTerm M k i).subtype
  comm' _ _ _ := rfl

/-- The actual coordinatewise stage map preserves the finite filtration. -/
theorem mapComponent_mem_filtration {M N : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : M ⟶ N) (k : ℕ) (i : ℤ) (x : filtrationTerm (r := r) M k i) :
    mapComponent g i x.val ∈ filtrationTerm N k i := by
  intro s hs
  change (g.f _).hom (x.val s) = 0
  rw [x.property s hs, map_zero]

/-- The restriction of `stageMap` to the actual finite filtration. -/
def filtrationMap (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (k : ℕ) :
    filtrationStage f n M k ⟶ filtrationStage f n N k where
  f i := ModuleCat.ofHom
    ((mapComponent g i).hom.domRestrict (filtrationTerm M k i) |>.codRestrict
      (filtrationTerm N k i) (mapComponent_mem_filtration g k i))
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun q : (stage f n M).X i ⟶ (stage f n N).X j ↦ q x.val)
      (mapComponent_comm f n g i j hij)

/-- This filtered map is the restriction of the specified stage map. -/
@[reassoc]
theorem filtrationMap_inclusion (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (k : ℕ) :
    filtrationMap f n g k ≫ filtrationInclusion f n N k =
      filtrationInclusion f n M k ≫ stageMap f n g := rfl

/-- There are no subset coordinates beyond degree `r`. -/
theorem filtrationTerm_top (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    filtrationTerm (r := r) M (r + 1) i = ⊤ := by
  apply top_unique
  intro x _ s hs
  have h : s.card ≤ r := (Finset.card_le_univ s).trans_eq (Fintype.card_fin r)
  omega

/-- The filtration starts at zero. -/
theorem filtrationTerm_zero (M : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    filtrationTerm (r := r) M 0 i = ⊥ := by
  apply le_antisymm
  · intro x hx
    change x = 0
    change (x : (s : Finset (Fin r)) → M.X (i + (s.card : ℤ))) = 0
    funext s
    exact hx s (Nat.zero_le _)
  · exact bot_le

/-- On the top surviving cardinality the Koszul deletion terms vanish. -/
theorem differential_apply_top (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ)
    (x : filtrationTerm (r := r) M (k + 1) i)
    (s : Finset (Fin r)) (hs : s.card = k) :
    differential f n M i x.val s =
      (-1 : R) ^ s.card • M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ)) (x.val s) := by
  change (differentialCoordinate f n M i s) x.val = _
  simp only [differentialCoordinate, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj, LinearMap.sum_apply]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with he
  · rfl
  · have hx := x.property (insert e s) (by rw [Finset.card_insert_of_notMem he, hs])
    simp [LinearMap.proj, hx]

/-- Projection of the successive quotient to a single finite free coordinate is
the corresponding shifted coefficient complex. -/
def filtrationCoordinate (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ)
    (s : Finset (Fin r)) (hs : s.card = k) :
    filtrationStage f n M (k + 1) ⟶ M⟦(s.card : ℤ)⟧ where
  f i := ModuleCat.ofHom ((LinearMap.proj s).comp (filtrationTerm M (k + 1) i).subtype)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    ext x
    change (((M⟦(s.card : ℤ)⟧).d i (i + 1)).hom (x.val s)) =
      ((stage f n M).d i (i + 1)).hom x.val s
    rw [CochainComplex.shiftFunctor_obj_d', show (stage f n M).d i (i + 1) =
      differential f n M i from CochainComplex.of_d _ _ i]
    change ((s.card : ℤ).negOnePow • M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ)))
        (x.val s) = differential f n M i x.val s
    rw [differential_apply_top f n M k i x s hs]
    change ((s.card : ℤ).negOnePow : ℤ) •
      ((M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ))).hom (x.val s)) =
        (-1 : R) ^ s.card •
          ((M.d (i + (s.card : ℤ)) ((i + 1) + (s.card : ℤ))).hom (x.val s))
    rw [Int.coe_negOnePow_natCast, ← Int.cast_smul_eq_zsmul R,
      Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The finite family of shifted coefficient complexes in Koszul degree `k`. -/
def gradedPiece (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  ∏ᶜ fun s : {s : Finset (Fin r) // s.card = k} ↦ M⟦(s.val.card : ℤ)⟧

/-- The actual top-cardinality projections of the finite filtration. -/
def filtrationProjection (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) :
    filtrationStage f n M (k + 1) ⟶ gradedPiece (r := r) M k :=
  Pi.lift fun s ↦ filtrationCoordinate f n M k s.val s.property

/-- A coefficient map acts on each finite free graded coordinate by its shift. -/
def gradedMap {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (k : ℕ) :
    gradedPiece (r := r) M k ⟶ gradedPiece (r := r) N k :=
  Limits.Pi.map fun s ↦ g⟦(s.val.card : ℤ)⟧'

/-- Each finite free graded coordinate preserves the input quasi-isomorphism. -/
theorem gradedMap_quasiIso {M N : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : M ⟶ N) (hg : QuasiIso g) (k : ℕ) :
    QuasiIso (gradedMap (r := r) g k) := by
  letI := hg
  exact HomologicalComplex.quasiIso_piMap _ (fun _ ↦ inferInstance)

/-- The map on top-cardinality coordinates really is induced by `stageMap`. -/
@[reassoc]
theorem filtrationMap_projection (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (k : ℕ) :
    filtrationMap f n g (k + 1) ≫ filtrationProjection f n N k =
      filtrationProjection f n M k ≫ gradedMap (r := r) g k := by
  apply Pi.hom_ext
  intro s
  simp only [Category.assoc, filtrationProjection, Pi.lift_π,
    gradedMap, Limits.Pi.map_π, Pi.lift_π_assoc]
  rfl

/-- Evaluation of the quotient projection at a finite free coordinate. -/
@[simp]
theorem filtrationProjection_π_apply (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ)
    (s : {s : Finset (Fin r) // s.card = k})
    (x : (filtrationStage f n M (k + 1)).X i) :
    (Pi.π (fun t : {s : Finset (Fin r) // s.card = k} ↦ M⟦(t.val.card : ℤ)⟧) s).f i
        ((filtrationProjection f n M k).f i x) = x.val s.val := by
  change ((filtrationProjection f n M k ≫ Pi.π _ s).f i) x = _
  rw [filtrationProjection, Pi.lift_π]
  rfl

/-- The inclusion of consecutive finite filtration stages. -/
def filtrationStep (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) :
    filtrationStage f n M k ⟶ filtrationStage f n M (k + 1) where
  f i := ModuleCat.ofHom (Submodule.inclusion (show filtrationTerm M k i ≤
      filtrationTerm M (k + 1) i from fun _ hx s hs ↦ hx s (by omega)))
  comm' _ _ _ := rfl

/-- The successive quotient is the displayed finite product of shifted complexes. -/
def filtrationShortComplex (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) :=
  ShortComplex.mk (filtrationStep f n M k) (filtrationProjection f n M k) (by
    apply Pi.hom_ext
    intro s
    rw [Category.assoc, filtrationProjection, Pi.lift_π, Limits.zero_comp]
    ext i x
    exact x.property s.val (by omega))

/-- Degreewise retraction obtained by discarding coordinates of cardinality `k`. -/
def filtrationRetraction (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ) :
    (filtrationStage f n M (k + 1)).X i ⟶ (filtrationStage f n M k).X i :=
  ModuleCat.ofHom ((LinearMap.pi fun s ↦ if s.card < k then
      (LinearMap.proj s).comp (filtrationTerm M (k + 1) i).subtype else 0).codRestrict
    (filtrationTerm M k i) (by
      intro x s hs
      rw [LinearMap.pi_apply, if_neg (not_lt_of_ge hs)]
      rfl))

/-- Degreewise section inserting exactly the cardinality-`k` coordinates.
It is used only as a splitting of modules, not as a chain map. -/
def filtrationSection (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ) :
    (gradedPiece (r := r) M k).X i ⟶ (filtrationStage f n M (k + 1)).X i :=
  ModuleCat.ofHom ((LinearMap.pi fun s ↦ if hs : s.card = k then
      ((Pi.π (fun t : {s : Finset (Fin r) // s.card = k} ↦ M⟦(t.val.card : ℤ)⟧)
        ⟨s, hs⟩).f i).hom else 0).codRestrict
    (filtrationTerm M (k + 1) i) (by
      intro x s hs
      rw [LinearMap.pi_apply, dif_neg (show s.card ≠ k by omega)]
      rfl))

/-- The degreewise retraction discards exactly the coordinates outside `< k`. -/
@[simp]
theorem filtrationRetraction_apply (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ)
    (x : (filtrationStage f n M (k + 1)).X i) (s : Finset (Fin r)) :
    (filtrationRetraction f n M k i x).val s = if s.card < k then x.val s else 0 := by
  change (if s.card < k then
    (LinearMap.proj s).comp (filtrationTerm M (k + 1) i).subtype else 0) x = _
  split_ifs <;> rfl

/-- The degreewise section inserts only the cardinality-`k` coordinates. -/
@[simp]
theorem filtrationSection_apply (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ)
    (x : (gradedPiece (r := r) M k).X i) (s : Finset (Fin r)) :
    (filtrationSection f n M k i x).val s = if hs : s.card = k then
      (Pi.π (fun t : {s : Finset (Fin r) // s.card = k} ↦ M⟦(t.val.card : ℤ)⟧)
        ⟨s, hs⟩).f i x else 0 := by
  change ((if hs : s.card = k then
    ((Pi.π (fun t : {s : Finset (Fin r) // s.card = k} ↦ M⟦(t.val.card : ℤ)⟧)
      ⟨s, hs⟩).f i).hom else 0) :
        (gradedPiece (r := r) M k).X i →ₗ[R] M.X (i + (s.card : ℤ))) x = _
  split_ifs <;> rfl

/-- The coordinate filtration is split in every degree. -/
def filtrationSplitting (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ) :
    ((filtrationShortComplex f n M k).map
      (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) i)).Splitting where
  r := filtrationRetraction f n M k i
  s := filtrationSection f n M k i
  f_r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext s
    change (filtrationRetraction f n M k i ((filtrationStep f n M k).f i x)).val s = x.val s
    rw [filtrationRetraction_apply]
    change (if s.card < k then x.val s else 0) = x.val s
    by_cases hs : s.card < k
    · rw [if_pos hs]
    · rw [if_neg hs, x.property s (by omega)]
  s_g := by
    apply (isLimitOfHasProductOfPreservesLimit
      (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) i)
      (fun s : {s : Finset (Fin r) // s.card = k} ↦ M⟦(s.val.card : ℤ)⟧)).hom_ext
    intro s
    ext x
    change (Pi.π (fun t : {s : Finset (Fin r) // s.card = k} ↦ M⟦(t.val.card : ℤ)⟧) s.as).f i
      ((filtrationProjection f n M k).f i (filtrationSection f n M k i x)) = _
    rw [filtrationProjection_π_apply]
    rw [filtrationSection_apply, dif_pos s.as.property]
    rw [Category.id_comp]
    rfl
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext s
    change (filtrationRetraction f n M k i x).val s +
      (filtrationSection f n M k i ((filtrationProjection f n M k).f i x)).val s = x.val s
    rw [filtrationRetraction_apply, filtrationSection_apply]
    by_cases h : s.card < k
    · simp [h, show s.card ≠ k by omega]
    · by_cases hs : s.card = k
      · rw [if_neg h, dif_pos hs, zero_add]
        exact filtrationProjection_π_apply f n M k i ⟨s, hs⟩ x
      · have hx := x.property s (by omega)
        simp [h, hs, hx]

/-- The finite free coordinates above identify the actual successive quotient. -/
theorem filtrationShortComplex_shortExact (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) :
    (filtrationShortComplex f n M k).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun i ↦ (filtrationSplitting f n M k i).shortExact)

/-- The short exact filtration sequences are natural in the input chain map. -/
def filtrationShortComplexMap (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (k : ℕ) :
    filtrationShortComplex f n M k ⟶ filtrationShortComplex f n N k where
  τ₁ := filtrationMap f n g k
  τ₂ := filtrationMap f n g (k + 1)
  τ₃ := gradedMap g k
  comm₁₂ := rfl
  comm₂₃ := filtrationMap_projection f n g k

open HomologicalComplex

private theorem quasiIso_middle_of_shortExact
    {S T : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (hf : QuasiIso φ.τ₁) (hg : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  letI := hf
  letI := hg
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let row (S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)) (hS : S.ShortExact) :=
    ComposableArrows.mk₄ (hS.δ (i - 1) i (by change i - 1 + 1 = i; omega))
      (homologyMap S.f i) (homologyMap S.g i) (hS.δ i (i + 1) rfl)
  have exact_row (S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ))
      (hS : S.ShortExact) : (row S hS).Exact :=
    ComposableArrows.exact_of_δ₀ (hS.homology_exact₁ (i - 1) i _).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀ (hS.homology_exact₂ i).exact_toComposableArrows
        (hS.homology_exact₃ i (i + 1) rfl).exact_toComposableArrows)
  let ψ : row S hS ⟶ row T hT :=
    ComposableArrows.homMk₄ (homologyMap φ.τ₃ (i - 1)) (homologyMap φ.τ₁ i)
      (homologyMap φ.τ₂ i) (homologyMap φ.τ₃ i) (homologyMap φ.τ₁ (i + 1))
      (HomologySequence.δ_naturality φ hS hT (i - 1) i _)
      (by
        change homologyMap S.f i ≫ homologyMap φ.τ₂ i =
          homologyMap φ.τ₁ i ≫ homologyMap T.f i
        simp only [← homologyMap_comp, φ.comm₁₂])
      (by
        change homologyMap S.g i ≫ homologyMap φ.τ₃ i =
          homologyMap φ.τ₂ i ≫ homologyMap T.g i
        simp only [← homologyMap_comp, φ.comm₂₃])
      (HomologySequence.δ_naturality φ hS hT i (i + 1) rfl)
  exact CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (exact_row S hS) (exact_row T hT) ψ
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)

/-- The zero-th filtration stage is the zero complex. -/
theorem filtrationStage_zero (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) : IsZero (filtrationStage f n M 0) := by
  rw [IsZero.iff_id_eq_zero]
  ext i x
  apply Subtype.ext
  change x.val = 0
  change (x.val : (s : Finset (Fin r)) → M.X (i + (s.card : ℤ))) = 0
  funext s
  exact x.property s (Nat.zero_le _)

/-- Finite induction along the actual Koszul filtration compares the stage maps. -/
theorem filtrationMap_quasiIso (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (hg : QuasiIso g) (k : ℕ) :
    QuasiIso (filtrationMap f n g k) := by
  induction k with
  | zero =>
    haveI : IsIso (filtrationMap f n g 0) :=
      ⟨⟨0, (filtrationStage_zero f n M).eq_of_src _ _,
        (filtrationStage_zero f n N).eq_of_src _ _⟩⟩
    infer_instance
  | succ k ih =>
    exact quasiIso_middle_of_shortExact (filtrationShortComplexMap f n g k)
      (filtrationShortComplex_shortExact f n M k)
      (filtrationShortComplex_shortExact f n N k) ih (gradedMap_quasiIso g hg k)

/-- The last filtration stage is the original coordinate model, by literal inclusion
and restriction of the identity map. -/
def filtrationTopIso (f : Fin r → R) (n : ℕ)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) :
    filtrationStage f n M (r + 1) ≅ stage f n M where
  hom := filtrationInclusion f n M (r + 1)
  inv :=
    { f := fun i ↦ ModuleCat.ofHom
        ((LinearMap.id : term M i →ₗ[R] term M i).codRestrict
          (filtrationTerm M (r + 1) i) (by intro x; rw [filtrationTerm_top]; trivial))
      comm' := by intros; ext x; rfl }
  hom_inv_id := by ext i x; rfl
  inv_hom_id := by ext i x; rfl

/-- Tensoring with the fixed finite free powered-Koszul model preserves
quasi-isomorphisms, via its finite subset-cardinality filtration. -/
theorem stageMap_quasiIso (f : Fin r → R) (n : ℕ)
    {M N : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ N) (hg : QuasiIso g) :
    QuasiIso (stageMap f n g) := by
  haveI : IsIso (filtrationInclusion f n M (r + 1)) := (filtrationTopIso f n M).isIso_hom
  haveI : IsIso (filtrationInclusion f n N (r + 1)) := (filtrationTopIso f n N).isIso_hom
  haveI := filtrationMap_quasiIso f n g hg (r + 1)
  haveI : QuasiIso (filtrationInclusion f n M (r + 1) ≫ stageMap f n g) := by
    rw [← filtrationMap_inclusion]
    infer_instance
  exact quasiIso_of_comp_left (filtrationInclusion f n M (r + 1)) (stageMap f n g)

end KoszulComplex.TensorFamily
