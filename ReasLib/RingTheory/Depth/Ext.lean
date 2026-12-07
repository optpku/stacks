module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import ReasLib.RingTheory.Depth.RegularSequence

/-!
# Depth and Residue-Field Ext

This file owns the residue-field Ext profile of a module over a local ring and
the characterization of depth as its first nonvanishing degree.
-/

@[expose] public section

universe u v

open CategoryTheory
open IsLocalRing
open scoped ENat

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The residue-field Ext group `Ext^i_R(ResidueField R, M)`. -/
abbrev ResidueFieldExt (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (i : ℕ) : Type (max u v) :=
  Abelian.Ext (ModuleCat.of R (ULift.{v, u} (ResidueField R)))
    (ModuleCat.of R (ULift.{u, v} M)) i

namespace ResidueFieldExt

/-- The residue-field Ext group of `M` in degree `i` is nonzero. -/
abbrev Nonzero (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (i : ℕ) : Prop :=
  Nontrivial (ResidueFieldExt R M i)

/-- Nonvanishing of a residue-field Ext group is equivalent to containing a
nonzero Ext class. -/
theorem nonzero_iff_exists_ne_zero (i : ℕ) :
    Nonzero R M i ↔ ∃ e : ResidueFieldExt R M i, e ≠ 0 := by
  change Nontrivial (ResidueFieldExt R M i) ↔ _
  exact nontrivial_iff_exists_ne (0 : ResidueFieldExt R M i)

/-- The degree-zero residue-field Ext group is nonzero exactly when there is a
nonzero linear map from the residue field. -/
theorem nonzero_zero_iff_exists_ne_zero_linearMap :
    Nonzero R M 0 ↔ ∃ f : ResidueField R →ₗ[R] M, f ≠ 0 := by
  let X := ModuleCat.of R (ULift.{v, u} (ResidueField R))
  let Y := ModuleCat.of R (ULift.{u, v} M)
  let e₀ := (CategoryTheory.Abelian.Ext.linearEquiv₀ (R := R)
    (X := X) (Y := Y))
  constructor
  · intro h
    obtain ⟨e, he⟩ := (nontrivial_iff_exists_ne (0 : ResidueFieldExt R M 0)).mp h
    let g : (ULift.{v, u} (ResidueField R)) →ₗ[R] (ULift.{u, v} M) :=
      (e₀ e).hom
    let f : ResidueField R →ₗ[R] M :=
      (ULift.moduleEquiv (R := R) (M := M)).toLinearMap.comp
        (g.comp (ULift.moduleEquiv (R := R) (M := ResidueField R)).symm.toLinearMap)
    refine ⟨f, ?_⟩
    intro hf
    apply he
    have hg : g = 0 := by
      ext x
      cases x with
      | up x =>
          have hx := congrArg (fun q => q x) hf
          simpa [f, g] using hx
    apply e₀.injective
    apply ModuleCat.hom_ext
    simpa [g] using hg
  · rintro ⟨f, hf⟩
    apply (nontrivial_iff_exists_ne (0 : ResidueFieldExt R M 0)).mpr
    let g : (ULift.{v, u} (ResidueField R)) →ₗ[R] (ULift.{u, v} M) :=
      (ULift.moduleEquiv (R := R) (M := M)).symm.toLinearMap.comp
        (f.comp (ULift.moduleEquiv (R := R) (M := ResidueField R)).toLinearMap)
    let e := CategoryTheory.Abelian.Ext.mk₀ (ModuleCat.ofHom g)
    refine ⟨e, ?_⟩
    intro he
    apply hf
    have hc : ModuleCat.ofHom g = 0 :=
      (CategoryTheory.Abelian.Ext.mk₀_eq_zero_iff (ModuleCat.ofHom g)).mp he
    have hg : g = 0 := ModuleCat.hom_ext_iff.mp hc
    ext x
    have hx := congrArg (fun q => q (ULift.up x)) hg
    have hx' := congrArg ULift.down hx
    simpa [g] using hx'

/-- For a nonzero finite module over a Noetherian local ring, degree-zero
residue-field Ext is nonzero exactly when the module has depth zero. -/
@[stacks 00LW "depth zero and residue-field Ext"]
theorem nonzero_zero_iff_moduleDepth_eq_zero [IsNoetherianRing R]
    [Module.Finite R M] [Nontrivial M] :
    Nonzero R M 0 ↔ moduleDepth R M = 0 := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ :=
      (nonzero_zero_iff_exists_ne_zero_linearMap (R := R) (M := M)).mp h
    by_contra hdepth
    obtain ⟨x, hx, hxreg⟩ :=
      Module.exists_isSMulRegular_of_moduleDepth_ne_zero (R := R) (M := M) hdepth
    have hzero : f = 0 := by
      ext y
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
      have hsmul : x • f (residue R r) = 0 := by
        rw [← f.map_smul]
        change f (residue R x * residue R r) = 0
        rw [IsLocalRing.residue_eq_zero_iff x |>.2 hx, zero_mul, map_zero]
      exact hxreg.right_eq_zero_of_smul hsmul
    exact hf hzero
  · intro hdepth
    obtain ⟨P, hP, hle⟩ :
        ∃ P : Ideal R, P ∈ associatedPrimes R M ∧ maximalIdeal R ≤ P := by
      apply (Ideal.subset_union_prime_finite (associatedPrimes.finite R M)
        (f := id) (a := maximalIdeal R) (b := maximalIdeal R) ?_).mp
      intro x hx
      have hxr : ¬ IsSMulRegular M x := by
        intro hreg
        exact (Module.moduleDepth_eq_zero_iff_no_isSMulRegular.mp hdepth) ⟨x, hx, hreg⟩
      have hcomp : x ∈ ({r : R | ¬ IsSMulRegular M r} : Set R) := hxr
      exact (biUnion_associatedPrimes_eq_compl_regular R M).symm ▸ hcomp
      intro P hmem hPa hPb
      exact hmem.1
    have hpeq : P = maximalIdeal R := by
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal hP.1.ne_top
      · exact hle
    obtain ⟨_, ⟨f, hf⟩⟩ :=
      (isAssociatedPrime_iff_exists_injective_linearMap (R := R)
        (I := P) (M := M)).mp (hpeq ▸ hP)
    let q : (R ⧸ P) ≃ₗ[R] ResidueField R :=
      (Ideal.quotientEquivAlgOfEq R hpeq).toLinearEquiv
    let f' : ResidueField R →ₗ[R] M := f.comp q.symm.toLinearMap
    have hf' : Function.Injective f' := hf.comp q.symm.injective
    refine (nonzero_zero_iff_exists_ne_zero_linearMap (R := R) (M := M)).mpr ⟨f', ?_⟩
    intro hz
    have hone : (1 : ResidueField R) = 0 := by
      apply hf'
      simpa [hz]
    exact one_ne_zero hone

/-- Some residue-field Ext group of a nonzero finite module over a Noetherian
local ring is nonzero. -/
@[stacks 00LW "existence of nonzero residue-field Ext"]
theorem exists_nonzero [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M] :
    ∃ i : ℕ, Nonzero R M i := sorry

/-- The least degree in which the residue-field Ext group of `M` is nonzero.
Existence is part of the input, so the datum has no empty-set fallback. -/
@[stacks 00LW "first nonzero residue-field Ext index"]
noncomputable def firstNonzeroIndex
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] : ℕ :=
  sInf {i : ℕ | Nonzero R M i}

/-- The first nonvanishing residue-field Ext degree is itself nonvanishing for
a nonzero finite module over a Noetherian local ring. -/
theorem firstNonzeroIndex_spec [IsNoetherianRing R]
    [Module.Finite R M] [Nontrivial M] :
    Nonzero R M (firstNonzeroIndex R M) := by
  change firstNonzeroIndex R M ∈ {i : ℕ | Nonzero R M i}
  apply Nat.sInf_mem
  obtain ⟨i, hi⟩ := exists_nonzero (R := R) (M := M)
  exact ⟨i, hi⟩

/-- Residue-field Ext vanishes in every degree below its first nonvanishing
degree. -/
theorem not_nonzero_of_lt_firstNonzeroIndex [IsNoetherianRing R]
    [Module.Finite R M] [Nontrivial M] {i : ℕ}
    (hi : i < firstNonzeroIndex R M) :
    ¬ Nonzero R M i := by
  intro hnon
  exact (Nat.notMem_of_lt_sInf (s := {j : ℕ | Nonzero R M j}) hi) hnon

/-- The first nonvanishing residue-field Ext degree is at most every degree in
which residue-field Ext is nonzero. -/
theorem firstNonzeroIndex_le [IsNoetherianRing R] [Module.Finite R M]
    [Nontrivial M] {i : ℕ} (hi : Nonzero R M i) :
    firstNonzeroIndex R M ≤ i := by
  change sInf {j : ℕ | Nonzero R M j} ≤ i
  exact Nat.sInf_le hi

/-- A natural number is the first nonvanishing residue-field Ext degree exactly
when Ext is nonzero there and vanishes in every smaller degree. -/
theorem firstNonzeroIndex_eq_iff [IsNoetherianRing R]
    [Module.Finite R M] [Nontrivial M] {n : ℕ} :
    firstNonzeroIndex R M = n ↔
      Nonzero R M n ∧ ∀ i < n, ¬ Nonzero R M i := by
  constructor
  · intro h
    subst n
    refine ⟨firstNonzeroIndex_spec (R := R) (M := M), ?_⟩
    intro i hi
    exact not_nonzero_of_lt_firstNonzeroIndex (R := R) (M := M) hi
  · rintro ⟨hn, hlt⟩
    apply Nat.le_antisymm
    · exact firstNonzeroIndex_le (R := R) (M := M) hn
    · by_contra hnot
      have hlt' : firstNonzeroIndex R M < n := Nat.lt_of_not_ge hnot
      exact (hlt _ hlt') (firstNonzeroIndex_spec (R := R) (M := M))

/-- If a nonzero finite module has depth `n`, its residue-field Ext is nonzero
in degree `n` and vanishes in every smaller degree. -/
theorem profile_of_moduleDepth_eq [IsNoetherianRing R]
    [Module.Finite R M] [Nontrivial M] {n : ℕ}
    (hdepth : moduleDepth R M = n) :
    Nonzero R M n ∧ ∀ i < n, ¬ Nonzero R M i := sorry

/-- Lemma 10.72.5, tag `00LW`: the depth of a nonzero finite module over a
Noetherian local ring is the first degree in which its residue-field Ext group
is nonzero. -/
@[stacks 00LW]
theorem moduleDepth_eq_firstNonzeroIndex [IsNoetherianRing R]
    [Module.Finite R M] [Nontrivial M] :
    moduleDepth R M = (firstNonzeroIndex R M : ℕ∞) := sorry

end ResidueFieldExt

/-- A finite module of depth zero over a Noetherian local ring contains a nonzero element
annihilated by the maximal ideal. -/
@[stacks 00LW "annihilated element at depth zero"]
theorem exists_nonzero_annihilated_by_maximalIdeal_of_depth_zero
    [IsNoetherianRing R] [Module.Finite R M] (hdepth : moduleDepth R M = 0) :
    ∃ m : M, m ≠ 0 ∧ ∀ r ∈ maximalIdeal R, r • m = 0 := by
  classical
  cases subsingleton_or_nontrivial M with
  | inl hM =>
      letI := hM
      rw [moduleDepth_eq_top_of_subsingleton] at hdepth
      simp at hdepth
  | inr hM =>
      letI := hM
      obtain ⟨f, hf⟩ :=
        (ResidueFieldExt.nonzero_zero_iff_exists_ne_zero_linearMap (R := R) (M := M)).mp
          ((ResidueFieldExt.nonzero_zero_iff_moduleDepth_eq_zero (R := R) (M := M)).mpr hdepth)
      have hex : ∃ y : ResidueField R, f y ≠ 0 := by
        by_contra h
        push_neg at h
        apply hf
        ext y
        exact h y
      obtain ⟨y, hy⟩ := hex
      refine ⟨f y, hy, ?_⟩
      intro r hr
      have hsmul : r • y = 0 := by
        change residue R r * y = 0
        rw [IsLocalRing.residue_eq_zero_iff r |>.2 hr, zero_mul]
      rw [← f.map_smul, hsmul, map_zero]

end Module

namespace IsLocalRing

/-- Every element of the maximal ideal annihilates the residue field. -/
theorem smul_residueField_eq_zero_of_mem_maximalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (y : ResidueField R) :
    x • y = 0 := by
  change residue R x * y = 0
  rw [IsLocalRing.residue_eq_zero_iff x |>.2 hx, zero_mul]

end IsLocalRing
