module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Integrality over an ideal

This file owns the coefficientwise notion that an element is integral over an
ideal.  Its Rees-algebra characterization is stated through an explicit ring
homomorphism, so consumers do not need to install a polynomial algebra or a
scalar-tower instance locally.
-/

@[expose] public section

universe u v

open Polynomial

namespace ReesAlgebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The coefficient map from the Rees algebra of `I` to `S[X]` induced by a
ring homomorphism `φ : R →+* S`. -/
@[stacks 00H3 "Rees algebra coefficient map"]
noncomputable def polynomialMap (I : Ideal R) (φ : R →+* S) : reesAlgebra I →+* S[X] :=
  (Polynomial.mapRingHom φ).comp (reesAlgebra I).toSubring.subtype

/-- The Rees algebra coefficient map applies `φ` coefficientwise. -/
@[simp, stacks 00H3 "Rees algebra coefficient map evaluation"]
theorem polynomialMap_apply (I : Ideal R) (φ : R →+* S) (p : reesAlgebra I) :
    polynomialMap I φ p = Polynomial.map φ p.1 := by
  rfl
/- Proof strategy: unfold `polynomialMap` and use `Polynomial.coe_mapRingHom`. -/

end ReesAlgebra

namespace RingHom

section Definition

variable {R : Type u} {S : Type v} [CommRing R] [Ring S]

/-- Definition 10.38.1 (Tag 00H2): `g` is integral over `I` along `φ` if it
satisfies a monic equation whose degree-`j` coefficient lies in
`I ^ (P.natDegree - j)`. -/
@[stacks 00H2 "integrality over an ideal"]
def IsIntegralOverIdeal (φ : R →+* S) (I : Ideal R) (g : S) : Prop :=
  ∃ P : R[X], P.Monic ∧ P.eval₂ φ g = 0 ∧
    ∀ j : ℕ, P.coeff j ∈ I ^ (P.natDegree - j)

/-- Integrality over an ideal is monotone in the ideal. -/
@[stacks 00H2 "monotonicity of integrality over an ideal"]
theorem IsIntegralOverIdeal.mono {φ : R →+* S} {I J : Ideal R} {g : S}
    (hg : φ.IsIntegralOverIdeal I g) (hIJ : I ≤ J) :
    φ.IsIntegralOverIdeal J g := by
  rcases hg with ⟨P, hP, hPg, hcoeff⟩
  refine ⟨P, hP, hPg, fun j ↦ ?_⟩
  exact (Ideal.pow_right_mono hIJ _ ) (hcoeff j)
/- Proof strategy: keep the same monic equation and apply `Ideal.pow_right_mono`
to every coefficient condition. -/

/-- Integrality over the unit ideal is ordinary integrality. -/
@[stacks 00H2 "integrality over the unit ideal"]
theorem isIntegralOverIdeal_top_iff (φ : R →+* S) (g : S) :
    φ.IsIntegralOverIdeal ⊤ g ↔ φ.IsIntegralElem g := by
  constructor
  · rintro ⟨P, hP, hPg, _⟩
    exact ⟨P, hP, hPg⟩
  · rintro ⟨P, hP, hPg⟩
    refine ⟨P, hP, hPg, fun j ↦ ?_⟩
    rw [Ideal.top_pow]
    trivial
/- Proof strategy: the coefficient conditions for powers of `⊤` are vacuous. -/

/-- Integrality over the zero ideal is nilpotence. -/
@[stacks 00H2 "integrality over the zero ideal"]
theorem isIntegralOverIdeal_bot_iff (φ : R →+* S) (g : S) :
    φ.IsIntegralOverIdeal ⊥ g ↔ IsNilpotent g := by
  constructor
  · rintro ⟨P, hP, hPg, hcoeff⟩
    have hzero : ∀ j, j ≠ P.natDegree → P.coeff j = 0 := by
      intro j hj
      by_cases hlt : j < P.natDegree
      · have hpow : P.natDegree - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
        have hm := hcoeff j
        rw [Ideal.bot_pow hpow] at hm
        simpa using hm
      · have hle : P.natDegree ≤ j := Nat.le_of_not_gt hlt
        have hgt : P.natDegree < j := lt_of_le_of_ne hle (Ne.symm hj)
        exact coeff_eq_zero_of_natDegree_lt hgt
    have hP_eq : P = X ^ P.natDegree := by
      ext j
      by_cases hlt : j < P.natDegree
      · rw [hzero j (Nat.ne_of_lt hlt), coeff_X_pow]
        simp [Nat.ne_of_lt hlt]
      · have hle : P.natDegree ≤ j := Nat.le_of_not_gt hlt
        by_cases heq : j = P.natDegree
        · subst j
          rw [hP.coeff_natDegree, coeff_X_pow]
          simp
        · have hgt : P.natDegree < j := lt_of_le_of_ne hle (Ne.symm heq)
          rw [hzero j (Ne.symm (Nat.ne_of_lt hgt)), coeff_X_pow]
          simp [Ne.symm (Nat.ne_of_lt hgt)]
    refine ⟨P.natDegree, ?_⟩
    rw [hP_eq] at hPg
    simpa using hPg
  · rintro ⟨n, hn⟩
    cases subsingleton_or_nontrivial R with
    | inl hR =>
      letI := hR
      refine ⟨X ^ n, monic_X_pow n, ?_, ?_⟩
      · simpa using hn
      · intro j
        have hz : (X ^ n : R[X]).coeff j = 0 := Subsingleton.elim _ _
        rw [hz]
        exact Ideal.zero_mem _
    | inr hR =>
      letI := hR
      refine ⟨X ^ n, monic_X_pow n, ?_, ?_⟩
      · simpa using hn
      · intro j
        by_cases hj : j = n
        · subst j
          simp
        · rw [coeff_X_pow]
          simp [hj]
/- Proof strategy: a monic polynomial satisfying the zero-ideal coefficient
conditions is a pure power of `X`, including the subsingleton edge case. -/

end Definition

section Rees

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Lemma 10.38.2 (Tag 00H3): ideal-relative integrality is ordinary
integrality of `C g * X` along the explicit Rees algebra coefficient map. -/
@[stacks 00H3 "integrality over an ideal via the Rees algebra"]
theorem isIntegralOverIdeal_iff_rees (φ : R →+* S) (I : Ideal R) (g : S) :
    φ.IsIntegralOverIdeal I g ↔
      (ReesAlgebra.polynomialMap I φ).IsIntegralElem (C g * X) := by
  constructor
  · intro hg
    cases subsingleton_or_nontrivial R with
    | inl hR =>
      letI := hR
      refine ⟨0, ?_, ?_⟩
      · simp [Monic, Subsingleton.elim (α := reesAlgebra I) 0 1]
      · simp
    | inr hR =>
      letI := hR
      obtain ⟨P, hP, hPg, hcoeff⟩ := hg
      let qcoeff : ℕ → reesAlgebra I := fun j =>
        ⟨C (P.coeff j) * X ^ (P.natDegree - j), by
          rw [mem_reesAlgebra_iff]
          intro k
          rw [coeff_C_mul_X_pow]
          split_ifs with hk
          · subst k
            exact hcoeff j
          · exact Ideal.zero_mem _⟩
      let Q : (reesAlgebra I)[X] :=
        ∑ j ∈ Finset.range (P.natDegree + 1), C (qcoeff j) * X ^ j
      have hQcoeff : Q.coeff P.natDegree = (1 : reesAlgebra I) := by
        ext
        simp [Q, qcoeff, hP]
      have hQdeg : Q.natDegree = P.natDegree := by
        refine natDegree_eq_of_le_of_coeff_ne_zero
          (natDegree_sum_le_of_forall_le _ _ ?_) ?_
        · exact fun j hj ↦
            (natDegree_C_mul_X_pow_le _ _).trans
              (by simpa [Nat.lt_succ_iff] using! hj)
        · rw [hQcoeff]
          exact one_ne_zero
      refine ⟨Q, ?_, ?_⟩
      · change Q.coeff Q.natDegree = 1
        rw [hQdeg]
        exact hQcoeff
      · rw [eval₂_eq_sum_range, hQdeg]
        calc
          (∑ j ∈ Finset.range (P.natDegree + 1),
              (ReesAlgebra.polynomialMap I φ) (Q.coeff j) * (C g * X) ^ j) =
              ∑ j ∈ Finset.range (P.natDegree + 1),
                C (φ (P.coeff j) * g ^ j) * X ^ P.natDegree := by
            apply Finset.sum_congr rfl
            intro j hj
            simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
            simp [Q, qcoeff, ReesAlgebra.polynomialMap_apply, mul_pow, hj]
            calc
              C (φ (P.coeff j)) * X ^ (P.natDegree - j) *
                    (C g ^ j * X ^ j) =
                  C (φ (P.coeff j)) * C g ^ j *
                    (X ^ (P.natDegree - j) * X ^ j) := by ring
              _ = C (φ (P.coeff j)) * C g ^ j * X ^ P.natDegree := by
                rw [← pow_add, Nat.sub_add_cancel hj]
          _ = 0 := by
            rw [← Finset.sum_mul]
            rw [← map_sum]
            rw [← eval₂_eq_sum_range, hPg]
            simp
  · intro hg
    cases subsingleton_or_nontrivial R with
    | inl hR =>
      letI := hR
      refine ⟨0, ?_, ?_, ?_⟩
      · simp [Monic, Subsingleton.elim (α := R) 0 1]
      · simp
      · intro i
        exact Ideal.zero_mem _
    | inr hR =>
      letI := hR
      obtain ⟨p, hp, e⟩ := hg
      let q : R[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
        C ((p.coeff i).1.coeff (p.natDegree - i)) * X ^ i
      have hq : q.natDegree = p.natDegree := by
        refine natDegree_eq_of_le_of_coeff_ne_zero
          (natDegree_sum_le_of_forall_le _ _ ?_) ?_
        · exact fun i hi ↦
            (natDegree_C_mul_X_pow_le _ _).trans
              (by simpa [Nat.lt_succ_iff] using! hi)
        · simp [q, hp]
      refine ⟨q, ?_, ?_, ?_⟩
      · simpa [← hq] using! show q.coeff p.natDegree = 1 by simp [q, hp]
      · rw [eval₂_eq_sum_range, hq]
        replace e := congr(($e).coeff p.natDegree)
        simp only [eval₂_eq_sum_range, finsetSum_coeff, coeff_zero] at e
        simp only [q, map_sum, map_mul, eval₂_C, map_pow, eval₂_X]
        refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans e
        simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
        rw [mul_pow, mul_left_comm, ← map_pow, coeff_C_mul, coeff_mul_X_pow',
          if_pos hi, mul_comm]
        simp [ReesAlgebra.polynomialMap_apply, hi]
      · rw [hq]
        intro i
        by_cases hi : i < p.natDegree + 1
        · have hmem : (p.coeff i).1.coeff (p.natDegree - i) ∈
              I ^ (p.natDegree - i) :=
            (mem_reesAlgebra_iff I (p.coeff i).1).mp (p.coeff i).2 _
          simpa [q, apply_ite, Finset.mem_range.mpr hi] using hmem
        · have hlt : p.natDegree < i := by omega
          have hz : q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by
            rw [hq]
            exact hlt)
          rw [hz]
          exact Ideal.zero_mem _
/- Proof strategy: homogenize a coefficientwise monic equation for the forward
direction; for the reverse direction extract the top-degree component of the
Rees-algebra equation. -/

end Rees

section Operations

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Zero is integral over every ideal. -/
@[stacks 00H4 "zero is integral over an ideal"]
theorem isIntegralOverIdeal_zero (φ : R →+* S) (I : Ideal R) :
    φ.IsIntegralOverIdeal I 0 := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
    letI := hR
    refine ⟨X, monic_X, by simp, fun j ↦ ?_⟩
    have hz : (X : R[X]).coeff j = 0 := Subsingleton.elim _ _
    rw [hz]
    exact Ideal.zero_mem _
  | inr hR =>
    letI := hR
    refine ⟨X, monic_X, by simp, fun j ↦ ?_⟩
    by_cases h : j = 1
    · subst j
      rw [natDegree_X]
      simp
    · have h' : ¬1 = j := fun h' ↦ h h'.symm
      rw [coeff_X, if_neg h']
      exact Ideal.zero_mem _
/- Proof strategy: use `X` as the monic annihilating polynomial. -/

/-- Elements integral over the same ideal are closed under addition. -/
@[stacks 00H4 "addition of elements integral over an ideal"]
theorem IsIntegralOverIdeal.add {φ : R →+* S} {I : Ideal R} {x y : S}
    (hx : φ.IsIntegralOverIdeal I x) (hy : φ.IsIntegralOverIdeal I y) :
    φ.IsIntegralOverIdeal I (x + y) := by
  rw [isIntegralOverIdeal_iff_rees] at hx hy ⊢
  simpa [add_mul] using
    (RingHom.IsIntegralElem.add (ReesAlgebra.polynomialMap I φ) hx hy)
/- Proof strategy: use `isIntegralOverIdeal_iff_rees` and closure of integral
elements under addition in `S[X]`. -/

/-- Elements integral over an ideal are closed under negation. -/
@[stacks 00H4 "negation of an element integral over an ideal"]
theorem IsIntegralOverIdeal.neg {φ : R →+* S} {I : Ideal R} {x : S}
    (hx : φ.IsIntegralOverIdeal I x) : φ.IsIntegralOverIdeal I (-x) := by
  rw [isIntegralOverIdeal_iff_rees] at hx ⊢
  simpa using (RingHom.IsIntegralElem.neg (ReesAlgebra.polynomialMap I φ) hx)
/- Proof strategy: transport the defining monic equation along `X ↦ -X`, or
use the Rees characterization and closure of integral elements under negation. -/

/-- Elements integral over an ideal are closed under subtraction. -/
@[stacks 00H4 "subtraction of elements integral over an ideal"]
theorem IsIntegralOverIdeal.sub {φ : R →+* S} {I : Ideal R} {x y : S}
    (hx : φ.IsIntegralOverIdeal I x) (hy : φ.IsIntegralOverIdeal I y) :
    φ.IsIntegralOverIdeal I (x - y) := by
  rw [isIntegralOverIdeal_iff_rees] at hx hy ⊢
  simpa [sub_eq_add_neg, add_mul] using
    (RingHom.IsIntegralElem.sub (ReesAlgebra.polynomialMap I φ) hx hy)
/- Proof strategy: combine `hx.add` with `hy.neg`. -/

/-- Multiplying by an element integral along the same ring homomorphism
preserves integrality over an ideal. -/
@[stacks 00H4 "multiplication by an integral element"]
theorem IsIntegralElem.mul_isIntegralOverIdeal {φ : R →+* S} {I : Ideal R} {x y : S}
    (hx : φ.IsIntegralElem x) (hy : φ.IsIntegralOverIdeal I y) :
    φ.IsIntegralOverIdeal I (x * y) := by
  rw [isIntegralOverIdeal_iff_rees] at hy ⊢
  have hxy : (ReesAlgebra.polynomialMap I φ).IsIntegralElem (C x) := by
    apply RingHom.IsIntegralElem.of_comp
      (f := algebraMap R (reesAlgebra I))
      (g := ReesAlgebra.polynomialMap I φ)
    have hcomp :
        (ReesAlgebra.polynomialMap I φ).comp
            (algebraMap R (reesAlgebra I)) =
          (C : S →+* S[X]).comp φ := by
      ext r
      simp [ReesAlgebra.polynomialMap]
    rw [hcomp]
    exact hx.map (C : S →+* S[X])
  simpa [mul_assoc] using
    (RingHom.IsIntegralElem.mul (ReesAlgebra.polynomialMap I φ) hxy hy)
/- Proof strategy: map the ordinary integral equation for `x` into `S[X]`,
then multiply integral elements over the Rees algebra. -/

end Operations

section Algebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Base scalar multiplication preserves integrality over an ideal. -/
@[stacks 00H4 "scalar multiplication of an element integral over an ideal"]
theorem IsIntegralOverIdeal.smul {I : Ideal R} {r : R} {s : S}
    (hs : (algebraMap R S).IsIntegralOverIdeal I s) :
    (algebraMap R S).IsIntegralOverIdeal I (r • s) := by
  simpa [Algebra.smul_def] using
    (IsIntegralElem.mul_isIntegralOverIdeal (isIntegral_algebraMap (R := R) (A := S) (x := r)) hs)
/- Proof strategy: rewrite scalar multiplication as multiplication by
`algebraMap R S r` and use `IsIntegralElem.mul_isIntegralOverIdeal`. -/

/-- Lemma 10.38.3 (Tag 00H4): the elements of an `R`-algebra integral over
`I` form an `R`-submodule. -/
@[stacks 00H4 "submodule of elements integral over an ideal"]
def integralOverIdealSubmodule (I : Ideal R) : Submodule R S where
  carrier := {s | (algebraMap R S).IsIntegralOverIdeal I s}
  zero_mem' := isIntegralOverIdeal_zero (algebraMap R S) I
  add_mem' := fun hx hy ↦ hx.add hy
  smul_mem' := fun _ _ hs ↦ hs.smul

/-- Membership in `integralOverIdealSubmodule I` is integrality over `I`. -/
@[simp, stacks 00H4 "membership in the ideal-integral submodule"]
theorem mem_integralOverIdealSubmodule (I : Ideal R) (s : S) :
    s ∈ integralOverIdealSubmodule I ↔
      (algebraMap R S).IsIntegralOverIdeal I s := by
  rfl
/- Proof strategy: unfold `integralOverIdealSubmodule`. -/

end Algebra

section Map

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Lemma 10.38.4 (Tag 00H5): under an integral ring homomorphism, every
element of an extended ideal is integral over the source ideal. -/
@[stacks 00H5 "elements of an extended ideal are integral over the ideal"]
theorem isIntegralOverIdeal_of_mem_map {φ : R →+* S} (hφ : φ.IsIntegral)
    {I : Ideal R} {x : S} (hx : x ∈ I.map φ) :
    φ.IsIntegralOverIdeal I x := by
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hφ⟩
  obtain ⟨P, hP, hPx, hcoeff⟩ :=
    Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map (I := I) hx
  refine ⟨P, hP, ?_, hcoeff⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra φ] using hPx
/- Proof strategy: install the algebra only inside the eventual proof and apply
`Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map`. -/

end Map

end RingHom
