module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import ReasLib.RingTheory.Kaehler.DeRham
public import ReasLib.RingTheory.DividedPowers.PadicPolynomial
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

noncomputable section

open CategoryTheory
open KaehlerDifferential.DeRham

namespace PadicPolynomial

/-- Degree-`n` forms of `P` over `ℤ_[p]`, completed `p`-adically. -/
abbrev completedForm (p r n : ℕ) [Fact p.Prime] : Type :=
  AdicCompletion (Ideal.span {(p : ℤ_[p])}) (term ℤ_[p] (polynomialRing p r) n : Type)


/-- The completed de Rham differential, induced by `KaehlerDifferential.DeRham.d`. -/
def completedDifferential (p r n : ℕ) [Fact p.Prime] :
    completedForm p r n →ₗ[ℤ_[p]] completedForm p r (n + 1) :=
  (AdicCompletion.map (Ideal.span {(p : ℤ_[p])})
    (d ℤ_[p] (polynomialRing p r) n).hom).restrictScalars ℤ_[p]


/-- Completed degree-`n` forms as a `ℤ_[p]`-module. -/
def completedTerm (p r : ℕ) [Fact p.Prime] (n : ℕ) : ModuleCat.{0} ℤ_[p] :=
  ModuleCat.of ℤ_[p] (completedForm p r n)


/-- The completed de Rham differential as a morphism of `ℤ_[p]`-modules. -/
def completedDeRhamDifferential (p r : ℕ) [Fact p.Prime] (n : ℕ) :
    completedTerm p r n ⟶ completedTerm p r (n + 1) :=
  ModuleCat.ofHom (completedDifferential p r n)

/-- Consecutive completed differentials compose to zero. -/
theorem completedDeRhamDifferential_sq (p r : ℕ) [Fact p.Prime] (n : ℕ) :
    completedDeRhamDifferential p r n ≫ completedDeRhamDifferential p r (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change completedDifferential p r (n + 1) (completedDifferential p r n x) = 0
  change AdicCompletion.map _ _ (AdicCompletion.map _ _ x) = 0
  rw [AdicCompletion.map_comp_apply]
  change AdicCompletion.map _ ((d ℤ_[p] (polynomialRing p r) (n + 1)).hom ∘ₗ
    (d ℤ_[p] (polynomialRing p r) n).hom) x = 0
  rw [show (d ℤ_[p] (polynomialRing p r) (n + 1)).hom ∘ₗ
      (d ℤ_[p] (polynomialRing p r) n).hom = 0 by
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero] using
      congrArg (fun q => q.hom) (d_sq ℤ_[p] (polynomialRing p r) n)]
  simp

/-- The p-adically completed de Rham complex `D → Ω¹ → Ω² → ⋯` of `P` over `ℤ_[p]`. -/
def completedDeRham (p r : ℕ) [Fact p.Prime] :
    CochainComplex (ModuleCat.{0} ℤ_[p]) ℕ :=
  CochainComplex.of (completedTerm p r) (completedDeRhamDifferential p r)
    (completedDeRhamDifferential_sq p r)

/-- Degree `n` of the completed de Rham complex is the completed form module. -/
theorem completedDeRham_X (p r n : ℕ) [Fact p.Prime] :
    (completedDeRham p r).X n = completedTerm p r n := rfl

/-- The differential of the completed de Rham complex is `completedDeRhamDifferential`. -/
theorem completedDeRham_d (p r n : ℕ) [Fact p.Prime] :
    (completedDeRham p r).d n (n + 1) = completedDeRhamDifferential p r n := by
  exact CochainComplex.of_d _ _ n

/-- Completed forms vanish in degrees above the number of variables. -/
theorem completedTerm_isZero_of_gt (p r i : ℕ) [Fact p.Prime] (hi : r < i) :
    Limits.IsZero (completedTerm p r i) := sorry

/-- The monomial `x^k` as a degree-zero form on the line. -/
def powerZeroForm (p k : ℕ) [Fact p.Prime] : term ℤ_[p] (polynomialRing p 1) 0 :=
  basic ℤ_[p] (polynomialRing p 1) 0 (MvPolynomial.X (0 : Fin 1) ^ k) Fin.elim0

/-- The monomial form `x^k dx` on the line. -/
def monomialOneForm (p k : ℕ) [Fact p.Prime] : term ℤ_[p] (polynomialRing p 1) 1 :=
  basic ℤ_[p] (polynomialRing p 1) 1 (MvPolynomial.X (0 : Fin 1) ^ k)
    (fun _ ↦ MvPolynomial.X (0 : Fin 1))

/-- The completed line differential kills the constant `1`. -/
theorem lineDifferential_one (p : ℕ) [Fact p.Prime] :
    completedDifferential p 1 0
        (AdicCompletion.of (Ideal.span {(p : ℤ_[p])}) _ (powerZeroForm p 0)) = 0 := by
  change AdicCompletion.map _ _ (AdicCompletion.of _ _ (powerZeroForm p 0)) = 0
  rw [AdicCompletion.map_of]
  change AdicCompletion.of _ _ ((d ℤ_[p] (polynomialRing p 1) 0).hom
      (powerZeroForm p 0)) = AdicCompletion.of _ _ 0
  congr 1
  change (d ℤ_[p] (polynomialRing p 1) 0).hom (powerZeroForm p 0) =
    (0 : form ℤ_[p] (polynomialRing p 1) 1)
  change d ℤ_[p] (polynomialRing p 1) 0
      (basic ℤ_[p] (polynomialRing p 1) 0
        (MvPolynomial.X (0 : Fin 1) ^ 0) Fin.elim0) = 0
  rw [KaehlerDifferential.DeRham.d_basic]
  apply KaehlerDifferential.DeRham.toExterior_injective ℤ_[p] (polynomialRing p 1) 1
  unfold KaehlerDifferential.DeRham.exact
  rw [KaehlerDifferential.DeRham.toExterior_basic]
  change (1 : polynomialRing p 1) •
      KaehlerDifferential.D ℤ_[p] (polynomialRing p 1) 1 = 0
  simpa using (Derivation.map_one_eq_zero (KaehlerDifferential.D ℤ_[p]
    (polynomialRing p 1)))

/-- On the line, the completed differential acts by `diag(1, 2, 3, …)` on monomials. -/
theorem lineDifferential_monomial (p n : ℕ) [Fact p.Prime] :
    completedDifferential p 1 0
        (AdicCompletion.of (Ideal.span {(p : ℤ_[p])}) _ (powerZeroForm p (n + 1))) =
      (n + 1 : ℤ_[p]) •
        AdicCompletion.of (Ideal.span {(p : ℤ_[p])}) _ (monomialOneForm p n) := by
  change AdicCompletion.map _ _ (AdicCompletion.of _ _ (powerZeroForm p (n + 1))) = _
  rw [AdicCompletion.map_of]
  change AdicCompletion.of _ _ ((d ℤ_[p] (polynomialRing p 1) 0).hom
      (powerZeroForm p (n + 1))) =
    AdicCompletion.of _ _ ((n + 1 : ℤ_[p]) • monomialOneForm p n)
  congr 1
  change (d ℤ_[p] (polynomialRing p 1) 0).hom (powerZeroForm p (n + 1)) =
    (n + 1 : ℤ_[p]) • monomialOneForm p n
  change d ℤ_[p] (polynomialRing p 1) 0
      (basic ℤ_[p] (polynomialRing p 1) 0
        (MvPolynomial.X (0 : Fin 1) ^ (n + 1)) Fin.elim0) =
    (n + 1 : ℤ_[p]) • monomialOneForm p n
  rw [KaehlerDifferential.DeRham.d_basic]
  apply KaehlerDifferential.DeRham.toExterior_injective ℤ_[p] (polynomialRing p 1) 1
  have hsmul :
      (KaehlerDifferential.DeRham.toExterior ℤ_[p] (polynomialRing p 1) 1).hom
          ((n + 1 : ℤ_[p]) • monomialOneForm p n) =
        algebraMap ℤ_[p] (polynomialRing p 1) (n + 1) •
          (KaehlerDifferential.DeRham.toExterior ℤ_[p] (polynomialRing p 1) 1).hom
            (monomialOneForm p n) := by
    exact (KaehlerDifferential.DeRham.toExterior ℤ_[p] (polynomialRing p 1) 1).hom.map_smul
      (algebraMap ℤ_[p] (polynomialRing p 1) (n + 1))
      (show KaehlerDifferential.DeRham.form ℤ_[p]
        (polynomialRing p 1) 1 from monomialOneForm p n)
  rw [hsmul]
  unfold KaehlerDifferential.DeRham.exact monomialOneForm
  rw [KaehlerDifferential.DeRham.toExterior_basic,
    KaehlerDifferential.DeRham.toExterior_basic]
  simp [DifferentialOperator.DeRham.basicForm, DifferentialOperator.DeRham.exactForm,
    Derivation.leibniz_pow]
  have hcastB : (↑n + 1 : polynomialRing p 1) =
      (↑(n + 1) : polynomialRing p 1) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hcastB, Nat.cast_smul_eq_nsmul]
  rfl

/-- The cokernel of the completed line differential `D → Ω¹_D`. -/
abbrev lineCoker (p : ℕ) [Fact p.Prime] : Type :=
  completedForm p 1 1 ⧸ LinearMap.range (completedDifferential p 1 0)


/-- For `r = 1`, degree-one homology is the cokernel of the line differential. -/
theorem lineHomology_equiv_coker (p : ℕ) [Fact p.Prime] :
    IsIsomorphic ((completedDeRham p 1).homology 1) (ModuleCat.of ℤ_[p] (lineCoker p)) := sorry

/-- The summand `ℤ_[p] / nℤ_[p]` for `n > 0`. -/
abbrev torsionComponent (p : ℕ) [Fact p.Prime] (n : {k : ℕ // 0 < k}) : Type :=
  ℤ_[p] ⧸ Submodule.span ℤ_[p] {(n.1 : ℤ_[p])}


/-- The direct sum `⨁_{n > 0} ℤ_[p] / nℤ_[p]` that embeds into the line cokernel. -/
abbrev torsionSummand (p : ℕ) [Fact p.Prime] : Type :=
  DirectSum {k : ℕ // 0 < k} (torsionComponent p)


/-- The class of `x^{n-1} dx` in the line cokernel. -/
def torsionGenerator (p n : ℕ) [Fact p.Prime] : lineCoker p :=
  Submodule.Quotient.mk
    (AdicCompletion.of (Ideal.span {(p : ℤ_[p])}) (term ℤ_[p] (polynomialRing p 1) 1 : Type)
      (monomialOneForm p (n - 1)))


/-- The class of `x^{n-1} dx` is killed by `n`. -/
theorem torsionGenerator_n_smul (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    n • torsionGenerator p n = 0 := by
  change n • Submodule.Quotient.mk
    (AdicCompletion.of (Ideal.span {(p : ℤ_[p])})
      (term ℤ_[p] (polynomialRing p 1) 1 : Type) (monomialOneForm p (n - 1))) = 0
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨AdicCompletion.of (Ideal.span {(p : ℤ_[p])})
      (term ℤ_[p] (polynomialRing p 1) 0 : Type) (powerZeroForm p n), ?_⟩
  have h := lineDifferential_monomial p (n - 1)
  simp only [Nat.sub_add_cancel hn] at h
  have hcast : ((n - 1 : ℕ) : ℤ_[p]) + (1 : ℤ_[p]) = (n : ℤ_[p]) := by
    change ((n - 1 : ℕ) : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) = (n : ℤ_[p])
    rw [← Nat.cast_add, Nat.sub_add_cancel hn]
  rw [hcast] at h
  exact h

/-- The classes of `x^{n-1} dx` assemble to an injection of `⨁_{n > 0} ℤ_[p] / n`. -/
theorem exists_injective_torsionSummand (p : ℕ) [Fact p.Prime] :
    ∃ f : torsionSummand p →ₗ[ℤ_[p]] lineCoker p, Function.Injective f := sorry

/-- Coefficient of `x^n dx` in `ω = ∑_{e > 0} p^e x^{p^{2e}-1} dx`. -/
def omegaCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  Finset.sum (Finset.range (n + 2)) fun e ↦
    if n + 1 = p ^ (2 * e) ∧ 0 < e then (p : ℤ_[p]) ^ e else 0

/-- On the support of `ω`, the coefficient of `x^{p^{2e}-1} dx` is `p^e`. -/
theorem omegaCoeff_apply (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    omegaCoeff p (p ^ (2 * e) - 1) = (p : ℤ_[p]) ^ e := by
  classical
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpow_pos : 1 ≤ p ^ (2 * e) := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hp)
  have he_lt : e < p ^ (2 * e) + 1 := by
    have h₁ : e < p ^ e := Nat.lt_pow_self hp
    have h₂ : p ^ e ≤ p ^ (2 * e) := by
      exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) (by omega)
    omega
  have he_mem : e ∈ Finset.range (p ^ (2 * e) - 1 + 2) := by
    rw [Finset.mem_range]
    omega
  rw [omegaCoeff, Finset.sum_eq_single e]
  · simp [Nat.sub_add_cancel hpow_pos, he]
  · intro b hb hbe
    simp only [Nat.sub_add_cancel hpow_pos]
    by_cases hbpos : 0 < b
    · by_cases hEq : p ^ (2 * e) = p ^ (2 * b)
      · exfalso
        apply hbe
        have hExp : 2 * e = 2 * b :=
          (Nat.pow_right_injective (show 2 ≤ p by omega)) hEq
        omega
      · simp [hEq, hbpos]
    · simp [hbpos]
  · intro hne
    exact False.elim (hne he_mem)

/-- Partial sums of `ω = ∑_{e > 0} p^e x^{p^{2e}-1} dx`. -/
def omegaPartial (p : ℕ) [Fact p.Prime] (N : ℕ) : term ℤ_[p] (polynomialRing p 1) 1 :=
  Finset.sum (Finset.range N) fun e ↦
    (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (2 * (e + 1)) - 1)

/-- Successive partial sums of `ω` are congruent modulo `p^N`. -/
theorem omegaPartial_succ (p : ℕ) [Fact p.Prime] (N : ℕ) :
    omegaPartial p N ≡ omegaPartial p (N + 1)
      [SMOD (Ideal.span {(p : ℤ_[p])} ^ N • ⊤ :
        Submodule ℤ_[p] (term ℤ_[p] (polynomialRing p 1) 1 : Type))] := by
  rw [SModEq.sub_mem]
  change (Finset.sum (Finset.range N) (fun e ↦
      (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (2 * (e + 1)) - 1))) -
      Finset.sum (Finset.range (N + 1)) (fun e ↦
        (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (2 * (e + 1)) - 1)) ∈ _
  rw [Finset.sum_range_succ]
  have hpN : (p : ℤ_[p]) ^ (N + 1) ∈ (Ideal.span {(p : ℤ_[p])}) ^ N := by
    exact (Ideal.pow_le_pow_right (Nat.le_succ N))
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) (N + 1))
  have hmem := Submodule.smul_mem_smul hpN
    (Submodule.mem_top : monomialOneForm p (p ^ (2 * (N + 1)) - 1) ∈
      (⊤ : Submodule ℤ_[p] (term ℤ_[p] (polynomialRing p 1) 1 : Type)))
  simpa [sub_eq_add_neg, add_assoc] using Submodule.neg_mem _ hmem

/-- The completed sparse form `ω = ∑_{e > 0} p^e x^{p^{2e}-1} dx`. -/
def omega (p : ℕ) [Fact p.Prime] : completedForm p 1 1 :=
  AdicCompletion.mk (Ideal.span {(p : ℤ_[p])}) _
    (AdicCompletion.AdicCauchySequence.mk _ _ (omegaPartial p) (omegaPartial_succ p))

/-- The class of the completed form `ω` modulo exact forms. -/
def omegaClass (p : ℕ) [Fact p.Prime] : lineCoker p :=
  Submodule.Quotient.mk (omega p)

/-- The completed class of `ω` has infinite additive order. -/
theorem omega_not_isOfFinAddOrder (p : ℕ) [Fact p.Prime] :
    ¬ IsOfFinAddOrder (omegaClass p) := sorry

/-- Coefficient of `x^n dx` in `η = ∑_{e > 0} p^e x^{p^e-1} dx`. -/
def etaCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  Finset.sum (Finset.range (n + 2)) fun e ↦
    if n + 1 = p ^ e ∧ 0 < e then (p : ℤ_[p]) ^ e else 0

/-- On the support of `η`, the coefficient of `x^{p^e-1} dx` is `p^e`. -/
theorem etaCoeff_apply (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    etaCoeff p (p ^ e - 1) = (p : ℤ_[p]) ^ e := by
  classical
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpow_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hp)
  have he_lt : e < p ^ e + 1 := by
    have h₁ : e < p ^ e := Nat.lt_pow_self hp
    omega
  have he_mem : e ∈ Finset.range (p ^ e - 1 + 2) := by
    rw [Finset.mem_range]
    omega
  rw [etaCoeff, Finset.sum_eq_single e]
  · simp [Nat.sub_add_cancel hpow_pos, he]
  · intro b hb hbe
    simp only [Nat.sub_add_cancel hpow_pos]
    by_cases hbpos : 0 < b
    · by_cases hEq : p ^ e = p ^ b
      · exfalso
        apply hbe
        have hExp : e = b :=
          (Nat.pow_right_injective (show 2 ≤ p by omega)) hEq
        omega
      · simp [hEq, hbpos]
    · simp [hbpos]
  · intro hne
    exact False.elim (hne he_mem)

/-- Partial sums of `η = ∑_{e > 0} p^e x^{p^e-1} dx`. -/
def etaPartial (p : ℕ) [Fact p.Prime] (N : ℕ) : term ℤ_[p] (polynomialRing p 1) 1 :=
  Finset.sum (Finset.range N) fun e ↦
    (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (e + 1) - 1)

/-- Successive partial sums of `η` are congruent modulo `p^N`. -/
theorem etaPartial_succ (p : ℕ) [Fact p.Prime] (N : ℕ) :
    etaPartial p N ≡ etaPartial p (N + 1)
      [SMOD (Ideal.span {(p : ℤ_[p])} ^ N • ⊤ :
        Submodule ℤ_[p] (term ℤ_[p] (polynomialRing p 1) 1 : Type))] := by
  rw [SModEq.sub_mem]
  change (Finset.sum (Finset.range N) (fun e ↦
      (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (e + 1) - 1))) -
      Finset.sum (Finset.range (N + 1)) (fun e ↦
        (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (e + 1) - 1)) ∈ _
  rw [Finset.sum_range_succ]
  have hpN : (p : ℤ_[p]) ^ (N + 1) ∈ (Ideal.span {(p : ℤ_[p])}) ^ N := by
    exact (Ideal.pow_le_pow_right (Nat.le_succ N))
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) (N + 1))
  have hmem := Submodule.smul_mem_smul hpN
    (Submodule.mem_top : monomialOneForm p (p ^ (N + 1) - 1) ∈
      (⊤ : Submodule ℤ_[p] (term ℤ_[p] (polynomialRing p 1) 1 : Type)))
  simpa [sub_eq_add_neg, add_assoc] using Submodule.neg_mem _ hmem

/-- The completed sparse form `η = ∑_{e > 0} p^e x^{p^e-1} dx`. -/
def eta (p : ℕ) [Fact p.Prime] : completedForm p 1 1 :=
  AdicCompletion.mk (Ideal.span {(p : ℤ_[p])}) _
    (AdicCompletion.AdicCauchySequence.mk _ _ (etaPartial p) (etaPartial_succ p))

/-- The class of the completed form `η` modulo exact forms. -/
def etaClass (p : ℕ) [Fact p.Prime] : lineCoker p :=
  Submodule.Quotient.mk (eta p)

/-- Finite `p^t`-root tail `∑_{e = t+1}^{N} p^{e-t} x^{p^e-1} dx` of `η`. -/
def etaRootPartial (p : ℕ) [Fact p.Prime] (t N : ℕ) :
    term ℤ_[p] (polynomialRing p 1) 1 :=
  Finset.sum (Finset.range (N + 1)) fun e ↦
    if t + 1 ≤ e then (p : ℤ_[p]) ^ (e - t) • monomialOneForm p (p ^ e - 1) else 0


/-- Reindexed scaled tails of `η` are congruent successively modulo `p^N`. -/
theorem etaRootPartial_succ (p t N : ℕ) [Fact p.Prime] :
    etaRootPartial p t (t + N) ≡ etaRootPartial p t (t + (N + 1))
      [SMOD (Ideal.span {(p : ℤ_[p])} ^ N • ⊤ :
        Submodule ℤ_[p] (term ℤ_[p] (polynomialRing p 1) 1 : Type))] := by
  rw [SModEq.sub_mem]
  change (Finset.sum (Finset.range (t + N + 1)) (fun e ↦
      if t + 1 ≤ e then (p : ℤ_[p]) ^ (e - t) • monomialOneForm p (p ^ e - 1) else 0)) -
      Finset.sum (Finset.range (t + (N + 1) + 1)) (fun e ↦
        if t + 1 ≤ e then (p : ℤ_[p]) ^ (e - t) • monomialOneForm p (p ^ e - 1) else 0) ∈ _
  have hrange : t + (N + 1) + 1 = (t + N + 1) + 1 := by omega
  rw [hrange]
  nth_rewrite 2 [Finset.sum_range_succ]
  have hcond : t + 1 ≤ t + N + 1 := by omega
  rw [if_pos hcond]
  have hsub : t + N + 1 - t = N + 1 := by omega
  rw [hsub]
  have hpN : (p : ℤ_[p]) ^ (N + 1) ∈ (Ideal.span {(p : ℤ_[p])}) ^ N := by
    exact (Ideal.pow_le_pow_right (Nat.le_succ N))
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) (N + 1))
  have hmem : (p : ℤ_[p]) ^ (N + 1) • monomialOneForm p (p ^ (t + N + 1) - 1) ∈
      (Ideal.span {(p : ℤ_[p])}) ^ N •
        (⊤ : Submodule ℤ_[p] (term ℤ_[p] (polynomialRing p 1) 1 : Type)) :=
    Submodule.smul_mem_smul hpN Submodule.mem_top
  -- The new summand is the term with index `t + N + 1`.
  simpa [sub_eq_add_neg, add_assoc] using Submodule.neg_mem _ hmem

/-- The completed tail of `η` beyond index `t`, divided termwise by `p^t`. -/
def etaRoot (p t : ℕ) [Fact p.Prime] : completedForm p 1 1 :=
  AdicCompletion.mk (Ideal.span {(p : ℤ_[p])}) _
    (AdicCompletion.AdicCauchySequence.mk _ _
      (fun N ↦ etaRootPartial p t (t + N)) (fun N ↦ etaRootPartial_succ p t N))

/-- The head of `η` is exact, so the class of a partial sum is `p^t` times the tail. -/
theorem eta_class_mem_smul (p t N : ℕ) [Fact p.Prime] (ht : 0 < t) (hN : t ≤ N) :
    AdicCompletion.of (Ideal.span {(p : ℤ_[p])}) _ (etaPartial p N) -
        (p : ℤ_[p]) ^ t • AdicCompletion.of (Ideal.span {(p : ℤ_[p])}) _ (etaRootPartial p t N) ∈
      LinearMap.range (completedDifferential p 1 0) := sorry

/-- The class of `η` is `p^t` times its completed root-tail class for every `t`. -/
theorem etaClass_eq_smul (p t : ℕ) [Fact p.Prime] :
    etaClass p = (p : ℤ_[p]) ^ t •
      (Submodule.Quotient.mk (etaRoot p t) : lineCoker p) := sorry

/-- The completed form `η` is not exact. -/
theorem eta_not_mem_range (p : ℕ) [Fact p.Prime] :
    eta p ∉ LinearMap.range (completedDifferential p 1 0) := sorry

/-- No positive integer annihilates the completed class of `η`. -/
theorem etaClass_nsmul_ne_zero (p m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    m • etaClass p ≠ 0 := sorry

/-- Partial sums of the would-be primitive `a + ∑_{e > 0} x^{p^e}`. -/
def etaPrimitivePartial (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (N : ℕ) : polynomialRing p 1 :=
  MvPolynomial.C a +
    Finset.sum (Finset.range N) fun e ↦ MvPolynomial.X (0 : Fin 1) ^ (p ^ (e + 1))

/-- `a + ∑_{e > 0} x^{p^e}` is not a p-adic Cauchy sequence in `P`. -/
theorem etaPrimitive_not_adicCauchy (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    ¬ AdicCompletion.IsAdicCauchy (Ideal.span {(p : ℤ_[p])}) (polynomialRing p 1)
        (fun N ↦ etaPrimitivePartial p a N) := sorry


/-- Positive-dimensional top homology of the completed polynomial de Rham complex is
not separated for the `p`-adic filtration. -/
theorem homology_top_not_hausdorff (p r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    ¬ IsHausdorff (Ideal.span {(p : ℤ_[p])})
      ((completedDeRham p r).homology r : Type) := sorry

/-- The class of `η` is the image of one under an injective `ℤ_[p]`-linear map from `ℚ_[p]`
to the cokernel of the completed line differential. -/
theorem existsInjectivePadicRat (p : ℕ) [Fact p.Prime] :
    ∃ f : ℚ_[p] →ₗ[ℤ_[p]] lineCoker p, Function.Injective f ∧ f 1 = etaClass p := sorry

end PadicPolynomial
