module

public import ReasLib.RingTheory.DividedPowers.Polynomial.Coefficients
public import ReasLib.RingTheory.AdicCompletion.Nat
public import Mathlib.RingTheory.AdicCompletion.Functoriality

@[expose] public section

universe u

noncomputable section

namespace DPPolynomial.Completion

variable (p : ℕ) (R : Type u) [CommRing R] (κ : Type u)

/-- Extend each coefficient of a finitely supported variable family to the completion. -/
noncomputable def coefficientLinear : (κ →₀ R) →ₗ[R] κ →₀ AdicCompletion.Nat.ring p R :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R (AdicCompletion.Nat.ring p R))

/-- Extend coefficients of a divided-power polynomial to the completed coefficient ring. -/
noncomputable def coefficientMap :
    DPPolynomial R κ →+* DPPolynomial (AdicCompletion.Nat.ring p R) κ :=
  (DividedPowerAlgebra.map (AdicCompletion.Nat.ring p R) (coefficientLinear p R κ)).toRingHom

/-- Coefficient extension sends a constant to its canonical completed coefficient. -/
theorem coefficientMap_algebraMap (r : R) :
    coefficientMap p R κ (algebraMap R (DPPolynomial R κ) r) =
      algebraMap (AdicCompletion.Nat.ring p R)
        (DPPolynomial (AdicCompletion.Nat.ring p R) κ) (AdicCompletion.of _ R r) := by
  exact (DividedPowerAlgebra.map (AdicCompletion.Nat.ring p R)
    (coefficientLinear p R κ)).commutes r

/-- Coefficient extension preserves each indexed divided-power variable. -/
theorem coefficientMap_X (i : κ) :
    coefficientMap p R κ (DPPolynomial.X R i) =
      DPPolynomial.X (AdicCompletion.Nat.ring p R) i := by
  change DividedPowerAlgebra.map _ _ (DividedPowerAlgebra.embed R _ _) = _
  rw [DividedPowerAlgebra.map_embed_apply]
  congr 1
  simp [coefficientLinear]

/-- Complete the concrete coefficient-extension map. -/
noncomputable def comparison :
    AdicCompletion.Nat.ring p (DPPolynomial R κ) →+*
      AdicCompletion.Nat.ring p (DPPolynomial (AdicCompletion.Nat.ring p R) κ) :=
  AdicCompletion.Nat.map p (coefficientMap p R κ)

/-- The polynomial ring modulo the `e`th scalar-power ideal. -/
abbrev Stage (e : ℕ) := DPPolynomial R κ ⧸ (Ideal.span {(p : DPPolynomial R κ)}) ^ e

/-- Evaluate a completed coefficient modulo `(p)^e`, then include it as a constant. -/
def stageCoefficient (e : ℕ) : AdicCompletion.Nat.ring p R →+* Stage p R κ e :=
  (principalPowerIdealQuotientMap (algebraMap R (DPPolynomial R κ))
    (p : R) (map_natCast _ p) e).comp
      (AdicCompletion.evalₐ (Ideal.span {(p : R)}) e).toRingHom

/-- Evaluate a formal divided power by its finite multinomial expansion. The formula
uses only original formal divided powers and finite-stage coefficient values. -/
def stageDpow (e n : ℕ) (m : κ →₀ AdicCompletion.Nat.ring p R) : Stage p R κ e :=
  open scoped Classical in
  (m.support.sym n).sum fun k ↦
    m.support.prod fun i ↦
      stageCoefficient p R κ e (m i) ^ (Multiset.count i k) *
        Ideal.Quotient.mk _ (DPPolynomial.dp R (Multiset.count i k) i)

/-- The explicit finite multinomial expansion satisfies the four defining relations of
the divided-power algebra: degree zero, scalars, products, and sums. -/
theorem stageDpow_relations (e : ℕ) :
    (∀ m, stageDpow p R κ e 0 m = 1) ∧
    (∀ n (r : AdicCompletion.Nat.ring p R) m,
      stageDpow p R κ e n (r • m) =
        stageCoefficient p R κ e r ^ n * stageDpow p R κ e n m) ∧
    (∀ n q m, stageDpow p R κ e n m * stageDpow p R κ e q m =
      ((n + q).choose n : Stage p R κ e) * stageDpow p R κ e (n + q) m) ∧
    (∀ n a b, stageDpow p R κ e n (a + b) =
      (Finset.antidiagonal n).sum fun k ↦
        stageDpow p R κ e k.1 a * stageDpow p R κ e k.2 b) := sorry

/-- Descend the explicit generator evaluation through the defining algebra relations.
This construction uses neither a chosen inverse nor quotient divided-power structures. -/
def stageEvaluation (e : ℕ) :
    DPPolynomial (AdicCompletion.Nat.ring p R) κ →+* Stage p R κ e := by
  letI : Algebra (AdicCompletion.Nat.ring p R) (Stage p R κ e) :=
    (stageCoefficient p R κ e).toAlgebra
  exact (DividedPowerAlgebra.lift' (f := fun nm ↦ stageDpow p R κ e nm.1 nm.2)
    (stageDpow_relations p R κ e).1
    (fun n r m ↦ by
      simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_pow] using
        (stageDpow_relations p R κ e).2.1 n r m)
    (fun n q m ↦ by
      simpa only [nsmul_eq_mul] using (stageDpow_relations p R κ e).2.2.1 n q m)
    (stageDpow_relations p R κ e).2.2.2).toRingHom

/-- Finite-stage evaluation kills the scalar-power relations in its source. -/
theorem stageEvaluation_kills (e : ℕ) :
    (Ideal.span {(p : DPPolynomial (AdicCompletion.Nat.ring p R) κ)}) ^ e ≤
      RingHom.ker (stageEvaluation p R κ e) := by
  rw [Ideal.span_singleton_pow, Ideal.span_le]
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  change stageEvaluation p R κ e ((p : DPPolynomial (AdicCompletion.Nat.ring p R) κ) ^ e) = 0
  rw [map_pow, map_natCast]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- Evaluate the `e`th quotient of completed-coefficient polynomials in the original
coefficient polynomial quotient. -/
def reverseEvaluation (e : ℕ) :
    AdicCompletion.Nat.ring p (DPPolynomial (AdicCompletion.Nat.ring p R) κ) →+*
      DPPolynomial R κ ⧸ (Ideal.span {(p : DPPolynomial R κ)}) ^ e :=
  (Ideal.Quotient.lift _ (stageEvaluation p R κ e)
    (fun x hx ↦ stageEvaluation_kills p R κ e hx)).comp
      (AdicCompletion.evalₐ
        (Ideal.span {(p : DPPolynomial (AdicCompletion.Nat.ring p R) κ)}) e).toRingHom

/-- These evaluations agree under reduction of the scalar-power exponent. -/
theorem reverseEvaluation_compat {m k : ℕ} (h : m ≤ k) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : DPPolynomial R κ)}) h).comp
      (reverseEvaluation p R κ k) = reverseEvaluation p R κ m := sorry

/-- The explicit reverse coefficient-completion comparison, assembled from finite stages. -/
def comparisonInverse :
    AdicCompletion.Nat.ring p (DPPolynomial (AdicCompletion.Nat.ring p R) κ) →+*
      AdicCompletion.Nat.ring p (DPPolynomial R κ) :=
  AdicCompletion.liftRingHom (Ideal.span {(p : DPPolynomial R κ)})
    (reverseEvaluation p R κ) (fun h ↦ reverseEvaluation_compat p R κ h)

/-- Reducing coefficients stage by stage reverses completed coefficient extension. -/
theorem comparisonInverse_comparison (x : AdicCompletion.Nat.ring p (DPPolynomial R κ)) :
    comparisonInverse p R κ (comparison p R κ x) = x := sorry

/-- Completed coefficient extension reverses the finite-stage evaluation construction. -/
theorem comparison_comparisonInverse
    (x : AdicCompletion.Nat.ring p (DPPolynomial (AdicCompletion.Nat.ring p R) κ)) :
    comparison p R κ (comparisonInverse p R κ x) = x := sorry

/-- Completing the coefficients before completing the divided-power polynomial algebra
does not change the completed ring, for an arbitrary variable family. -/
theorem comparison_bijective : Function.Bijective (comparison p R κ) :=
  ⟨Function.LeftInverse.injective (comparisonInverse_comparison p R κ),
    Function.RightInverse.surjective (comparison_comparisonInverse p R κ)⟩

end DPPolynomial.Completion


namespace DPPolynomial.Completion

open scoped TensorProduct
open DPPolynomial.Coefficients

universe v w

variable (R : Type u) [CommRing R] (κ : Type v)
variable (M : Type (max u w)) [AddCommGroup M] [Module R M]

/-- The actual completed scalar extension of `M` to divided-power polynomials.
For the crystalline application take `R = D` and the actual coefficient module `M`.
An arbitrary ideal is allowed; the scalar-adic case is `I = Ideal.span {(p : R)}`. -/
abbrev ModuleCompletion (I : Ideal R) := AdicCompletion I (M ⊗[R] DPPolynomial R κ)

/-- Reduction of a finite coefficient family, without choosing representatives or support. -/
def reduceCoefficients (J : Ideal R) :
    (MultiIndex κ →₀ M) →ₗ[R] MultiIndex κ →₀ (M ⧸ (J • ⊤ : Submodule R M)) :=
  Finsupp.mapRange.linearMap (Submodule.mkQ (J • ⊤ : Submodule R M))

/-- Coefficient reduction kills the scalar ideal on the finite direct sum. -/
theorem reduceCoefficients_kills (J : Ideal R) :
    (J • ⊤ : Submodule R (MultiIndex κ →₀ M)) ≤
      LinearMap.ker (reduceCoefficients R κ M J) := by
  intro x hx
  refine Submodule.smul_induction_on hx (fun r hr x _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · change reduceCoefficients R κ M J (r • x) = 0
    ext K
    change Submodule.Quotient.mk (r • x K) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_smul hr Submodule.mem_top)
  · change reduceCoefficients R κ M J (x + y) = 0
    rw [map_add, hx, hy, add_zero]

/-- Pass from a quotient of the finite direct sum to finite families of quotient coefficients. -/
def quotientCoefficients (J : Ideal R) :
    ((MultiIndex κ →₀ M) ⧸ (J • ⊤ : Submodule R (MultiIndex κ →₀ M))) →ₗ[R]
      MultiIndex κ →₀ (M ⧸ (J • ⊤ : Submodule R M)) :=
  Submodule.liftQ _ (reduceCoefficients R κ M J) (reduceCoefficients_kills R κ M J)

/-- Finite-support multivariable coefficients at the `e`th quotient of the actual tensor.
The support may grow with `e`; no global finite-support assertion is made. -/
def moduleStageCoefficients (I : Ideal R) (e : ℕ) :
    ((M ⊗[R] DPPolynomial R κ) ⧸
      (I ^ e • ⊤ : Submodule R (M ⊗[R] DPPolynomial R κ))) →ₗ[R]
        MultiIndex κ →₀ (M ⧸ (I ^ e • ⊤ : Submodule R M)) :=
  (quotientCoefficients R κ M (I ^ e)).comp
    (((moduleCoefficients R κ M).reduceModIdeal (I ^ e)).restrictScalars R)

/-- The quotient extraction agrees with the actual finite monomial decomposition. -/
@[simp] theorem moduleStageCoefficients_mk (I : Ideal R) (e : ℕ)
    (x : M ⊗[R] DPPolynomial R κ) :
    moduleStageCoefficients R κ M I e (Submodule.Quotient.mk x) =
      reduceCoefficients R κ M (I ^ e) (moduleCoefficients R κ M x) := rfl

/-- Quotient coefficients determine the quotient tensor, not just a spanning expansion. -/
theorem moduleStageCoefficients_injective (I : Ideal R) (e : ℕ) :
    Function.Injective (moduleStageCoefficients R κ M I e) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro q hq
  change q = 0
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    have hc : ∀ K, moduleCoefficients R κ M x K ∈
        (I ^ e • ⊤ : Submodule R M) := by
      intro K
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact congrArg (fun c ↦ c K) hq
    have hcs : moduleCoefficients R κ M x ∈
        (I ^ e • ⊤ : Submodule R (MultiIndex κ →₀ M)) := by
      rw [← Finsupp.sum_single (moduleCoefficients R κ M x)]
      apply Submodule.sum_mem
      intro K _
      refine Submodule.smul_induction_on (hc K)
        (fun r hr m _ ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [← Finsupp.smul_single]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · rw [Finsupp.single_add]
        exact Submodule.add_mem _ ha hb
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← moduleSynthesis_coefficients R κ M x]
    refine Submodule.smul_induction_on hcs
      (fun r hr c _ ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- Every finite family of quotient coefficients is realized in the quotient tensor. -/
theorem moduleStageCoefficients_surjective (I : Ideal R) (e : ℕ) :
    Function.Surjective (moduleStageCoefficients R κ M I e) := by
  intro c
  obtain ⟨d, hd⟩ := Finsupp.mapRange_surjective
    (Submodule.mkQ (I ^ e • ⊤ : Submodule R M)) (map_zero _)
    (Submodule.mkQ_surjective _) c
  refine ⟨Submodule.Quotient.mk (moduleSynthesis R κ M d), ?_⟩
  rw [moduleStageCoefficients_mk, moduleCoefficients_synthesis]
  exact hd

/-- Each completed tensor has a specified finite coefficient family at every quotient level. -/
def completedModuleStageCoefficients (I : Ideal R) (e : ℕ) :
    ModuleCompletion R κ M I →ₗ[R]
      MultiIndex κ →₀ (M ⧸ (I ^ e • ⊤ : Submodule R M)) :=
  (moduleStageCoefficients R κ M I e).comp
    (AdicCompletion.eval I (M ⊗[R] DPPolynomial R κ) e)

/-- Individual Taylor coefficients take values in the completion of the actual module. -/
def completedModuleCoeff (I : Ideal R) (K : MultiIndex κ) :
    ModuleCompletion R κ M I →ₗ[AdicCompletion I R] AdicCompletion I M :=
  AdicCompletion.map I (moduleCoeff R κ M K)

/-- The finite quotient families are the reductions of the individual completed coefficients. -/
theorem completedModuleCoeff_eval (I : Ideal R) (e : ℕ)
    (K : MultiIndex κ) (x : ModuleCompletion R κ M I) :
    AdicCompletion.eval I M e (completedModuleCoeff R κ M I K x) =
      completedModuleStageCoefficients R κ M I e x K := by
  change ((moduleCoeff R κ M K).reduceModIdeal (I ^ e)) (x.val e) =
    moduleStageCoefficients R κ M I e (x.val e) K
  generalize x.val e = q
  induction q using Submodule.Quotient.induction_on with
  | _ y => rfl

/-- Only finitely many completed coefficients survive in any fixed quotient of `M`. -/
theorem completedModuleCoeff_finiteSupport (I : Ideal R) (e : ℕ)
    (x : ModuleCompletion R κ M I) :
    Set.Finite {K | AdicCompletion.eval I M e (completedModuleCoeff R κ M I K x) ≠ 0} := by
  apply (completedModuleStageCoefficients R κ M I e x).support.finite_toSet.subset
  intro K hK
  exact Finsupp.mem_support_iff.mpr (by simpa only [Set.mem_setOf_eq, completedModuleCoeff_eval] using hK)

/-- Coefficient families at different levels are compatible under the actual quotient maps. -/
theorem completedModuleStageCoefficients_compat (I : Ideal R) {a b : ℕ} (h : a ≤ b)
    (x : ModuleCompletion R κ M I) (K : MultiIndex κ) :
    AdicCompletion.transitionMap I M h (completedModuleStageCoefficients R κ M I b x K) =
      completedModuleStageCoefficients R κ M I a x K := by
  rw [← completedModuleCoeff_eval, ← completedModuleCoeff_eval]
  simpa only [AdicCompletion.eval_apply] using
    AdicCompletion.transitionMap_comp_eval_apply I M h (completedModuleCoeff R κ M I K x)

/-- The completed tensor is determined by its quotient-level finite coefficient families. -/
theorem completedModuleStageCoefficients_ext (I : Ideal R)
    {x y : ModuleCompletion R κ M I}
    (h : ∀ e, completedModuleStageCoefficients R κ M I e x =
      completedModuleStageCoefficients R κ M I e y) : x = y := by
  apply AdicCompletion.ext
  intro e
  exact moduleStageCoefficients_injective R κ M I e (h e)

end DPPolynomial.Completion
