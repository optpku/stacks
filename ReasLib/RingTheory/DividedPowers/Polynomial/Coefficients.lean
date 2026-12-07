module

public import ReasLib.RingTheory.DividedPowers.Polynomial
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

@[expose] public section

/-!
# Multivariable divided-power coefficients

The forward maps below are the specified sums of products of formal divided powers.
Their inverses are the unique inverses of these maps, not inverses of a spanning map
chosen without injectivity. The scalar `IsIso` obligation is the remaining D1 proof debt;
the module version follows by tensoring it with the actual coefficient module.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace DPPolynomial.Coefficients

variable (R : Type u) [CommRing R] (κ : Type v)

/-- A multidegree has finite support, even for an infinite variable family. -/
abbrev MultiIndex := κ →₀ ℕ

/-- The specified divided-power monomial, including the constant monomial at zero. -/
def monomial (K : MultiIndex κ) : DPPolynomial R κ :=
  K.prod fun i n ↦ DPPolynomial.dp R n i

/-- Synthesis is the actual finite sum `∑ c_K • ∏ X_i^[K_i]`. -/
def synthesis : (MultiIndex κ →₀ R) →ₗ[R] DPPolynomial R κ :=
  Finsupp.lsum R fun K ↦ (LinearMap.id : R →ₗ[R] R).smulRight (monomial R κ K)

@[simp] theorem synthesis_single (K : MultiIndex κ) (r : R) :
    synthesis R κ (Finsupp.single K r) = r • monomial R κ K := by
  simp [synthesis]

/-- The specified monomial synthesis, as a morphism of modules. -/
def synthesisHom : ModuleCat.of R (MultiIndex κ →₀ R) ⟶
    ModuleCat.of R (DPPolynomial R κ) := ModuleCat.ofHom (synthesis R κ)

/-- Every divided-power polynomial is a finite linear combination of the specified monomials. -/
theorem synthesis_surjective : Function.Surjective (synthesis R κ) := by
  have hv : Submodule.span R (Set.range fun i : κ ↦ (Finsupp.single i 1 : κ →₀ R)) = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | single i r =>
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)
  have hs : Submodule.span R (Set.range (monomial R κ)) = ⊤ :=
    DividedPowerAlgebra.submodule_span_prod_dp_eq_top hv
  rw [← LinearMap.range_eq_top]
  refine le_antisymm le_top ?_
  rw [← hs]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨K, rfl⟩
  exact ⟨Finsupp.single K 1, by simp⟩

/-- Multivariable divided-power monomials form a basis, over every commutative ring. -/
theorem synthesisHom_isIso : IsIso (synthesisHom R κ) := sorry

/-- Coefficients are the unique inverse of the specified synthesis map (D1). -/
def coefficients : DPPolynomial R κ →ₗ[R] (MultiIndex κ →₀ R) :=
  letI := synthesisHom_isIso R κ
  (inv (synthesisHom R κ)).hom

@[simp] theorem coefficients_synthesis (c : MultiIndex κ →₀ R) :
    coefficients R κ (synthesis R κ c) = c := by
  letI := synthesisHom_isIso R κ
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (synthesisHom R κ)) c

@[simp] theorem synthesis_coefficients (f : DPPolynomial R κ) :
    synthesis R κ (coefficients R κ f) = f := by
  letI := synthesisHom_isIso R κ
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (synthesisHom R κ)) f

/-- The coefficient family of a specified scalar monomial is the expected singleton. -/
@[simp] theorem coefficients_smul_monomial (K : MultiIndex κ) (r : R) :
    coefficients R κ (r • monomial R κ K) = Finsupp.single K r := by
  rw [← synthesis_single, coefficients_synthesis]

/-- Coefficient extraction at a specified multidegree. -/
def coeff (K : MultiIndex κ) : DPPolynomial R κ →ₗ[R] R :=
  (Finsupp.lapply K).comp (coefficients R κ)

variable (M : Type (max u w)) [AddCommGroup M] [Module R M]

/-- Synthesis with actual module coefficients, in the actual scalar-extension tensor product. -/
def moduleSynthesis : (MultiIndex κ →₀ M) →ₗ[R] M ⊗[R] DPPolynomial R κ :=
  Finsupp.lsum R fun K ↦ (TensorProduct.mk R M (DPPolynomial R κ)).flip (monomial R κ K)

@[simp] theorem moduleSynthesis_single (K : MultiIndex κ) (m : M) :
    moduleSynthesis R κ M (Finsupp.single K m) = m ⊗ₜ[R] monomial R κ K := by
  simp [moduleSynthesis]

/-- The specified synthesis with module coefficients, bundled in `ModuleCat`. -/
def moduleSynthesisHom : ModuleCat.of R (MultiIndex κ →₀ M) ⟶
    ModuleCat.of R (M ⊗[R] DPPolynomial R κ) := ModuleCat.ofHom (moduleSynthesis R κ M)

/-- Tensoring the monomial decomposition requires no flatness or finiteness of `M`. -/
theorem moduleSynthesisHom_isIso : IsIso (moduleSynthesisHom R κ M) := by
  classical
  letI := synthesisHom_isIso R κ
  let e : (MultiIndex κ →₀ M) ≃ₗ[R] M ⊗[R] DPPolynomial R κ :=
    (TensorProduct.finsuppScalarRight R R M (MultiIndex κ)).symm ≪≫ₗ
      (asIso (synthesisHom R κ)).toLinearEquiv.lTensor M
  have he : e.toLinearMap = moduleSynthesis R κ M := by
    ext K m
    change e (Finsupp.single K m) = _
    dsimp only [e, LinearEquiv.trans_apply]
    rw [TensorProduct.finsuppScalarRight_symm_apply_single, LinearEquiv.lTensor_tmul]
    change m ⊗ₜ[R] synthesis R κ (Finsupp.single K 1) =
      moduleSynthesis R κ M (Finsupp.single K m)
    rw [synthesis_single, one_smul, moduleSynthesis_single]
  have hh : moduleSynthesisHom R κ M = e.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    exact he.symm
  rw [hh]
  infer_instance

/-- Module coefficients are the unique inverse of the specified tensor synthesis (D1). -/
def moduleCoefficients : (M ⊗[R] DPPolynomial R κ) →ₗ[R] (MultiIndex κ →₀ M) :=
  letI := moduleSynthesisHom_isIso R κ M
  (inv (moduleSynthesisHom R κ M)).hom

@[simp] theorem moduleCoefficients_synthesis (c : MultiIndex κ →₀ M) :
    moduleCoefficients R κ M (moduleSynthesis R κ M c) = c := by
  letI := moduleSynthesisHom_isIso R κ M
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (moduleSynthesisHom R κ M)) c

@[simp] theorem moduleSynthesis_coefficients (x : M ⊗[R] DPPolynomial R κ) :
    moduleSynthesis R κ M (moduleCoefficients R κ M x) = x := by
  letI := moduleSynthesisHom_isIso R κ M
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (moduleSynthesisHom R κ M)) x

/-- A specified pure monomial tensor has precisely its specified module coefficient. -/
@[simp] theorem moduleCoefficients_tmul_monomial (K : MultiIndex κ) (m : M) :
    moduleCoefficients R κ M (m ⊗ₜ[R] monomial R κ K) = Finsupp.single K m := by
  rw [← moduleSynthesis_single, moduleCoefficients_synthesis]

/-- The actual finite monomial expansion, with coefficients in the actual module. -/
theorem moduleExpansion (x : M ⊗[R] DPPolynomial R κ) :
    (moduleCoefficients R κ M x).sum (fun K m ↦ m ⊗ₜ[R] monomial R κ K) = x := by
  exact moduleSynthesis_coefficients R κ M x

/-- A tensor is determined by all its module coefficients. -/
theorem moduleCoefficients_injective : Function.Injective (moduleCoefficients R κ M) :=
  Function.LeftInverse.injective (moduleSynthesis_coefficients R κ M)

/-- Extract one actual module coefficient. -/
def moduleCoeff (K : MultiIndex κ) : (M ⊗[R] DPPolynomial R κ) →ₗ[R] M :=
  (Finsupp.lapply K).comp (moduleCoefficients R κ M)

end DPPolynomial.Coefficients
