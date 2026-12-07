module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.ExteriorPower.LeftTensor

/-!
# Koszul complexes of linear forms

This file owns the Koszul chain complex attached to a linear form on an arbitrary module.  The
finite-family presentation and regularity predicates live in separate leaves.

@stack 0622
@stack 0626
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory ExteriorAlgebra exteriorPower

variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]

/-- Contraction by a linear form lowers the exterior-power degree by one. -/
theorem contractLeft_mem_exteriorPower (φ : E →ₗ[R] R) (n : ℕ) (x : ExteriorAlgebra R E)
    (hx : x ∈ ⋀[R]^(n + 1) E) :
    CliffordAlgebra.contractLeft φ x ∈ ⋀[R]^n E := by
  have hgen : ∀ n (v : Fin (n + 1) → E),
      CliffordAlgebra.contractLeft φ (ExteriorAlgebra.ιMulti R (n + 1) v) ∈ ⋀[R]^n E := by
    intro n
    induction n with
    | zero =>
        intro v
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
          mul_one, CliffordAlgebra.contractLeft_ι]
        exact SetLike.algebraMap_mem_graded (fun i : ℕ => ⋀[R]^i E) _
    | succ n ih =>
        intro v
        rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul]
        apply Submodule.sub_mem
        · exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range R (n + 1)
            (Set.mem_range_self (Matrix.vecTail v)))
        · have he : ι R (v 0) ∈ ⋀[R]^1 E := by
            change ι R (v 0) ∈ (LinearMap.range (ι R)) ^ 1
            simpa using LinearMap.mem_range_self (ι R) (v 0)
          simpa only [Nat.add_comm 1 n] using
            (SetLike.mul_mem_graded he (ih (Matrix.vecTail v)))
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R (n + 1)] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      exact hgen n v
  | zero => simpa using (⋀[R]^n E).zero_mem
  | add y z hy hz ihy ihz => simpa only [map_add] using Submodule.add_mem _ ihy ihz
  | smul r y hy ih => simpa only [map_smul] using Submodule.smul_mem _ r ih

namespace CliffordAlgebra

/-- Contraction kills a pure exterior monomial when the linear form vanishes on every factor. -/
@[stacks 0622 "contraction vanishes on a zero family"]
theorem contractLeft_ιMulti_eq_zero
    (φ : E →ₗ[R] R) :
    ∀ {n : ℕ} (v : Fin n → E), (∀ k, φ (v k) = 0) →
      contractLeft φ (ExteriorAlgebra.ιMulti R n v) = 0 := by
  intro n
  induction n with
  | zero =>
      intro v hv
      simp
  | succ n ih =>
      intro v hv
      rw [ExteriorAlgebra.ιMulti_succ_apply, contractLeft_ι_mul]
      rw [hv 0, zero_smul, ih (Matrix.vecTail v) (fun k => hv k.succ)]
      simp

/-- Contraction by `φ` is the unique linear endomorphism of the exterior algebra that vanishes
on scalars and satisfies the odd Leibniz recursion on degree-one generators. -/
@[stacks 0622 "(2), uniqueness of the Koszul differential"]
theorem contractLeft_unique (φ : E →ₗ[R] R)
    (d : ExteriorAlgebra R E →ₗ[R] ExteriorAlgebra R E)
    (h_scalar : ∀ r : R, d (algebraMap R (ExteriorAlgebra R E) r) = 0)
    (h_generator : ∀ (e : E) (x : ExteriorAlgebra R E),
      d (ExteriorAlgebra.ι R e * x) =
        φ e • x - ExteriorAlgebra.ι R e * d x) :
    d = contractLeft φ := by
  apply LinearMap.ext
  intro x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simpa [h_scalar] using h_scalar r
  | add x y hx hy => simpa [map_add, hx, hy]
  | ι_mul e x hx =>
      rw [h_generator, contractLeft_ι_mul, hx]

end CliffordAlgebra

/-- The degree `n + 1` Koszul differential is contraction by `φ` restricted to exterior powers. -/
noncomputable def koszulDifferentialLinearMap (φ : E →ₗ[R] R) (n : ℕ) :
    ⋀[R]^(n + 1) E →ₗ[R] ⋀[R]^n E :=
  (CliffordAlgebra.contractLeft φ).restrict fun x hx ↦ contractLeft_mem_exteriorPower φ n x hx

/-- The degree `n + 1` differential of the Koszul complex of `φ`, as a morphism in `ModuleCat R`. -/
@[stacks 0622 "(2), Koszul differential"]
noncomputable abbrev koszulDifferential (φ : E →ₗ[R] R) (n : ℕ) :
    (ModuleCat.of R E).exteriorPower (n + 1) ⟶ (ModuleCat.of R E).exteriorPower n :=
  ModuleCat.ofHom (koszulDifferentialLinearMap φ n)

/-- Coercing the restricted Koszul differential to the exterior algebra recovers contraction. -/
@[simp]
theorem koszulDifferentialLinearMap_apply_coe
    (φ : E →ₗ[R] R) (n : ℕ) (x : ⋀[R]^(n + 1) E) :
    (koszulDifferentialLinearMap φ n x : ExteriorAlgebra R E) = CliffordAlgebra.contractLeft φ x := rfl

/-- On an exterior-power generator, the Koszul differential is the alternating deletion sum. -/
theorem koszulDifferentialLinearMap_apply_ιMulti_eq_sum
    (φ : E →ₗ[R] R) (n : ℕ) (v : Fin (n + 1) → E) :
    koszulDifferentialLinearMap φ n (exteriorPower.ιMulti R (n + 1) v) =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (k : ℕ) * φ (v k)) •
        exteriorPower.ιMulti R n (fun i ↦ v (Fin.succAbove k i)) := by
  induction n with
  | zero =>
      apply Subtype.ext
      change CliffordAlgebra.contractLeft φ (ExteriorAlgebra.ιMulti R 1 v) = _
      simp [ExteriorAlgebra.ιMulti_succ_apply, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
      have h := congrArg (fun x : ⋀[R]^n E => (x : ExteriorAlgebra R E))
        (ih (Matrix.vecTail v))
      apply Subtype.ext
      change CliffordAlgebra.contractLeft φ (ExteriorAlgebra.ιMulti R (n + 2) v) = _
      rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul]
      simp only [koszulDifferentialLinearMap_apply_coe, exteriorPower.ιMulti_apply_coe,
        Submodule.coe_sum, Submodule.coe_smul] at h
      rw [h]
      simp only [Submodule.coe_sum, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul,
        Fin.succAbove_zero, Fin.val_succ, pow_succ, mul_neg_one,
        neg_mul, neg_smul, Finset.sum_neg_distrib]
      rw [sub_eq_add_neg, Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_smul_comm, ExteriorAlgebra.ιMulti_succ_apply]
      congr 2
      congr 1
      funext i
      simp [Matrix.vecTail, Function.comp_def]

/-- The contraction differential agrees with the alternating construction on the same exterior
powers. Thus comparison of the underlying complexes uses the identity in each degree, while the
exterior multiplication and its contraction homotopy remain available on the original model. -/
theorem koszulDifferentialLinearMap_eq_alternatizeUncurryFin
    (φ : E →ₗ[R] R) (n : ℕ) :
    koszulDifferentialLinearMap φ n =
      exteriorPower.alternatingMapLinearEquiv
        (AlternatingMap.alternatizeUncurryFin
          (φ.smulRight (exteriorPower.ιMulti R n))) := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    koszulDifferentialLinearMap_apply_ιMulti_eq_sum,
    AlternatingMap.alternatizeUncurryFin_apply, LinearMap.smulRight_apply,
    AlternatingMap.smul_apply, mul_smul, ← Int.cast_smul_eq_zsmul R,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- Consecutive Koszul differentials compose to zero. -/
theorem koszulDifferential_sq (φ : E →ₗ[R] R) (n : ℕ) :
    koszulDifferential φ (n + 1) ≫ koszulDifferential φ n =
      (0 : (ModuleCat.of R E).exteriorPower (n + 2) ⟶ (ModuleCat.of R E).exteriorPower n) := by
  apply ModuleCat.hom_ext
  ext x
  apply Subtype.ext
  change CliffordAlgebra.contractLeft φ
      (CliffordAlgebra.contractLeft φ (show ⋀[R]^(n + 2) E from x).val) = 0
  rw [CliffordAlgebra.contractLeft_contractLeft]

/-- The Koszul chain complex attached to an `R`-linear form `φ : E →ₗ[R] R`. -/
@[stacks 0622 "Koszul complex of a linear form"]
noncomputable abbrev koszulComplex (φ : E →ₗ[R] R) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of ((ModuleCat.of R E).exteriorPower)
    (koszulDifferential φ)
    (koszulDifferential_sq φ)

/-- Left exterior multiplication by `e` on homogeneous exterior powers. -/
@[stacks 0622 "left exterior multiplication in the Koszul complex"]
noncomputable abbrev koszulLeftWedge (e : E) (n : ℕ) :
    ⋀[R]^n E →ₗ[R] ⋀[R]^(n + 1) E :=
  exteriorPower.leftWedge e n

namespace KoszulComplex

/-- The degree `n` term of a Koszul complex is the `n`th exterior power. -/
@[simp, stacks 0622 "(1), Koszul complex term"]
theorem X (φ : E →ₗ[R] R) (n : ℕ) :
    (koszulComplex φ).X n = (ModuleCat.of R E).exteriorPower n := rfl

/-- Left exterior multiplication as a morphism between the actual terms of the Koszul complex. -/
@[stacks 0626 "left-wedge morphism on Koszul-complex terms"]
noncomputable def leftWedge (e : E) (n : ℕ) :
    (ModuleCat.of R E).exteriorPower n ⟶ (ModuleCat.of R E).exteriorPower (n + 1) :=
  ModuleCat.ofHom (koszulLeftWedge e n)

/-- The underlying linear map of the categorical left-wedge morphism. -/
@[simp]
theorem leftWedge_hom (e : E) (n : ℕ) :
    (leftWedge (R := R) e n).hom = koszulLeftWedge (R := R) e n := rfl

end KoszulComplex

/-- Left wedge sends an exterior-power generator to the generator with `e` prepended. -/
@[simp]
theorem koszulLeftWedge_apply_ιMulti (e : E) (n : ℕ) (x : Fin n → E) :
    koszulLeftWedge e n (exteriorPower.ιMulti R n x) =
      exteriorPower.ιMulti R (n + 1) (Matrix.vecCons e x) := by
  unfold koszulLeftWedge exteriorPower.leftWedge exteriorPower.leftTensorMap
  simp [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

/-- Coercing a left wedge to the exterior algebra is multiplication by the degree-one generator. -/
@[simp]
theorem koszulLeftWedge_apply_coe (e : E) (n : ℕ) (x : ⋀[R]^n E) :
    (koszulLeftWedge e n x : ExteriorAlgebra R E) = ι R e * x := by
  have h : (Submodule.subtype (⋀[R]^(n + 1) E)).comp (koszulLeftWedge e n) =
      (LinearMap.mulLeft R (ι R e)).comp (Submodule.subtype (⋀[R]^n E)) := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, koszulLeftWedge_apply_ιMulti,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  exact LinearMap.congr_fun h x

namespace KoszulDifferential

/-- In degree one, contraction followed by the scalar exterior-power equivalence is the original
linear form. -/
@[stacks 0622 "(2), degree-one Koszul differential"]
theorem zero_oneEquiv (φ : E →ₗ[R] R) (v : E) :
    (exteriorPower.zeroEquiv R E)
        (koszulDifferentialLinearMap φ 0 ((exteriorPower.oneEquiv R E).symm v)) = φ v := by
  rw [show (exteriorPower.oneEquiv R E).symm v =
      exteriorPower.ιMulti R 1 (fun _ => v) from rfl]
  rw [koszulDifferentialLinearMap_apply_ιMulti_eq_sum]
  simp

/-- In degree zero, contraction after left wedge is multiplication by `φ e`. -/
@[stacks 0626 "degree-zero contraction-wedge relation"]
theorem comp_leftWedge_zero
    (φ : E →ₗ[R] R) (e : E) :
    (koszulDifferentialLinearMap φ 0).comp (koszulLeftWedge e 0) =
      (φ e) • (LinearMap.id : ⋀[R]^0 E →ₗ[R] ⋀[R]^0 E) := by
  apply exteriorPower.linearMap_ext
  ext v
  change CliffordAlgebra.contractLeft φ
      (koszulLeftWedge e 0 (exteriorPower.ιMulti R 0 v) : ExteriorAlgebra R E) =
    φ e • ExteriorAlgebra.ιMulti R 0 v
  rw [koszulLeftWedge_apply_coe]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Contraction and left wedge satisfy the standard Koszul homotopy relation in positive degree. -/
@[stacks 0626 "contraction-wedge homotopy relation"]
theorem comp_leftWedge_add_comp
    (φ : E →ₗ[R] R) (e : E) (n : ℕ) :
    (koszulDifferentialLinearMap φ (n + 1)).comp (koszulLeftWedge e (n + 1)) +
        (koszulLeftWedge e n).comp (koszulDifferentialLinearMap φ n) =
      (φ e) • (LinearMap.id : ⋀[R]^(n + 1) E →ₗ[R] ⋀[R]^(n + 1) E) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change CliffordAlgebra.contractLeft φ (koszulLeftWedge e (n + 1) x : ExteriorAlgebra R E) +
      (koszulLeftWedge e n (koszulDifferentialLinearMap φ n x) : ExteriorAlgebra R E) =
    φ e • (x : ExteriorAlgebra R E)
  rw [koszulLeftWedge_apply_coe, CliffordAlgebra.contractLeft_ι_mul,
    koszulLeftWedge_apply_coe, koszulDifferentialLinearMap_apply_coe, sub_add_cancel]

end KoszulDifferential

/-- The linear form on `E × R` given by `φ` on `E` and multiplication by `a` on `R`. -/
@[stacks 0622 "linear form after adjoining one Koszul element"]
noncomputable abbrev koszulCoprodScalarLinearMap (φ : E →ₗ[R] R) (a : R) :
    E × R →ₗ[R] R :=
  φ.coprod ((LinearMap.id : R →ₗ[R] R).smulRight a)

/-- Evaluate the coproduct linear form defining an appended scalar Koszul factor. -/
@[simp]
theorem koszulCoprodScalarLinearMap_apply
    (φ : E →ₗ[R] R) (a : R) (x : E × R) :
    koszulCoprodScalarLinearMap φ a x = φ x.1 + x.2 * a := by
  simp [koszulCoprodScalarLinearMap, LinearMap.coprod_apply]
