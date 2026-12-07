module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Tactic

/-!
# Logarithmic coefficient of Laurent differentials

The Euler derivation is defined on actual Laurent polynomials by
`a Tⁿ ↦ n a Tⁿ`. Its universal Kähler lift fixes the logarithmic coefficient
without selecting an inverse to a comparison map. This is the degree-one
algebraic calculation used in the punctured-line-bundle residue construction.
-/

@[expose] public section

noncomputable section

open scoped LaurentPolynomial TensorProduct

namespace KaehlerDifferential.DeRham.Laurent

open LaurentPolynomial

variable (A : Type*) [CommRing A]

/-- The coefficientwise linear map `a Tⁿ ↦ n a Tⁿ`. -/
def eulerLinear : A[T;T⁻¹] →ₗ[A] A[T;T⁻¹] :=
  (Finsupp.lsum A (fun n : ℤ =>
    (n : A) • AddMonoidAlgebra.lsingle (R := A) n)).comp
      (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

@[simp] theorem eulerLinear_monomial (n : ℤ) (a : A) :
    eulerLinear A (C a * T n) = C ((n : A) * a) * T n := by
  rw [← single_eq_C_mul_T]
  change Finsupp.lsum A _ (Finsupp.single n a) = _
  rw [Finsupp.lsum_single]
  change (n : A) • AddMonoidAlgebra.single n a = _
  rw [AddMonoidAlgebra.smul_single', single_eq_C_mul_T]

theorem eulerLinear_leibniz (p q : A[T;T⁻¹]) :
    eulerLinear A (p * q) = p * eulerLinear A q + q * eulerLinear A p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [add_mul, map_add, hp, hp']
    ring
  | C_mul_T m a =>
    induction q using LaurentPolynomial.induction_on' with
    | add q q' hq hq' =>
      simp only [mul_add, map_add, hq, hq']
      ring
    | C_mul_T n b =>
      have hmul : (C a * T m : A[T;T⁻¹]) * (C b * T n) =
          C (a * b) * T (m + n) := by
        rw [map_mul, T_add]
        ring
      rw [hmul, eulerLinear_monomial, eulerLinear_monomial, eulerLinear_monomial]
      simp only [Int.cast_add, add_mul, map_add, map_mul, T_add]
      ring

/-- The actual logarithmic Euler derivation on the Laurent algebra. -/
def euler : Derivation A A[T;T⁻¹] A[T;T⁻¹] where
  toLinearMap := eulerLinear A
  map_one_eq_zero' := by
    simpa using eulerLinear_monomial A 0 1
  leibniz' p q := eulerLinear_leibniz A p q

@[simp] theorem euler_monomial (n : ℤ) (a : A) :
    euler A (C a * T n) = C ((n : A) * a) * T n :=
  eulerLinear_monomial A n a

variable (R : Type*) [CommRing R] [Algebra R A]

/-- The coefficient of `dlog(T)` in an actual relative Laurent one-form.
It is the universal lift of the explicitly defined Euler derivation. -/
def logarithmicCoefficient : Ω[A[T;T⁻¹]⁄R] →ₗ[A[T;T⁻¹]] A[T;T⁻¹] :=
  ((euler A).restrictScalars R).liftKaehlerDifferential

@[simp] theorem logarithmicCoefficient_D_monomial (n : ℤ) (a : A) :
    logarithmicCoefficient A R (D R A[T;T⁻¹] (C a * T n)) =
      C ((n : A) * a) * T n := by
  rw [logarithmicCoefficient, Derivation.liftKaehlerDifferential_comp_D]
  exact euler_monomial A n a

/-- The logarithmic differential is the actual form `T⁻¹ dT`. -/
def dlog : Ω[A[T;T⁻¹]⁄R] :=
  (T (-1) : A[T;T⁻¹]) • D R A[T;T⁻¹] (T 1)

@[simp] theorem logarithmicCoefficient_dlog :
    logarithmicCoefficient A R (dlog A R) = 1 := by
  have h := logarithmicCoefficient_D_monomial A R 1 1
  simp only [map_one, one_mul, Int.cast_one] at h
  rw [dlog, map_smul, h, smul_eq_mul, ← T_add]
  simp

/-- Ordinary coefficient differentials have zero logarithmic coefficient. -/
@[simp] theorem logarithmicCoefficient_D_C (a : A) :
    logarithmicCoefficient A R (D R A[T;T⁻¹] (C a)) = 0 := by
  simpa using logarithmicCoefficient_D_monomial A R 0 a

/-- The coefficient of `T⁻¹ dT` is fixed with positive sign. -/
theorem logarithmicCoefficient_smul_dlog (p : A[T;T⁻¹]) :
    logarithmicCoefficient A R (p • dlog A R) = p := by
  rw [map_smul, logarithmicCoefficient_dlog, smul_eq_mul, mul_one]

/-- The actual logarithmic differential of a Laurent unit. -/
def unitDlog (v : (A[T;T⁻¹])ˣ) : Ω[A[T;T⁻¹]⁄R] :=
  (v⁻¹).val • D R A[T;T⁻¹] v.val

/-- The exact generator-change identity, with no unspecified correction term. -/
theorem unitDlog_mul (v w : (A[T;T⁻¹])ˣ) :
    unitDlog A R (v * w) = unitDlog A R v + unitDlog A R w := by
  have hv : ((v * w)⁻¹).val * v.val = (w⁻¹).val :=
    congrArg Units.val (show (v * w)⁻¹ * v = w⁻¹ by group)
  have hw : ((v * w)⁻¹).val * w.val = (v⁻¹).val :=
    congrArg Units.val (show (v * w)⁻¹ * w = v⁻¹ by
      rw [mul_inv_rev, mul_comm w⁻¹ v⁻¹, mul_assoc, inv_mul_cancel, mul_one])
  simp only [unitDlog, Units.val_mul, Derivation.leibniz, smul_add, smul_smul, hv, hw]
  exact add_comm _ _

/-- The Laurent residue of a relative one-form is the constant Laurent coefficient
of its Euler contraction. On weight zero this is the coefficient of `dlog(T)`. -/
def residueOne : Ω[A[T;T⁻¹]⁄R] →ₗ[A] A :=
  ((Finsupp.lapply 0).comp
    (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap).comp
      ((logarithmicCoefficient A R).restrictScalars A)

theorem residueOne_apply (ω : Ω[A[T;T⁻¹]⁄R]) :
    residueOne A R ω = (logarithmicCoefficient A R ω).coeff 0 := rfl

@[simp] theorem residueOne_dlog : residueOne A R (dlog A R) = 1 := by
  change (logarithmicCoefficient A R (dlog A R)).coeff 0 = 1
  rw [logarithmicCoefficient_dlog]
  simp

@[simp] theorem residueOne_D_C (a : A) :
    residueOne A R (D R A[T;T⁻¹] (C a)) = 0 := by
  change (logarithmicCoefficient A R (D R A[T;T⁻¹] (C a))).coeff 0 = 0
  rw [logarithmicCoefficient_D_C]
  rfl

@[simp] theorem residueOne_D_T :
    residueOne A R (D R A[T;T⁻¹] (T 1)) = 0 := by
  change (logarithmicCoefficient A R (D R A[T;T⁻¹] (T 1))).coeff 0 = 0
  have h := logarithmicCoefficient_D_monomial A R 1 1
  simp only [map_one, one_mul, Int.cast_one] at h
  rw [h]
  simp

/-- In particular the nongeometric constant span of `dT` cannot contain `dlog(T)`.
This applies over `ℚ`, and does not require smoothness of `A` over `R`. -/
theorem dlog_not_mem_span_D_T [Nontrivial A] :
    dlog A R ∉ Submodule.span A {D R A[T;T⁻¹] (T 1)} := by
  intro h
  have hle : Submodule.span A {D R A[T;T⁻¹] (T 1)} ≤
      LinearMap.ker (residueOne A R) := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact residueOne_D_T A R
  have hz := hle h
  change residueOne A R (dlog A R) = 0 at hz
  simpa only [residueOne_dlog, one_ne_zero] using hz

/-- The local residue formula fixes the sign and discards the ordinary summand. -/
theorem residueOne_local_formula (a b c : A) :
    residueOne A R
      ((C a : A[T;T⁻¹]) • D R A[T;T⁻¹] (C b) +
        (C c : A[T;T⁻¹]) • dlog A R) = c := by
  change (logarithmicCoefficient A R
    ((C a : A[T;T⁻¹]) • D R A[T;T⁻¹] (C b) + C c • dlog A R)).coeff 0 = c
  simp

/-- Differentiate the coefficients of a Laurent polynomial and retain its powers of `T`.
This is an explicit coefficientwise map into base-changed ordinary differentials. -/
def horizontalLinear : A[T;T⁻¹] →ₗ[R] A[T;T⁻¹] ⊗[A] Ω[A⁄R] :=
  (Finsupp.lsum R (fun n : ℤ =>
    ((TensorProduct.mk A A[T;T⁻¹] Ω[A⁄R] (T n)).restrictScalars R).comp
      (D R A).toLinearMap)).comp
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] theorem horizontalLinear_monomial (n : ℤ) (a : A) :
    horizontalLinear A R (C a * T n) = T n ⊗ₜ[A] D R A a := by
  rw [← single_eq_C_mul_T]
  change Finsupp.lsum R _ (Finsupp.single n a) = _
  rw [Finsupp.lsum_single]
  rfl

theorem horizontalLinear_leibniz (p q : A[T;T⁻¹]) :
    horizontalLinear A R (p * q) =
      p • horizontalLinear A R q + q • horizontalLinear A R p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [add_mul, map_add, hp, hp', add_smul, smul_add]
    abel
  | C_mul_T m a =>
    induction q using LaurentPolynomial.induction_on' with
    | add q q' hq hq' =>
      simp only [mul_add, map_add, hq, hq', add_smul, smul_add]
      abel
    | C_mul_T n b =>
      have hmul : (C a * T m : A[T;T⁻¹]) * (C b * T n) =
          C (a * b) * T (m + n) := by
        rw [map_mul, T_add]
        ring
      rw [hmul, horizontalLinear_monomial, horizontalLinear_monomial,
        horizontalLinear_monomial, Derivation.leibniz, TensorProduct.tmul_add]
      congr 1
      · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_C_mul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, ← T_add]
      · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_C_mul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, ← T_add, add_comm n m]

/-- The coefficientwise relative derivation on the actual Laurent algebra. -/
def horizontal : Derivation R A[T;T⁻¹] (A[T;T⁻¹] ⊗[A] Ω[A⁄R]) where
  toLinearMap := horizontalLinear A R
  map_one_eq_zero' := by
    simpa using horizontalLinear_monomial A R 0 1
  leibniz' := horizontalLinear_leibniz A R

/-- The horizontal component of an actual relative Laurent differential. -/
def horizontalComponent : Ω[A[T;T⁻¹]⁄R] →ₗ[A[T;T⁻¹]]
    A[T;T⁻¹] ⊗[A] Ω[A⁄R] :=
  (horizontal A R).liftKaehlerDifferential

@[simp] theorem horizontalComponent_D_monomial (n : ℤ) (a : A) :
    horizontalComponent A R (D R A[T;T⁻¹] (C a * T n)) =
      T n ⊗ₜ[A] D R A a := by
  exact (horizontal A R).liftKaehlerDifferential_comp_D _ |>.trans
    (horizontalLinear_monomial A R n a)

@[simp] theorem horizontalComponent_dlog :
    horizontalComponent A R (dlog A R) = 0 := by
  have h := horizontalComponent_D_monomial A R 1 1
  simp only [map_one, one_mul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero] at h
  rw [dlog, map_smul, h, smul_zero]

/-- A relative Laurent derivation is determined by constants and `T`.
No freeness or smoothness assumption on the coefficient algebra is needed. -/
theorem derivation_ext {M : Type*} [AddCommGroup M] [Module A[T;T⁻¹] M]
    [Module R M] (d e : Derivation R A[T;T⁻¹] M)
    (hC : ∀ a : A, d (C a) = e (C a))
    (hT : d (T 1) = e (T 1)) : d = e := by
  have hTi : d (T (-1)) = e (T (-1)) := by
    have h : (T 1 : A[T;T⁻¹]) • d (T (-1)) + (T (-1) : A[T;T⁻¹]) • d (T 1) =
        (T 1 : A[T;T⁻¹]) • e (T (-1)) + (T (-1) : A[T;T⁻¹]) • e (T 1) := by
      rw [← d.leibniz, ← e.leibniz, ← T_add]
      simp
    rw [hT] at h
    have h' := congrArg (fun x : M => (T (-1) : A[T;T⁻¹]) • x) (add_right_cancel h)
    simpa only [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul] using h'
  ext p
  induction p using LaurentPolynomial.induction_on with
  | h_C a => exact hC a
  | h_add hp hq => simp only [map_add, hp, hq]
  | h_C_mul_T n a ih =>
    rw [show (C a * T ((n : ℤ) + 1) : A[T;T⁻¹]) = (C a * T n) * T 1 by
      rw [T_add, mul_assoc]]
    simp only [Derivation.leibniz, ih, hT]
  | h_C_mul_T_Z n a ih =>
    rw [show (C a * T (-(n : ℤ) - 1) : A[T;T⁻¹]) = (C a * T (-n)) * T (-1) by
      rw [sub_eq_add_neg, T_add, mul_assoc]]
    simp only [Derivation.leibniz, ih, hTi]

/-- Assemble a horizontal form and a logarithmic coefficient in the actual module
of relative Laurent differentials. -/
def assembleOne : ((A[T;T⁻¹] ⊗[A] Ω[A⁄R]) × A[T;T⁻¹]) →ₗ[A[T;T⁻¹]]
    Ω[A[T;T⁻¹]⁄R] :=
  (mapBaseChange R A A[T;T⁻¹]).coprod
    (LinearMap.toSpanSingleton A[T;T⁻¹] Ω[A[T;T⁻¹]⁄R] (dlog A R))

theorem assembleOne_apply (ω : A[T;T⁻¹] ⊗[A] Ω[A⁄R]) (b : A[T;T⁻¹]) :
    assembleOne A R (ω, b) = mapBaseChange R A A[T;T⁻¹] ω + b • dlog A R := rfl

/-- The two explicit components of an actual relative Laurent differential. -/
def decomposeOne : Ω[A[T;T⁻¹]⁄R] →ₗ[A[T;T⁻¹]]
    ((A[T;T⁻¹] ⊗[A] Ω[A⁄R]) × A[T;T⁻¹]) :=
  (horizontalComponent A R).prod (logarithmicCoefficient A R)

theorem horizontalComponent_map (ω : Ω[A⁄R]) :
    horizontalComponent A R (map R R A A[T;T⁻¹] ω) = 1 ⊗ₜ[A] ω := by
  have h : ((horizontalComponent A R).restrictScalars A).comp
      (map R R A A[T;T⁻¹]) = TensorProduct.mk A A[T;T⁻¹] Ω[A⁄R] 1 := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro a
    change horizontalComponent A R (map R R A A[T;T⁻¹] (D R A a)) = _
    rw [map_D]
    simpa using horizontalComponent_D_monomial A R 0 a
  exact LinearMap.congr_fun h ω

theorem logarithmicCoefficient_map (ω : Ω[A⁄R]) :
    logarithmicCoefficient A R (map R R A A[T;T⁻¹] ω) = 0 := by
  have h : ((logarithmicCoefficient A R).restrictScalars A).comp
      (map R R A A[T;T⁻¹]) = 0 := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro a
    change logarithmicCoefficient A R (map R R A A[T;T⁻¹] (D R A a)) = 0
    rw [map_D]
    exact logarithmicCoefficient_D_C A R a
  exact LinearMap.congr_fun h ω

@[simp] theorem horizontalComponent_mapBaseChange (ω : A[T;T⁻¹] ⊗[A] Ω[A⁄R]) :
    horizontalComponent A R (mapBaseChange R A A[T;T⁻¹] ω) = ω := by
  induction ω using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b ω =>
    rw [mapBaseChange_tmul, map_smul, horizontalComponent_map]
    simp [TensorProduct.smul_tmul']

@[simp] theorem logarithmicCoefficient_mapBaseChange (ω : A[T;T⁻¹] ⊗[A] Ω[A⁄R]) :
    logarithmicCoefficient A R (mapBaseChange R A A[T;T⁻¹] ω) = 0 := by
  induction ω using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul b ω =>
    rw [mapBaseChange_tmul, map_smul, logarithmicCoefficient_map, smul_zero]

theorem decomposeOne_assembleOne (x : (A[T;T⁻¹] ⊗[A] Ω[A⁄R]) × A[T;T⁻¹]) :
    decomposeOne A R (assembleOne A R x) = x := by
  rcases x with ⟨ω, b⟩
  ext <;> simp [decomposeOne, assembleOne_apply, map_smul]

theorem assembleOne_decomposeOne (ω : Ω[A[T;T⁻¹]⁄R]) :
    assembleOne A R (decomposeOne A R ω) = ω := by
  have h : (assembleOne A R).comp (decomposeOne A R) = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply derivation_ext A R
    · intro a
      change assembleOne A R
        (horizontalComponent A R (D R A[T;T⁻¹] (C a)),
          logarithmicCoefficient A R (D R A[T;T⁻¹] (C a))) = D R A[T;T⁻¹] (C a)
      have hC := horizontalComponent_D_monomial A R 0 a
      simp only [T_zero, mul_one] at hC
      rw [hC, logarithmicCoefficient_D_C, assembleOne_apply]
      simp only [mapBaseChange_tmul, map_D, one_smul, zero_smul, add_zero]
      rfl
    · change assembleOne A R
        (horizontalComponent A R (D R A[T;T⁻¹] (T 1)),
          logarithmicCoefficient A R (D R A[T;T⁻¹] (T 1))) = D R A[T;T⁻¹] (T 1)
      have hh := horizontalComponent_D_monomial A R 1 1
      have hv := logarithmicCoefficient_D_monomial A R 1 1
      simp only [map_one, one_mul, Int.cast_one, Derivation.map_one_eq_zero, TensorProduct.tmul_zero] at hh hv
      rw [hh, hv, assembleOne_apply, map_zero, zero_add, dlog, smul_smul,
        ← T_add]
      simp
  exact LinearMap.congr_fun h ω

/-- The explicit relative Laurent differential decomposition. Both directions are
fixed maps and both inverse laws are proved; no isomorphism is selected from an
unproved assertion of bijectivity. -/
def oneFormEquiv : Ω[A[T;T⁻¹]⁄R] ≃ₗ[A[T;T⁻¹]]
    ((A[T;T⁻¹] ⊗[A] Ω[A⁄R]) × A[T;T⁻¹]) where
  __ := decomposeOne A R
  invFun := assembleOne A R
  left_inv := assembleOne_decomposeOne A R
  right_inv := decomposeOne_assembleOne A R

/-- Logarithmic differentiation of a base unit agrees with the ordinary relative
differential followed by the actual map to Laurent differentials. -/
theorem unitDlog_coefficient (g : Aˣ) :
    unitDlog A R (Units.map (C : A →+* A[T;T⁻¹]) g) =
      map R R A A[T;T⁻¹] ((g⁻¹).val • D R A g.val) := by
  rw [map_smul, map_D]
  change C (g⁻¹).val • D R A[T;T⁻¹] (C g.val) =
    (g⁻¹).val • D R A[T;T⁻¹] (C g.val)
  exact algebraMap_smul A[T;T⁻¹] (g⁻¹).val _

/-- Exact change of generator: multiplication by a base unit adds precisely
the pulled-back ordinary form `g⁻¹ dg`. -/
theorem unitDlog_changeGenerator (g : Aˣ) (v : (A[T;T⁻¹])ˣ) :
    unitDlog A R (Units.map (C : A →+* A[T;T⁻¹]) g * v) =
      map R R A A[T;T⁻¹] ((g⁻¹).val • D R A g.val) + unitDlog A R v := by
  rw [unitDlog_mul, unitDlog_coefficient]

/-- The actual logarithmic coefficient is unchanged by a base-unit change of
generator. This is the local calculation behind gluing residue. -/
theorem logarithmicCoefficient_changeGenerator (g : Aˣ) (v : (A[T;T⁻¹])ˣ) :
    logarithmicCoefficient A R
        (unitDlog A R (Units.map (C : A →+* A[T;T⁻¹]) g * v)) =
      logarithmicCoefficient A R (unitDlog A R v) := by
  rw [unitDlog_changeGenerator, map_add, logarithmicCoefficient_map, zero_add]

theorem residueOne_changeGenerator (g : Aˣ) (v : (A[T;T⁻¹])ˣ) :
    residueOne A R (unitDlog A R (Units.map (C : A →+* A[T;T⁻¹]) g * v)) =
      residueOne A R (unitDlog A R v) := by
  rw [residueOne_apply, residueOne_apply, logarithmicCoefficient_changeGenerator]

/-- Constant Laurent coefficient, as an ordinary coefficient-linear map. -/
def constantCoefficient : A[T;T⁻¹] →ₗ[A] A :=
  (Finsupp.lapply 0).comp (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

/-- Constant coefficient in a base-changed ordinary differential. -/
def horizontalConstant : (A[T;T⁻¹] ⊗[A] Ω[A⁄R]) →ₗ[A] Ω[A⁄R] :=
  (TensorProduct.lid A Ω[A⁄R]).toLinearMap.comp
    (TensorProduct.map (constantCoefficient A) LinearMap.id)

@[simp] theorem horizontalConstant_tmul (p : A[T;T⁻¹]) (ω : Ω[A⁄R]) :
    horizontalConstant A R (p ⊗ₜ[A] ω) = p.coeff 0 • ω := by
  simp [horizontalConstant, constantCoefficient]

/-- The actual inclusion `Ω[A/R] ⊕ A dlog(T) → Ω[A[T,T⁻¹]/R]`. -/
def zeroOneInclusion : (Ω[A⁄R] × A) →ₗ[A] Ω[A[T;T⁻¹]⁄R] :=
  (map R R A A[T;T⁻¹]).coprod
    (LinearMap.toSpanSingleton A Ω[A[T;T⁻¹]⁄R] (dlog A R))

theorem zeroOneInclusion_apply (ω : Ω[A⁄R]) (a : A) :
    zeroOneInclusion A R (ω, a) = map R R A A[T;T⁻¹] ω + a • dlog A R := rfl

/-- Explicit coefficient projections; they do not select a preimage under an inclusion. -/
def zeroOneComponents : Ω[A[T;T⁻¹]⁄R] →ₗ[A] (Ω[A⁄R] × A) :=
  ((horizontalConstant A R).comp ((horizontalComponent A R).restrictScalars A)).prod
    (residueOne A R)

theorem zeroOneComponents_inclusion (x : Ω[A⁄R] × A) :
    zeroOneComponents A R (zeroOneInclusion A R x) = x := by
  rcases x with ⟨ω, a⟩
  apply Prod.ext
  · change horizontalConstant A R
      (horizontalComponent A R (map R R A A[T;T⁻¹] ω + a • dlog A R)) = ω
    rw [map_add, LinearMap.map_smul_of_tower, horizontalComponent_map,
      horizontalComponent_dlog, smul_zero, add_zero, horizontalConstant_tmul]
    simp
  · change (logarithmicCoefficient A R
      (map R R A A[T;T⁻¹] ω + a • dlog A R)).coeff 0 = a
    rw [map_add, LinearMap.map_smul_of_tower, logarithmicCoefficient_map,
      logarithmicCoefficient_dlog, zero_add]
    simp

/-- The canonical homogeneous weight-zero one-forms, generated inside the actual
Kähler module by basic Laurent forms whose two weights sum to zero. -/
def weightZeroOne : Submodule A Ω[A[T;T⁻¹]⁄R] :=
  Submodule.span A {ω | ∃ (m n : ℤ) (a b : A), m + n = 0 ∧
    ω = (C a * T m : A[T;T⁻¹]) • D R A[T;T⁻¹] (C b * T n)}

theorem zeroOneInclusion_injective : Function.Injective (zeroOneInclusion A R) :=
  Function.LeftInverse.injective (zeroOneComponents_inclusion A R)

theorem zeroOneInclusion_basic (m n : ℤ) (a b : A) (h : m + n = 0) :
    zeroOneInclusion A R (a • D R A b, (n : A) * a * b) =
      (C a * T m : A[T;T⁻¹]) • D R A[T;T⁻¹] (C b * T n) := by
  apply (oneFormEquiv A R).injective
  apply Prod.ext
  · change horizontalComponent A R (zeroOneInclusion A R _) = _
    rw [zeroOneInclusion_apply, map_add, horizontalComponent_map,
      LinearMap.map_smul_of_tower, horizontalComponent_dlog, smul_zero, add_zero]
    change 1 ⊗ₜ[A] (a • D R A b) = horizontalComponent A R
      ((C a * T m : A[T;T⁻¹]) • D R A[T;T⁻¹] (C b * T n))
    rw [map_smul, horizontalComponent_D_monomial, TensorProduct.smul_tmul',
      smul_eq_mul, mul_assoc, ← T_add, h, T_zero, mul_one]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_C_mul, mul_one]
  · change logarithmicCoefficient A R (zeroOneInclusion A R _) = _
    rw [zeroOneInclusion_apply, map_add, logarithmicCoefficient_map,
      LinearMap.map_smul_of_tower, logarithmicCoefficient_dlog, zero_add]
    rw [smul_eq_C_mul, mul_one]
    change C ((n : A) * a * b) = logarithmicCoefficient A R
      ((C a * T m : A[T;T⁻¹]) • D R A[T;T⁻¹] (C b * T n))
    rw [map_smul, logarithmicCoefficient_D_monomial, smul_eq_mul]
    have hm : (C a * T m : A[T;T⁻¹]) * (C ((n : A) * b) * T n) =
        C (a * ((n : A) * b)) * T (m + n) := by
      simp only [map_mul, T_add]
      ring
    rw [hm, h, T_zero, mul_one]
    congr 1
    ring

theorem map_mem_weightZeroOne (ω : Ω[A⁄R]) :
    map R R A A[T;T⁻¹] ω ∈ weightZeroOne A R := by
  have h : ω ∈ Submodule.span A (Set.range (D R A)) := by
    rw [span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨a, rfl⟩ := hω
    apply Submodule.subset_span
    refine ⟨0, 0, 1, a, by omega, ?_⟩
    simp [map_D]
  | zero => simp
  | add x y hx hy ihx ihy => simpa only [map_add] using (weightZeroOne A R).add_mem ihx ihy
  | smul a ω hω ih => simpa only [map_smul] using (weightZeroOne A R).smul_mem a ih

theorem dlog_mem_weightZeroOne : dlog A R ∈ weightZeroOne A R := by
  apply Submodule.subset_span
  refine ⟨-1, 1, 1, 1, by omega, ?_⟩
  simp [dlog]

/-- The actual homogeneous generators give exactly the ordinary forms and the
actual logarithmic summand; this is an equality of submodules of Kähler forms. -/
theorem weightZeroOne_eq_range : weightZeroOne A R = LinearMap.range (zeroOneInclusion A R) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro ω ⟨m, n, a, b, h, rfl⟩
    exact ⟨(a • D R A b, (n : A) * a * b), zeroOneInclusion_basic A R m n a b h⟩
  · rintro ω ⟨⟨η, a⟩, rfl⟩
    rw [zeroOneInclusion_apply]
    exact (weightZeroOne A R).add_mem (map_mem_weightZeroOne A R η)
      ((weightZeroOne A R).smul_mem a (dlog_mem_weightZeroOne A R))

/-- Explicit splitting of the actual homogeneous weight-zero one-forms. The
inverse uses the ordinary inclusion and `T⁻¹dT`, with no selected preimages. -/
def weightZeroOneEquiv : weightZeroOne A R ≃ₗ[A] (Ω[A⁄R] × A) where
  toFun ω := zeroOneComponents A R ω.val
  invFun x := ⟨zeroOneInclusion A R x, by
    rw [weightZeroOne_eq_range]
    exact ⟨x, rfl⟩⟩
  left_inv ω := by
    apply Subtype.ext
    have h : ω.val ∈ LinearMap.range (zeroOneInclusion A R) := by
      simpa only [weightZeroOne_eq_range] using ω.property
    obtain ⟨x, hx⟩ := h
    change zeroOneInclusion A R (zeroOneComponents A R ω.val) = ω.val
    rw [← hx, zeroOneComponents_inclusion]
  right_inv := zeroOneComponents_inclusion A R
  map_add' x y := (zeroOneComponents A R).map_add x.val y.val
  map_smul' a x := (zeroOneComponents A R).map_smul a x.val

theorem weightZeroOneEquiv_symm_val (ω : Ω[A⁄R]) (a : A) :
    ((weightZeroOneEquiv A R).symm (ω, a)).val =
      map R R A A[T;T⁻¹] ω + a • dlog A R := rfl

theorem weightZeroOneEquiv_residue (ω : weightZeroOne A R) :
    (weightZeroOneEquiv A R ω).2 = residueOne A R ω.val := rfl

theorem logarithmicCoefficient_zeroOneInclusion (ω : Ω[A⁄R]) (a : A) :
    logarithmicCoefficient A R (zeroOneInclusion A R (ω, a)) = C a := by
  rw [zeroOneInclusion_apply, map_add, logarithmicCoefficient_map,
    LinearMap.map_smul_of_tower, logarithmicCoefficient_dlog, zero_add,
    smul_eq_C_mul, mul_one]

/-- The ordinary constant span of `dT` fails the actual weight-zero condition. -/
theorem D_T_not_mem_weightZeroOne [Nontrivial A] :
    D R A[T;T⁻¹] (T 1) ∉ weightZeroOne A R := by
  intro h
  rw [weightZeroOne_eq_range] at h
  obtain ⟨⟨ω, a⟩, hω⟩ := h
  have he := congrArg (logarithmicCoefficient A R) hω
  rw [logarithmicCoefficient_zeroOneInclusion] at he
  have hT := logarithmicCoefficient_D_monomial A R 1 1
  simp only [map_one, one_mul, Int.cast_one] at hT
  rw [hT] at he
  have hc := congrArg (fun p : A[T;T⁻¹] => p.coeff 1) he
  simpa using hc

end KaehlerDifferential.DeRham.Laurent
