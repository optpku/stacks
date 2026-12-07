module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.TensorProductGrading
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap

/-! # Scalar extension of homogeneous localized twist modules

The maps use actual homogeneous numerators and denominators, for arbitrary integer twists
and arbitrary coefficient changes. This algebraic leaf is independent of geometric base change.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
universe u v w
namespace AlgebraicGeometry.Proj.AssociatedModule.GradedMap
section BaseChange
variable {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A]
variable [Algebra R R'] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Tensor the actual homogeneous projection; no preimage is selected. -/
def baseChangeComponentProjection (i : ℕ) :
    R' ⊗[R] A →ₗ[R'] R' ⊗[R] 𝒜 i :=
  ((DirectSum.component R ℕ (fun j ↦ 𝒜 j) i).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap).baseChange R'

@[simp] theorem baseChangeComponentProjection_tmul (i : ℕ) (r : R') (a : A) :
    baseChangeComponentProjection (R' := R') 𝒜 i (r ⊗ₜ[R] a) =
      r ⊗ₜ[R] (DirectSum.decompose 𝒜 a i) := rfl

theorem baseChangeComponentProjection_toBaseChange (i : ℕ)
    (x : R' ⊗[R] 𝒜 i) :
    baseChangeComponentProjection (R' := R') 𝒜 i ((𝒜 i).toBaseChange R' x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    rw [Submodule.coe_toBaseChange_tmul, baseChangeComponentProjection_tmul]
    congr 1
    apply Subtype.ext
    exact DirectSum.decompose_of_mem_same 𝒜 a.property
  | add x y hx hy => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy

/-- The inverse is the tensor of the specified homogeneous projection. -/
def baseChangeComponentEquiv (i : ℕ) :
    R' ⊗[R] 𝒜 i ≃ₗ[R'] tensorProductBaseChangeGrading (R' := R') 𝒜 i :=
  { (𝒜 i).toBaseChange R' with
    invFun := fun x ↦ baseChangeComponentProjection (R' := R') 𝒜 i x.val
    left_inv := baseChangeComponentProjection_toBaseChange 𝒜 i
    right_inv := by
      intro x
      obtain ⟨y, rfl⟩ := (𝒜 i).toBaseChange_surjective R' x
      apply Subtype.ext
      exact congrArg (fun z ↦ ((𝒜 i).toBaseChange R' z).val)
        (baseChangeComponentProjection_toBaseChange 𝒜 i y) }

@[simp] theorem baseChangeComponentEquiv_symm_tmul (i : ℕ) (r : R') (a : 𝒜 i) :
    (baseChangeComponentEquiv (R' := R') 𝒜 i).symm
      ⟨r ⊗ₜ[R] (a : A), Submodule.tmul_mem_baseChange_of_mem r a.property⟩ =
        r ⊗ₜ[R] a := by
  change baseChangeComponentProjection (R' := R') 𝒜 i (r ⊗ₜ[R] (a : A)) = _
  rw [baseChangeComponentProjection_tmul]
  congr 1
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same 𝒜 a.property

/-- Multiplication by a specified homogeneous element on one homogeneous summand. -/
def componentMulLeft {d : ℕ} (f : 𝒜 d) (i : ℕ) : 𝒜 i →ₗ[R] 𝒜 (d + i) where
  toFun a := ⟨(f : A) * (a : A), SetLike.GradedMul.mul_mem f.property a.property⟩
  map_add' a b := Subtype.ext (mul_add (f : A) a b)
  map_smul' r a := by
    apply Subtype.ext
    change (f : A) * (r • (a : A)) = r • ((f : A) * (a : A))
    simp only [Algebra.smul_def]
    ring

/-- The component comparison commutes with multiplication of the numerator by `f`.
This is the numerator identity needed when enlarging a standard-fraction denominator. -/
theorem baseChangeComponentEquiv_mul {d : ℕ} (f : 𝒜 d) (i : ℕ)
    (x : R' ⊗[R] 𝒜 i) :
    baseChangeComponentEquiv (R' := R') 𝒜 (d + i)
        ((componentMulLeft 𝒜 f i).baseChange R' x) =
      componentMulLeft (tensorProductBaseChangeGrading (R' := R') 𝒜)
        ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
          (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩ i
        (baseChangeComponentEquiv (R' := R') 𝒜 i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    apply Subtype.ext
    change r ⊗ₜ[R] ((f : A) * (a : A)) = (1 ⊗ₜ[R] (f : A)) * (r ⊗ₜ[R] (a : A))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- The explicit component inverse satisfies the same denominator-enlargement identity. -/
theorem baseChangeComponentEquiv_symm_mul {d : ℕ} (f : 𝒜 d) (i : ℕ)
    (x : tensorProductBaseChangeGrading (R' := R') 𝒜 i) :
    (baseChangeComponentEquiv (R' := R') 𝒜 (d + i)).symm
        (componentMulLeft (tensorProductBaseChangeGrading (R' := R') 𝒜)
          ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
            (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩ i x) =
      (componentMulLeft 𝒜 f i).baseChange R'
        ((baseChangeComponentEquiv (R' := R') 𝒜 i).symm x) := by
  apply (baseChangeComponentEquiv (R' := R') 𝒜 (d + i)).injective
  rw [LinearEquiv.apply_symm_apply, baseChangeComponentEquiv_mul,
    LinearEquiv.apply_symm_apply]

omit [GradedAlgebra 𝒜] in
/-- Forming a translated homogeneous piece commutes with scalar extension, including
negative original degrees, where both sides are zero. -/
theorem regularShift_baseChange (j n : ℤ) :
    regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n j =
      (regularShift 𝒜 n j).baseChange R' := by
  simp only [regularShift, GradedModule.shiftGrading, Equiv.addRight_symm_apply,
    neg_neg, DirectSum.Decomposition.natToIntGrading]
  split
  · rfl
  · exact (Submodule.baseChange_bot R').symm

def baseChangeShiftedComponentEquiv (j n : ℤ) :
    R' ⊗[R] regularShift 𝒜 n j ≃ₗ[R']
      regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n j := by
  have hA : regularShift 𝒜 n j =
      if 0 ≤ j + n then 𝒜 (j + n).toNat else ⊥ := by
    simp only [regularShift, GradedModule.shiftGrading, Equiv.addRight_symm_apply,
      neg_neg, DirectSum.Decomposition.natToIntGrading]
  have hB : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n j =
      if 0 ≤ j + n then tensorProductBaseChangeGrading (R' := R') 𝒜 (j + n).toNat
      else ⊥ := by
    simp only [regularShift, GradedModule.shiftGrading, Equiv.addRight_symm_apply,
      neg_neg, DirectSum.Decomposition.natToIntGrading]
  by_cases h : 0 ≤ j + n
  · exact ((LinearEquiv.ofEq _ _ (hA.trans (if_pos h))).baseChange R R') ≪≫ₗ
      baseChangeComponentEquiv (R' := R') 𝒜 (j + n).toNat ≪≫ₗ
      (LinearEquiv.ofEq _ _ (hB.trans (if_pos h))).symm
  · exact ((LinearEquiv.ofEq _ _ (hA.trans (if_neg h))).baseChange R R') ≪≫ₗ
      LinearEquiv.ofSubsingleton _ _ ≪≫ₗ
      (LinearEquiv.ofEq _ _ (hB.trans (if_neg h))).symm

@[simp] theorem baseChangeShiftedComponentEquiv_coe_tmul (j n : ℤ) (r : R')
    (a : regularShift 𝒜 n j) :
    (baseChangeShiftedComponentEquiv (R' := R') 𝒜 j n (r ⊗ₜ[R] a) : R' ⊗[R] A) =
      r ⊗ₜ[R] (a : A) := by
  by_cases h : 0 ≤ j + n
  · simp only [baseChangeShiftedComponentEquiv, dif_pos h, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
    rfl
  · have ha : a = 0 := by
      apply Subtype.ext
      have ha := a.property
      simp only [regularShift, GradedModule.shiftGrading, Equiv.addRight_symm_apply,
        neg_neg, DirectSum.Decomposition.natToIntGrading, if_neg h,
        Submodule.mem_bot] at ha
      exact ha
    simp only [ha, Submodule.coe_zero, TensorProduct.tmul_zero, map_zero]

abbrev awayCoefficientModule {d : ℕ} (f : 𝒜 d) (n : ℤ) :
    Module R (away 𝒜 (regularShift 𝒜 n) f) :=
  Module.compHom _ ((HomogeneousLocalization.fromZeroRingHom 𝒜
    (Submonoid.powers (f : A))).comp (algebraMap R (𝒜 0)))

attribute [local instance] awayCoefficientModule

def standardFractionLinear {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ) :
    regularShift 𝒜 n ((k * d : ℕ) : ℤ) →ₗ[R] away 𝒜 (regularShift 𝒜 n) f where
  toFun a :=
    ⟨LocalizedModule.mk (a : A) (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A)),
      ⟨k * d, a, ⟨(f : A) ^ k,
        (by simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded k f.property)⟩,
        pow_mem (Submonoid.mem_powers (f : A)) k, rfl⟩⟩
  map_add' a b := by
    apply Subtype.ext
    change LocalizedModule.mk ((a : A) + (b : A))
        (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A)) =
      LocalizedModule.mk (a : A)
        (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A)) +
      LocalizedModule.mk (b : A)
        (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A))
    rw [LocalizedModule.mk_add_mk]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, Submonoid.coe_mul,
      one_smul, smul_eq_mul]
    ring
  map_smul' r a := by
    apply Subtype.ext
    change LocalizedModule.mk (r • (a : A)) (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A)) =
      Localization.mk (algebraMap R A r) (1 : Submonoid.powers (f : A)) •
        LocalizedModule.mk (a : A) (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A))
    rw [LocalizedModule.mk_smul_mk, one_mul]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]

@[simp] theorem standardFractionLinear_coe {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ)
    (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ)) :
    (standardFractionLinear 𝒜 f n k a : LocalizedModule.Away (f : A) A) =
      LocalizedModule.mk (a : A)
        (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ :
          Submonoid.powers (f : A)) := rfl

theorem standardFractionLinear_transition {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ)
    (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ))
    (b : regularShift 𝒜 n (((k + 1) * d : ℕ) : ℤ))
    (hb : (b : A) = (f : A) * (a : A)) :
    standardFractionLinear 𝒜 f n (k + 1) b = standardFractionLinear 𝒜 f n k a := by
  apply Subtype.ext
  rw [standardFractionLinear_coe, standardFractionLinear_coe, hb]
  have hden : (⟨(f : A) ^ (k + 1), pow_mem (Submonoid.mem_powers (f : A)) (k + 1)⟩ :
      Submonoid.powers (f : A)) =
      ⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ * ⟨(f : A), Submonoid.mem_powers (f : A)⟩ :=
    Subtype.ext (pow_succ (f : A) k)
  rw [hden]
  exact LocalizedModule.mk_cancel_common_right (R := A) (M := A)
    (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A))
    ⟨(f : A), Submonoid.mem_powers (f : A)⟩ (a : A)

/-- Multiply a standard numerator by `f` when passing from `f^k` to `f^(k+1)`. -/
def standardFractionNumeratorTransition {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ) :
    regularShift 𝒜 n ((k * d : ℕ) : ℤ) →ₗ[R]
      regularShift 𝒜 n (((k + 1) * d : ℕ) : ℤ) where
  toFun a := ⟨(f : A) * (a : A), by
    have ha := SetLike.GradedSMul.smul_mem
      (A := 𝒜) (B := regularShift 𝒜 n) f.property a.property
    change (f : A) * (a : A) ∈ regularShift 𝒜 n ((d : ℤ) + ((k * d : ℕ) : ℤ)) at ha
    have hdeg : (d : ℤ) + ((k * d : ℕ) : ℤ) = (((k + 1) * d : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hdeg] at ha
    exact ha⟩
  map_add' a b := Subtype.ext (mul_add (f : A) a b)
  map_smul' r a := by
    apply Subtype.ext
    change (f : A) * (r • (a : A)) = r • ((f : A) * (a : A))
    simp only [Algebra.smul_def]
    ring

theorem standardFractionLinear_comp_transition {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ) :
    (standardFractionLinear 𝒜 f n (k + 1)).comp (standardFractionNumeratorTransition 𝒜 f n k) =
      standardFractionLinear 𝒜 f n k := by
  apply LinearMap.ext
  intro a
  exact standardFractionLinear_transition 𝒜 f n k a
    (standardFractionNumeratorTransition 𝒜 f n k a) rfl

theorem baseChangeShiftedComponentEquiv_transition {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ)
    (x : R' ⊗[R] regularShift 𝒜 n ((k * d : ℕ) : ℤ)) :
    baseChangeShiftedComponentEquiv (R' := R') 𝒜 (((k + 1) * d : ℕ) : ℤ) n
        ((standardFractionNumeratorTransition 𝒜 f n k).baseChange R' x) =
      standardFractionNumeratorTransition (tensorProductBaseChangeGrading (R' := R') 𝒜)
        ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
          (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩ n k
        (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r a =>
    apply Subtype.ext
    rw [LinearMap.baseChange_tmul, baseChangeShiftedComponentEquiv_coe_tmul]
    change r ⊗ₜ[R] ((f : A) * (a : A)) =
      (1 ⊗ₜ[R] (f : A)) *
        (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n
          (r ⊗ₜ[R] a) : R' ⊗[R] A)
    rw [baseChangeShiftedComponentEquiv_coe_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- On the numerator of a fixed standard fraction, tensor the source fraction map
and apply the explicit inverse of the homogeneous-component comparison. -/
def baseChangeFractionInverseNumerator {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ) :
    regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((k * d : ℕ) : ℤ) →ₗ[R']
      R' ⊗[R] away 𝒜 (regularShift 𝒜 n) f :=
  ((standardFractionLinear 𝒜 f n k).baseChange R').comp
    (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n).symm.toLinearMap

@[simp] theorem baseChangeFractionInverseNumerator_tmul {d : ℕ} (f : 𝒜 d)
    (n : ℤ) (k : ℕ) (r : R') (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ)) :
    baseChangeFractionInverseNumerator (R' := R') 𝒜 f n k
        (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n (r ⊗ₜ[R] a)) =
      r ⊗ₜ[R] standardFractionLinear 𝒜 f n k a := by
  simp only [baseChangeFractionInverseNumerator, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

/-- The representative inverse is unchanged when numerator and denominator are multiplied
by the standard homogeneous element. -/
theorem baseChangeFractionInverseNumerator_transition {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ)
    (b : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((k * d : ℕ) : ℤ)) :
    baseChangeFractionInverseNumerator (R' := R') 𝒜 f n (k + 1)
        (standardFractionNumeratorTransition (tensorProductBaseChangeGrading (R' := R') 𝒜)
          ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
            (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩ n k b) =
      baseChangeFractionInverseNumerator (R' := R') 𝒜 f n k b := by
  obtain ⟨x, rfl⟩ :=
    (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n).surjective b
  rw [← baseChangeShiftedComponentEquiv_transition]
  simp only [baseChangeFractionInverseNumerator, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have h := congrArg (fun F ↦ F.baseChange R')
    (standardFractionLinear_comp_transition 𝒜 f n k)
  simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using congrArg (fun F ↦ F x) h

/-- The fixed-denominator inverse has the expected formula on an actual homogeneous
pure tensor numerator, independently of a tensor presentation. -/
theorem baseChangeFractionInverseNumerator_pure {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ)
    (r : R') (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ))
    (b : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((k * d : ℕ) : ℤ))
    (hb : (b : R' ⊗[R] A) = r ⊗ₜ[R] (a : A)) :
    baseChangeFractionInverseNumerator (R' := R') 𝒜 f n k b =
      r ⊗ₜ[R] standardFractionLinear 𝒜 f n k a := by
  have he : b = baseChangeShiftedComponentEquiv (R' := R') 𝒜
      ((k * d : ℕ) : ℤ) n (r ⊗ₜ[R] a) := by
    apply Subtype.ext
    rw [baseChangeShiftedComponentEquiv_coe_tmul, hb]
  rw [he, baseChangeFractionInverseNumerator_tmul]

/-- Repeated enlargement of the standard denominator leaves the inverse formula unchanged. -/
theorem baseChangeFractionInverseNumerator_pow {d : ℕ} (f : 𝒜 d) (n : ℤ) (e k : ℕ)
    (b : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((k * d : ℕ) : ℤ))
    (c : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n (((k + e) * d : ℕ) : ℤ))
    (hc : (c : R' ⊗[R] A) =
      (tensorProductBaseChangePsi (R' := R') 𝒜 f) ^ e * (b : R' ⊗[R] A)) :
    baseChangeFractionInverseNumerator (R' := R') 𝒜 f n (k + e) c =
      baseChangeFractionInverseNumerator (R' := R') 𝒜 f n k b := by
  induction e generalizing k with
  | zero =>
    apply congrArg (baseChangeFractionInverseNumerator (R' := R') 𝒜 f n k)
    apply Subtype.ext
    simpa only [pow_zero, one_mul] using hc
  | succ e ih =>
    let g : tensorProductBaseChangeGrading (R' := R') 𝒜 d :=
      ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
        (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩
    let b' := standardFractionNumeratorTransition
      (tensorProductBaseChangeGrading (R' := R') 𝒜) g n k b
    have hc' : (c : R' ⊗[R] A) = (g : R' ⊗[R] A) ^ e * (b' : R' ⊗[R] A) := by
      rw [hc, pow_succ]
      exact mul_assoc _ _ _
    have hstep := ih (k + 1) b'
    rw [show k + 1 + e = k + (e + 1) by omega] at hstep
    exact (hstep c hc').trans (baseChangeFractionInverseNumerator_transition 𝒜 f n k b)

/-- A numerator remains homogeneous in the required shifted piece after multiplying by a
power of the denominator. -/
theorem standardFractionNumerator_pow_mem {d : ℕ} (f : 𝒜 d) (n : ℤ) (k e : ℕ)
    (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ)) :
    (f : A) ^ e * (a : A) ∈ regularShift 𝒜 n (((k + e) * d : ℕ) : ℤ) := by
  have hpow : (f : A) ^ e ∈ 𝒜 (e * d) := by
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded e f.property
  have ha := SetLike.GradedSMul.smul_mem
    (A := 𝒜) (B := regularShift 𝒜 n) hpow a.property
  change (f : A) ^ e * (a : A) ∈ regularShift 𝒜 n
    (((e * d : ℕ) : ℤ) + ((k * d : ℕ) : ℤ)) at ha
  have hdeg : ((e * d : ℕ) : ℤ) + ((k * d : ℕ) : ℤ) =
      (((k + e) * d : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hdeg] at ha
  exact ha

/-- The fixed-denominator inverse respects equality in the ordinary localization.
The witness for equality is used only in this proposition proof. -/
theorem baseChangeFractionInverseNumerator_eq_of_mk_eq {d : ℕ} (f : 𝒜 d) (n : ℤ) (k l : ℕ)
    (b : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((k * d : ℕ) : ℤ))
    (c : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((l * d : ℕ) : ℤ))
    (hbc : LocalizedModule.mk (b : R' ⊗[R] A)
        (⟨(tensorProductBaseChangePsi (R' := R') 𝒜 f) ^ k, ⟨k, rfl⟩⟩ :
          Submonoid.powers (tensorProductBaseChangePsi (R' := R') 𝒜 f)) =
      LocalizedModule.mk (c : R' ⊗[R] A)
        (⟨(tensorProductBaseChangePsi (R' := R') 𝒜 f) ^ l, ⟨l, rfl⟩⟩ :
          Submonoid.powers (tensorProductBaseChangePsi (R' := R') 𝒜 f))) :
    baseChangeFractionInverseNumerator (R' := R') 𝒜 f n k b =
      baseChangeFractionInverseNumerator (R' := R') 𝒜 f n l c := by
  let g : tensorProductBaseChangeGrading (R' := R') 𝒜 d :=
    ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
      (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩
  obtain ⟨s, hs⟩ := LocalizedModule.mk_eq.mp hbc
  obtain ⟨t, ht⟩ := s.property
  change (s : R' ⊗[R] A) * ((g : R' ⊗[R] A) ^ l * (b : R' ⊗[R] A)) =
    (s : R' ⊗[R] A) * ((g : R' ⊗[R] A) ^ k * (c : R' ⊗[R] A)) at hs
  rw [← ht] at hs
  have heq : (g : R' ⊗[R] A) ^ (l + t) * (b : R' ⊗[R] A) =
      (g : R' ⊗[R] A) ^ (k + t) * (c : R' ⊗[R] A) := by
    calc
      _ = (g : R' ⊗[R] A) ^ t * ((g : R' ⊗[R] A) ^ l * (b : R' ⊗[R] A)) := by
        rw [pow_add]
        ring
      _ = (g : R' ⊗[R] A) ^ t * ((g : R' ⊗[R] A) ^ k * (c : R' ⊗[R] A)) := hs
      _ = _ := by rw [pow_add]; ring
  let K := k + (l + t)
  have hK : l + (k + t) = K := by dsimp [K]; omega
  let b' : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((K * d : ℕ) : ℤ) :=
    ⟨(g : R' ⊗[R] A) ^ (l + t) * (b : R' ⊗[R] A),
      standardFractionNumerator_pow_mem _ g n k (l + t) b⟩
  let c' : regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n ((K * d : ℕ) : ℤ) :=
    ⟨(g : R' ⊗[R] A) ^ (k + t) * (c : R' ⊗[R] A), by
      have hm := standardFractionNumerator_pow_mem _ g n l (k + t) c
      rw [hK] at hm
      exact hm⟩
  have hb' := baseChangeFractionInverseNumerator_pow 𝒜 f n (l + t) k b b' rfl
  have hc' := baseChangeFractionInverseNumerator_pow (R' := R') 𝒜 f n (k + t) l c
  rw [hK] at hc'
  calc
    baseChangeFractionInverseNumerator (R' := R') 𝒜 f n k b =
        baseChangeFractionInverseNumerator (R' := R') 𝒜 f n K b' := hb'.symm
    _ = baseChangeFractionInverseNumerator (R' := R') 𝒜 f n K c' :=
      congrArg (baseChangeFractionInverseNumerator (R' := R') 𝒜 f n K) (Subtype.ext heq)
    _ = baseChangeFractionInverseNumerator (R' := R') 𝒜 f n l c := hc' c' rfl

/-- Every actual localized twist element has a standard-power representative.
This also covers nilpotent denominators, when the localized module is zero. -/
theorem exists_standardFraction {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (x : away 𝒜 (regularShift 𝒜 n) f) :
    ∃ (k : ℕ) (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ)),
      standardFractionLinear 𝒜 f n k a = x := by
  obtain ⟨i, a, s, hs, hx⟩ := x.property
  obtain ⟨k, hk⟩ := hs
  by_cases hz : (s : A) = 0
  · refine ⟨0, 0, Subtype.ext ?_⟩
    rw [standardFractionLinear_coe, hx]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨⟨(s : A), by rw [← hk]; exact pow_mem (Submonoid.mem_powers (f : A)) k⟩, ?_⟩
    simp only [Submonoid.smul_def, hz, zero_smul, Submodule.coe_zero]
  · have hp : (s : A) ∈ 𝒜 (k * d) := by
      rw [← hk]
      simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded k f.property
    have hi : i = k * d := DirectSum.degree_eq_of_mem_mem 𝒜 s.property hp hz
    subst i
    refine ⟨k, a, Subtype.ext ?_⟩
    rw [standardFractionLinear_coe, hx]
    congr 1
    exact Subtype.ext hk

/-- The actual target localized twist module on a base-changed standard open. -/
abbrev baseChangeAwayModule {d : ℕ} (f : 𝒜 d) (n : ℤ) :=
  away (tensorProductBaseChangeGrading (R' := R') 𝒜)
    (regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n)
    (⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
      (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩ :
        tensorProductBaseChangeGrading (R' := R') 𝒜 d)

omit [GradedAlgebra 𝒜] in
theorem baseChangeAway_maps_powers {d : ℕ} (f : 𝒜 d)
    (s : Submonoid.powers (f : A)) :
    tensorProductBaseChangePsi (R' := R') 𝒜 (s : A) ∈
      Submonoid.powers (tensorProductBaseChangePsi (R' := R') 𝒜 f) := by
  obtain ⟨k, hk⟩ := s.property
  refine ⟨k, ?_⟩
  change (tensorProductBaseChangePsi (R' := R') 𝒜 f) ^ k =
    tensorProductBaseChangePsi (R' := R') 𝒜 (s : A)
  rw [← hk, map_pow]

/-- The coefficient action on the target localized twist, through its degree-zero ring. -/
local instance baseChangeAwayCoefficientModule {d : ℕ} (f : 𝒜 d) (n : ℤ) :
    Module R' (baseChangeAwayModule (R' := R') 𝒜 f n) :=
  awayCoefficientModule (tensorProductBaseChangeGrading (R' := R') 𝒜) _ n

/-- The actual fraction map for a tensor-product base change on one standard open. -/
def baseChangeAwayFraction {d : ℕ} (f : 𝒜 d) (n : ℤ) :
    away 𝒜 (regularShift 𝒜 n) f → baseChangeAwayModule (R' := R') 𝒜 f n :=
  localizedTwistMap.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜) _ _
    (baseChangeAway_maps_powers (R' := R') 𝒜 f) n

theorem baseChangeAwayFraction_zero {d : ℕ} (f : 𝒜 d) (n : ℤ) :
    baseChangeAwayFraction (R' := R') 𝒜 f n 0 = 0 := by
  apply Subtype.ext
  exact fractionMap_zero.{u, u, u} _ _ _ (baseChangeAway_maps_powers (R' := R') 𝒜 f)

theorem baseChangeAwayFraction_add {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (x y : away 𝒜 (regularShift 𝒜 n) f) :
    baseChangeAwayFraction (R' := R') 𝒜 f n (x + y) =
      baseChangeAwayFraction (R' := R') 𝒜 f n x +
        baseChangeAwayFraction (R' := R') 𝒜 f n y := by
  apply Subtype.ext
  exact fractionMap_add.{u, u, u} _ _ _ (baseChangeAway_maps_powers (R' := R') 𝒜 f) _ _

/-- The scalar-extended fraction formula, on an actual standard numerator. -/
theorem baseChangeAwayFraction_smul_standard_coe {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (k : ℕ) (r : R') (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ)) :
    ((r • baseChangeAwayFraction (R' := R') 𝒜 f n
      (standardFractionLinear 𝒜 f n k a) : baseChangeAwayModule (R' := R') 𝒜 f n) :
        LocalizedModule.Away (tensorProductBaseChangePsi (R' := R') 𝒜 f) (R' ⊗[R] A)) =
      LocalizedModule.mk (r ⊗ₜ[R] (a : A))
        (⟨(tensorProductBaseChangePsi (R' := R') 𝒜 f) ^ k, ⟨k, rfl⟩⟩ :
          Submonoid.powers (tensorProductBaseChangePsi (R' := R') 𝒜 f)) := by
  change Localization.mk (r ⊗ₜ[R] (1 : A)) (1 : Submonoid.powers
      (tensorProductBaseChangePsi (R' := R') 𝒜 f)) •
        fractionMap.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
          (Submonoid.powers (f : A))
          (Submonoid.powers (tensorProductBaseChangePsi (R' := R') 𝒜 f))
          (baseChangeAway_maps_powers (R' := R') 𝒜 f)
          (standardFractionLinear 𝒜 f n k a).val = _
  rw [standardFractionLinear_coe, fractionMap_mk, LocalizedModule.mk_smul_mk]
  simp only [one_mul, smul_eq_mul]
  congr 1
  · change (r ⊗ₜ[R] (1 : A)) * (1 ⊗ₜ[R] (a : A)) = r ⊗ₜ[R] (a : A)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · apply Subtype.ext
    exact map_pow (tensorProductBaseChangePsi (R' := R') 𝒜) (f : A) k

/-- The actual fraction map is balanced over the original coefficient ring. -/
theorem baseChangeAwayFraction_balanced {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (c : R) (r : R') (x : away 𝒜 (regularShift 𝒜 n) f) :
    (c • r) • baseChangeAwayFraction (R' := R') 𝒜 f n x =
      r • baseChangeAwayFraction (R' := R') 𝒜 f n (c • x) := by
  obtain ⟨k, a, rfl⟩ := exists_standardFraction 𝒜 f n x
  rw [← map_smul]
  apply Subtype.ext
  rw [baseChangeAwayFraction_smul_standard_coe,
    baseChangeAwayFraction_smul_standard_coe]
  exact congrArg (fun b ↦ LocalizedModule.mk b
    (⟨(tensorProductBaseChangePsi (R' := R') 𝒜 f) ^ k, ⟨k, rfl⟩⟩ :
      Submonoid.powers (tensorProductBaseChangePsi (R' := R') 𝒜 f)))
        (TensorProduct.smul_tmul c r (a : A))

/-- The balanced additive fraction pairing descends to the actual tensor product. -/
def baseChangeAwayComparisonAddHom {d : ℕ} (f : 𝒜 d) (n : ℤ) :
    R' ⊗[R] away 𝒜 (regularShift 𝒜 n) f →+
      baseChangeAwayModule (R' := R') 𝒜 f n :=
  TensorProduct.liftAddHom
    { toFun := fun r ↦
        { toFun := fun x ↦ r • baseChangeAwayFraction (R' := R') 𝒜 f n x
          map_zero' := by rw [baseChangeAwayFraction_zero, smul_zero]
          map_add' := fun x y ↦ by rw [baseChangeAwayFraction_add, smul_add] }
      map_zero' := AddMonoidHom.ext fun x ↦ zero_smul R' _
      map_add' := fun r s ↦ AddMonoidHom.ext fun x ↦ add_smul r s _ }
    (baseChangeAwayFraction_balanced (R' := R') 𝒜 f n)

@[simp] theorem baseChangeAwayComparisonAddHom_tmul {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (r : R') (x : away 𝒜 (regularShift 𝒜 n) f) :
    baseChangeAwayComparisonAddHom (R' := R') 𝒜 f n (r ⊗ₜ[R] x) =
      r • baseChangeAwayFraction (R' := R') 𝒜 f n x := rfl

-- Use the pure-tensor computation rule rather than expanding the quotient lift during
-- scalar-linearity elaboration.
attribute [local irreducible] baseChangeAwayComparisonAddHom

theorem baseChangeAwayComparisonAddHom_smul {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (r : R') (x : R' ⊗[R] away 𝒜 (regularShift 𝒜 n) f) :
    baseChangeAwayComparisonAddHom (R' := R') 𝒜 f n (r • x) =
      r • baseChangeAwayComparisonAddHom (R' := R') 𝒜 f n x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul s x =>
    rw [TensorProduct.smul_tmul', baseChangeAwayComparisonAddHom_tmul,
      baseChangeAwayComparisonAddHom_tmul]
    exact mul_smul r s _
  | add x y hx hy =>
    let F := baseChangeAwayComparisonAddHom (R' := R') 𝒜 f n
    change F (r • (x + y)) = r • F (x + y)
    calc
      _ = F (r • x + r • y) := congrArg F (smul_add r x y)
      _ = F (r • x) + F (r • y) := F.map_add _ _
      _ = r • F x + r • F y := congrArg₂ (· + ·) hx hy
      _ = r • (F x + F y) := (smul_add r (F x) (F y)).symm
      _ = r • F (x + y) := congrArg (fun z ↦ r • z) (F.map_add x y).symm

/-- The canonical scalar-extension comparison on actual localized twist modules.
It sends `r ⊗ a/f^k` to `r ψ(a)/ψ(f)^k`. -/
def baseChangeAwayComparison {d : ℕ} (f : 𝒜 d) (n : ℤ) :
    R' ⊗[R] away 𝒜 (regularShift 𝒜 n) f →ₗ[R']
      baseChangeAwayModule (R' := R') 𝒜 f n :=
  { baseChangeAwayComparisonAddHom (R' := R') 𝒜 f n with
    map_smul' := baseChangeAwayComparisonAddHom_smul (R' := R') 𝒜 f n }

@[simp] theorem baseChangeAwayComparison_tmul {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (r : R') (x : away 𝒜 (regularShift 𝒜 n) f) :
    baseChangeAwayComparison (R' := R') 𝒜 f n (r ⊗ₜ[R] x) =
      r • baseChangeAwayFraction (R' := R') 𝒜 f n x :=
  baseChangeAwayComparisonAddHom_tmul (R' := R') 𝒜 f n r x

/-- Enlarging a standard denominator by any power preserves its fraction. -/
theorem standardFractionLinear_pow {d : ℕ} (f : 𝒜 d) (n : ℤ) (k e : ℕ)
    (a : regularShift 𝒜 n ((k * d : ℕ) : ℤ))
    (b : regularShift 𝒜 n (((k + e) * d : ℕ) : ℤ))
    (hb : (b : A) = (f : A) ^ e * (a : A)) :
    standardFractionLinear 𝒜 f n (k + e) b = standardFractionLinear 𝒜 f n k a := by
  apply Subtype.ext
  rw [standardFractionLinear_coe, standardFractionLinear_coe, hb]
  have hden : (⟨(f : A) ^ (k + e), pow_mem (Submonoid.mem_powers (f : A)) (k + e)⟩ :
      Submonoid.powers (f : A)) =
      ⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ *
        ⟨(f : A) ^ e, pow_mem (Submonoid.mem_powers (f : A)) e⟩ :=
    Subtype.ext (pow_add (f : A) k e)
  rw [hden]
  exact LocalizedModule.mk_cancel_common_right (R := A) (M := A)
    (⟨(f : A) ^ k, pow_mem (Submonoid.mem_powers (f : A)) k⟩ : Submonoid.powers (f : A))
    ⟨(f : A) ^ e, pow_mem (Submonoid.mem_powers (f : A)) e⟩ (a : A)

/-- Multiply the numerator by a fixed power to put fractions over a common denominator. -/
def standardFractionNumeratorPower {d : ℕ} (f : 𝒜 d) (n : ℤ) (k e : ℕ) :
    regularShift 𝒜 n ((k * d : ℕ) : ℤ) →ₗ[R]
      regularShift 𝒜 n (((k + e) * d : ℕ) : ℤ) where
  toFun a := ⟨(f : A) ^ e * (a : A), standardFractionNumerator_pow_mem 𝒜 f n k e a⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' r a := by
    apply Subtype.ext
    change (f : A) ^ e * (r • (a : A)) = r • ((f : A) ^ e * (a : A))
    simp only [Algebra.smul_def]
    ring

theorem standardFractionLinear_comp_power {d : ℕ} (f : 𝒜 d) (n : ℤ) (k e : ℕ) :
    (standardFractionLinear 𝒜 f n (k + e)).comp
        (standardFractionNumeratorPower 𝒜 f n k e) = standardFractionLinear 𝒜 f n k := by
  apply LinearMap.ext
  intro a
  exact standardFractionLinear_pow 𝒜 f n k e a _ rfl

/-- A tensor of localized twists also admits a single common standard denominator.
All representative witnesses are eliminated within this proposition proof. -/
theorem exists_tensor_standardFraction {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (x : R' ⊗[R] away 𝒜 (regularShift 𝒜 n) f) :
    ∃ (k : ℕ) (a : R' ⊗[R] regularShift 𝒜 n ((k * d : ℕ) : ℤ)),
      (standardFractionLinear 𝒜 f n k).baseChange R' a = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, map_zero _⟩
  | tmul r x =>
    obtain ⟨k, a, rfl⟩ := exists_standardFraction 𝒜 f n x
    exact ⟨k, r ⊗ₜ[R] a, rfl⟩
  | add x y hx hy =>
    obtain ⟨k, a, rfl⟩ := hx
    obtain ⟨l, b, rfl⟩ := hy
    let b' : R' ⊗[R] regularShift 𝒜 n (((k + l) * d : ℕ) : ℤ) :=
      (Nat.add_comm l k) ▸ (standardFractionNumeratorPower 𝒜 f n l k).baseChange R' b
    have ha := congrArg (fun F ↦ F.baseChange R')
      (standardFractionLinear_comp_power 𝒜 f n k l)
    have hb := congrArg (fun F ↦ F.baseChange R')
      (standardFractionLinear_comp_power 𝒜 f n l k)
    have hba : (standardFractionLinear 𝒜 f n (k + l)).baseChange R' b' =
        (standardFractionLinear 𝒜 f n l).baseChange R' b := by
      have transport (i j : ℕ) (h : i = j)
          (v : R' ⊗[R] regularShift 𝒜 n ((i * d : ℕ) : ℤ)) :
          (standardFractionLinear 𝒜 f n j).baseChange R' (h ▸ v) =
            (standardFractionLinear 𝒜 f n i).baseChange R' v := by
        subst j
        rfl
      exact (transport (l + k) (k + l) (Nat.add_comm l k) _).trans
        (by simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using
          congrArg (fun F ↦ F b) hb)
    refine ⟨k + l, (standardFractionNumeratorPower 𝒜 f n k l).baseChange R' a + b', ?_⟩
    rw [map_add, hba]
    congr 1
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using
      congrArg (fun F ↦ F a) ha

/-- The comparison is computed on a tensor of homogeneous numerators by the explicit
component comparison, followed by the standard fraction map. -/
theorem baseChangeAwayComparison_standard {d : ℕ} (f : 𝒜 d) (n : ℤ) (k : ℕ)
    (a : R' ⊗[R] regularShift 𝒜 n ((k * d : ℕ) : ℤ)) :
    baseChangeAwayComparison (R' := R') 𝒜 f n
        ((standardFractionLinear 𝒜 f n k).baseChange R' a) =
      standardFractionLinear (tensorProductBaseChangeGrading (R' := R') 𝒜)
        ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
          (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩ n k
        (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r a =>
    apply Subtype.ext
    rw [LinearMap.baseChange_tmul, baseChangeAwayComparison_tmul,
      baseChangeAwayFraction_smul_standard_coe, standardFractionLinear_coe,
      baseChangeShiftedComponentEquiv_coe_tmul]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- Scalar extension commutes with the actual localized twist module.
The proof uses standard numerators and their explicit component inverse; it
selects no preimage and applies to arbitrary changes of the coefficient ring. -/
theorem baseChangeAwayComparison_bijective {d : ℕ} (f : 𝒜 d) (n : ℤ) :
    Function.Bijective (baseChangeAwayComparison (R' := R') 𝒜 f n) := by
  let g : tensorProductBaseChangeGrading (R' := R') 𝒜 d :=
    ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
      (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩
  constructor
  · intro x y hxy
    obtain ⟨k, a, ha⟩ := exists_tensor_standardFraction 𝒜 f n x
    obtain ⟨l, b, hb⟩ := exists_tensor_standardFraction 𝒜 f n y
    have hstd : standardFractionLinear _ g n k
          (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n a) =
        standardFractionLinear _ g n l
          (baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((l * d : ℕ) : ℤ) n b) := by
      rw [← baseChangeAwayComparison_standard, ← baseChangeAwayComparison_standard,
        ha, hb]
      exact hxy
    have hraw := congrArg Subtype.val hstd
    simp only [standardFractionLinear_coe] at hraw
    have he := baseChangeFractionInverseNumerator_eq_of_mk_eq 𝒜 f n k l _ _ hraw
    simp only [baseChangeFractionInverseNumerator, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at he
    exact ha.symm.trans (he.trans hb)
  · intro x
    obtain ⟨k, a, ha⟩ := exists_standardFraction _ g n x
    refine ⟨(standardFractionLinear 𝒜 f n k).baseChange R'
      ((baseChangeShiftedComponentEquiv (R' := R') 𝒜 ((k * d : ℕ) : ℤ) n).symm a), ?_⟩
    rw [baseChangeAwayComparison_standard, LinearEquiv.apply_symm_apply]
    exact ha

end BaseChange
end AlgebraicGeometry.Proj.AssociatedModule.GradedMap
