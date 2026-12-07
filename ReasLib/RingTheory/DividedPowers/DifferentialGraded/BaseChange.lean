module

public import ReasLib.RingTheory.DividedPowers.Derivation
public import ReasLib.RingTheory.DividedPowers.Extension.Criteria
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.ChainAlgebra
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.BaseChange
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of derivations and compatible divided powers

The chain-DGA layer records scalar extension degreewise, including multiplication, differential,
and divided-power formulas. The independent ideal-theoretic API under `Derivation` and
`DividedPowers.Extension` remains available as a lower-level specialization.
-/

@[expose] public section

noncomputable section

universe uR uR' uA uB

open scoped TensorProduct
open CategoryTheory

namespace Derivation

section

variable {R : Type uR} {R' : Type uR'} {A : Type uA}
variable [CommRing R] [CommRing R'] [CommRing A] [Algebra R A] [Algebra R R']

/-- The scalar extension of a derivation's underlying linear map to `R' ⊗[R] A`. -/
abbrev baseChangeLinearMap (d : Derivation R A A) :
    TensorProduct R R' A →ₗ[R'] TensorProduct R R' A :=
  LinearMap.baseChange R' (d : A →ₗ[R] A)

/-- The scalar-extended linear map annihilates the unit. -/
theorem baseChangeLinearMap_one (d : Derivation R A A) :
    d.baseChangeLinearMap (R' := R') (1 : TensorProduct R R' A) = 0 := by
  simp [baseChangeLinearMap, Algebra.TensorProduct.one_def]

/-- The scalar-extended linear map satisfies the Leibniz rule. -/
theorem baseChangeLinearMap_leibniz (d : Derivation R A A)
    (x y : TensorProduct R R' A) :
    d.baseChangeLinearMap (R' := R') (x * y) =
      x • d.baseChangeLinearMap (R' := R') y +
        y • d.baseChangeLinearMap (R' := R') x := by
  change d.baseChangeLinearMap (x * y) =
    x * d.baseChangeLinearMap y + y * d.baseChangeLinearMap x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s b =>
      simp [baseChangeLinearMap, Algebra.TensorProduct.tmul_mul_tmul,
        Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add, mul_comm]
    | add y z hy hz => simp [mul_add, add_mul, hy, hz, add_add_add_comm]
  | add x z hx hz => simp [add_mul, mul_add, hx, hz, add_add_add_comm]

/-- The scalar extension of a derivation to `R' ⊗[R] A`. -/
def baseChange (d : Derivation R A A) :
    Derivation R' (TensorProduct R R' A) (TensorProduct R R' A) :=
  Derivation.mk d.baseChangeLinearMap
    (d.baseChangeLinearMap_one (R' := R'))
    (d.baseChangeLinearMap_leibniz (R' := R'))

/-- Scalar extension applies the original derivation to the right factor of a pure tensor. -/
theorem baseChange_tmul (d : Derivation R A A) (r : R') (x : A) :
    d.baseChange (R' := R') (r ⊗ₜ[R] x) = r ⊗ₜ[R] d x := by
  exact LinearMap.baseChange_tmul _ _ _

end

end Derivation

namespace DividedPowers

section

variable {R : Type uR} {R' : Type uR'} {A : Type uA}
variable [CommRing R] [CommRing R'] [CommRing A] [Algebra R A] [Algebra R R']
variable {I : Ideal A} {gamma : DividedPowers I}

/-- The canonical ring map from an algebra to its scalar extension. -/
abbrev baseChangeMap : A →+* TensorProduct R R' A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A).toRingHom

/-- An extension of divided powers is compatible with base change when its divided powers are
compatible with the scalar-extended derivation. -/
def Extension.IsCompatibleBaseChange
    (h : gamma.Extension (baseChangeMap (R := R) (R' := R') (A := A)))
    (d : Derivation R A A) : Prop :=
  h.dividedPowers.IsCompatibleWith (d.baseChange (R' := R'))

/-- Compatible base-change data satisfy the expected formula on pure tensors. -/
theorem Extension.dpow_tmul
    (h : gamma.Extension (baseChangeMap (R := R) (R' := R') (A := A)))
    (n : ℕ) (r : R') {x : A} (hx : x ∈ I) :
    h.dividedPowers.dpow n (r ⊗ₜ[R] x) =
      r ^ n • (1 ⊗ₜ[R] gamma.dpow n x) := by
  have hx' : baseChangeMap (R := R) (R' := R') (A := A) x ∈
      I.map (baseChangeMap (R := R) (R' := R') (A := A)) :=
    Ideal.mem_map_of_mem _ hx
  have ht : r ⊗ₜ[R] x = r •
      baseChangeMap (R := R) (R' := R') (A := A) x := by
    simp [baseChangeMap, TensorProduct.smul_tmul']
  rw [ht, Algebra.smul_def, h.dividedPowers.dpow_mul hx', h.2.dpow_comp x hx]
  rw [← map_pow, ← Algebra.smul_def]
  rfl

section

variable {B : Type*} [CommRing B] [Algebra R B]
variable {J : Ideal B} (δ : DividedPowers J) (D : Derivation R B B)

/-- The divided-power differential formula at two points implies the formula at their sum. -/
theorem IsCompatibleWith.d_dpow_add {x y : B} (hx : x ∈ J) (hy : y ∈ J)
    (Hx : ∀ n, D (δ.dpow (n + 1) x) = D x * δ.dpow n x)
    (Hy : ∀ n, D (δ.dpow (n + 1) y) = D y * δ.dpow n y) (n : ℕ) :
    D (δ.dpow (n + 1) (x + y)) = D (x + y) * δ.dpow n (x + y) := by
  rw [δ.dpow_add hx hy, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
  simp only [δ.dpow_zero hx, δ.dpow_zero hy, Derivation.map_one_eq_zero,
    mul_zero, zero_add, Hx, Hy]
  rw [map_add, add_comm (D x) (D y), δ.dpow_add hx hy, add_mul, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro ij hij
    ring
  · apply Finset.sum_congr rfl
    intro ij hij
    ring

/-- The divided-power differential formula at a point implies the formula at every multiple. -/
theorem IsCompatibleWith.d_dpow_mul {x : B} (hx : x ∈ J)
    (Hx : ∀ n, D (δ.dpow (n + 1) x) = D x * δ.dpow n x) (a : B) (n : ℕ) :
    D (δ.dpow (n + 1) (a * x)) = D (a * x) * δ.dpow n (a * x) := by
  have hm : x * δ.dpow n x = (n + 1 : ℕ) • δ.dpow (n + 1) x := by
    simpa [δ.dpow_one hx, Nat.cast_smul_eq_nsmul, Nat.add_comm] using
      (δ.mul_dpow (m := 1) (n := n) hx)
  rw [δ.dpow_mul hx, Derivation.leibniz, Derivation.leibniz_pow, Hx n,
    δ.dpow_mul hx, Derivation.leibniz]
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  simp only [nsmul_eq_mul] at hm ⊢
  rw [pow_succ]
  linear_combination -(a ^ n * D a) * hm

end

/-- Any existing extension of compatible divided powers remains compatible with the
scalar-extended derivation. This does not assert that an arbitrary ideal admits an extension. -/
theorem compatible_of_extension
    (gamma : DividedPowers I) (d : Derivation R A A) [gamma.IsCompatibleWith d]
    (h : gamma.Extension (baseChangeMap (R := R) (R' := R') (A := A))) :
    h.IsCompatibleBaseChange d := by
  constructor
  intro n x hx
  have H : ∀ y, y ∈ I.map (baseChangeMap (R := R) (R' := R') (A := A)) →
      ∀ k, d.baseChange (R' := R') (h.dividedPowers.dpow (k + 1) y) =
        d.baseChange (R' := R') y * h.dividedPowers.dpow k y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      intro k
      rw [h.2.dpow_comp a ha, h.2.dpow_comp a ha]
      change d.baseChange (1 ⊗ₜ[R] gamma.dpow (k + 1) a) =
        d.baseChange (1 ⊗ₜ[R] a) * (1 ⊗ₜ[R] gamma.dpow k a)
      rw [Derivation.baseChange_tmul, Derivation.baseChange_tmul,
        IsCompatibleWith.d_dpow k ha, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | zero =>
      intro k
      simp [h.dividedPowers.dpow_eval_zero (Nat.succ_ne_zero k)]
    | add y z hy hz Hy Hz =>
      exact fun k ↦ IsCompatibleWith.d_dpow_add h.dividedPowers d.baseChange hy hz Hy Hz k
    | smul a y hy Hy =>
      exact fun k ↦ IsCompatibleWith.d_dpow_mul h.dividedPowers d.baseChange hy Hy a k
  exact H x hx n

/-- Divided powers that extend along scalar extension remain compatible with the
base-changed derivation. The extension condition is essential for a general ideal. -/
theorem exists_compatibleBaseChange
    (gamma : DividedPowers I) (d : Derivation R A A) [gamma.IsCompatibleWith d]
    (h_ext : gamma.extendsAlong (baseChangeMap (R := R) (R' := R') (A := A))) :
    ∃ h : gamma.Extension (baseChangeMap (R := R) (R' := R') (A := A)),
      h.IsCompatibleBaseChange d := by
  obtain ⟨δ, hδ⟩ := h_ext
  exact ⟨⟨δ, hδ⟩, compatible_of_extension gamma d ⟨δ, hδ⟩⟩

/-- Flat scalar extension supplies the extension condition for an arbitrary divided-power
ideal. No flatness assumption is needed for graded divided-power base change (Tag 09PL). -/
theorem exists_compatibleBaseChange_of_flat [Module.Flat R R']
    (gamma : DividedPowers I) (d : Derivation R A A) [gamma.IsCompatibleWith d] :
    ∃ h : gamma.Extension (baseChangeMap (R := R) (R' := R') (A := A)),
      h.IsCompatibleBaseChange d := by
  apply exists_compatibleBaseChange gamma d
  apply extendsAlong_of_flat
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := R') (B := A)
  change (algebraMap A (TensorProduct R R' A)).Flat
  rw [RingHom.flat_algebraMap_iff]
  exact Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight R A R').symm.toLinearEquiv

end

end DividedPowers

namespace DividedPowerChainAlgebra

section

variable {R : Type uR} {R' : Type uR'}
variable [CommRing R] [CommRing R'] [Algebra R R']

/-- A scalar-extension model of a divided-power chain DGA. Its homogeneous pieces are explicitly
identified with `R' ⊗[R] A_n`, and every structure map satisfies the expected pure-tensor formula.
-/
@[stacks 09PL "base-change model"]
structure BaseChange (A : DividedPowerChainAlgebra.{uR, uA} R) where
  /-- The scalar-extended divided-power chain DGA. -/
  algebra : DividedPowerChainAlgebra.{uR', uB} R'
  /-- The canonical scalar-extension identification in every nonnegative degree. -/
  pieceIso (n : ℕ) :
    (R' ⊗[R] A.toChainDGAlgebra.nonnegativePiece n) ≃ₗ[R']
      algebra.toChainDGAlgebra.nonnegativePiece n
  /-- The tensor of the original unit is the unit after base change. -/
  map_one : pieceIso 0 (1 ⊗ₜ[R] A.toChainDGAlgebra.one) =
    algebra.toChainDGAlgebra.one
  /-- Homogeneous multiplication is the scalar extension of the original multiplication. -/
  map_mul (n m : ℕ) (r s : R')
      (x : A.toChainDGAlgebra.nonnegativePiece n)
      (y : A.toChainDGAlgebra.nonnegativePiece m) :
    pieceIso (n + m) ((r * s) ⊗ₜ[R] A.toChainDGAlgebra.nonnegativeMul x y) =
      algebra.toChainDGAlgebra.nonnegativeMul
        (pieceIso n (r ⊗ₜ[R] x)) (pieceIso m (s ⊗ₜ[R] y))
  /-- The differential acts on the original homogeneous factor of a pure tensor. -/
  map_d (n : ℕ+) (r : R') (x : A.toChainDGAlgebra.nonnegativePiece n) :
    algebra.toChainDGAlgebra.nonnegativeDifferential n (pieceIso n (r ⊗ₜ[R] x)) =
      pieceIso ((n : ℕ) - 1)
        (r ⊗ₜ[R] A.toChainDGAlgebra.nonnegativeDifferential n x)
  /-- Divided powers satisfy `γ_n(r ⊗ x) = r^n ⊗ γ_n(x)` on homogeneous positive-even inputs. -/
  map_gamma (n d : ℕ) (r : R')
      (x : A.toChainDGAlgebra.nonnegativePiece (2 * (d + 1))) :
    algebra.gamma.gammaPiece n d
        (pieceIso (2 * (d + 1)) (r ⊗ₜ[R] x)) =
      pieceIso (2 * (n * (d + 1)))
        ((r ^ n) ⊗ₜ[R] A.gamma.gammaPiece n d x)

namespace BaseChange

variable {A : DividedPowerChainAlgebra.{uR, uA} R}

/-- Forgetting the differential from a chain-DGA base-change model gives the underlying
divided-power graded base-change model. -/
@[stacks 09PL "underlying graded base-change model"]
def toGraded (X : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    A.toGradedAlgebra.BaseChange (S := R') where
  algebra := X.algebra.toGradedAlgebra
  pieceIso := X.pieceIso
  map_one := X.map_one
  map_mul := X.map_mul
  map_gamma := X.map_gamma

/-- The canonical comparison on each homogeneous piece of two scalar-extension models. -/
def comparisonPiece (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℕ) :
    X.algebra.toChainDGAlgebra.nonnegativePiece n ≃ₗ[R']
      Y.algebra.toChainDGAlgebra.nonnegativePiece n :=
  (X.pieceIso n).symm.trans (Y.pieceIso n)

/-- The homogeneous comparison from a base-change model to itself is the identity. -/
theorem comparisonPiece_self (X : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℕ) :
    X.comparisonPiece X n = LinearEquiv.refl R' _ := by
  exact (X.pieceIso n).symm_trans_self

/-- Homogeneous comparisons between base-change models compose transitively. -/
theorem comparisonPiece_trans (X Y Z : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℕ) :
    (X.comparisonPiece Y n).trans (Y.comparisonPiece Z n) =
      X.comparisonPiece Z n := by
  ext x
  simp [comparisonPiece, LinearEquiv.trans_apply]

/-- The base-change comparison preserves the graded unit. -/
theorem comparisonPiece_one (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.comparisonPiece Y 0 X.algebra.toChainDGAlgebra.one =
      Y.algebra.toChainDGAlgebra.one := by
  rw [← X.map_one, comparisonPiece, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Y.map_one]

/-- The base-change comparison preserves homogeneous multiplication. -/
theorem comparisonPiece_mul (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n m : ℕ)
    (x : X.algebra.toChainDGAlgebra.nonnegativePiece n)
    (y : X.algebra.toChainDGAlgebra.nonnegativePiece m) :
    X.comparisonPiece Y (n + m) (X.algebra.toChainDGAlgebra.nonnegativeMul x y) =
      Y.algebra.toChainDGAlgebra.nonnegativeMul
        (X.comparisonPiece Y n x) (X.comparisonPiece Y m y) := by
  obtain ⟨x, rfl⟩ := (X.pieceIso n).surjective x
  obtain ⟨y, rfl⟩ := (X.pieceIso m).surjective y
  induction x using TensorProduct.induction_on with
  | zero => simp [comparisonPiece, ChainDGAlgebra.zero_nonnegativeMul]
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp [comparisonPiece, ChainDGAlgebra.nonnegativeMul_zero]
    | tmul s b =>
      rw [← X.map_mul]
      simp only [comparisonPiece, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]
      exact Y.map_mul n m r s a b
    | add y z hy hz =>
      simpa only [map_add, ChainDGAlgebra.nonnegativeMul_add] using congrArg₂ (· + ·) hy hz
  | add x z hx hz =>
    simpa only [map_add, ChainDGAlgebra.add_nonnegativeMul] using congrArg₂ (· + ·) hx hz

/-- The degreewise comparison of two base-change models as a graded-algebra homomorphism. -/
def gradedComparison (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.algebra.toChainDGAlgebra.nonnegativePart ⟶
      Y.algebra.toChainDGAlgebra.nonnegativePart where
  map n := (X.comparisonPiece Y n).toLinearMap
  map_one := X.comparisonPiece_one Y
  map_mul := X.comparisonPiece_mul Y

/-- The graded comparison from a base-change model to itself is the identity. -/
theorem gradedComparison_self (X : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.gradedComparison X = 𝟙 X.algebra.toChainDGAlgebra.nonnegativePart := by
  change NonnegGradedAlgebra.Hom.mk _ _ _ = NonnegGradedAlgebra.Hom.mk _ _ _
  congr 1
  funext n
  exact congrArg LinearEquiv.toLinearMap (X.comparisonPiece_self n)

/-- Graded comparisons between base-change models compose transitively. -/
theorem gradedComparison_comp (X Y Z : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.gradedComparison Y ≫ Y.gradedComparison Z = X.gradedComparison Z := by
  change NonnegGradedAlgebra.Hom.mk _ _ _ = NonnegGradedAlgebra.Hom.mk _ _ _
  congr 1
  funext n
  exact congrArg LinearEquiv.toLinearMap (X.comparisonPiece_trans Y Z n)

/-- The graded comparison preserves the base-changed divided powers. -/
theorem gradedComparison_map_gamma (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℕ)
    (x : X.algebra.toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    (X.gradedComparison Y).evenMap (X.algebra.gamma n x) =
      Y.algebra.gamma n ((X.gradedComparison Y).evenPositiveMap x) := by
  exact X.toGraded.gradedComparison_map_gamma Y.toGraded n x

/-- The canonical divided-power graded-algebra comparison between two base-change models. -/
def dpComparison (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.algebra.toGradedAlgebra ⟶ Y.algebra.toGradedAlgebra where
  toGradedHom := X.gradedComparison Y
  map_gamma := X.gradedComparison_map_gamma Y

/-- The graded comparison underlying a chain-DGA base-change model is the canonical comparison
of its underlying graded base-change models. -/
theorem toGraded_comparison (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.toGraded.comparison Y.toGraded = X.dpComparison Y := by
  rfl

/-- Forgetting divided powers from the graded comparison recovers the explicit graded-algebra
comparison. -/
@[simp]
theorem dpComparison_toGradedHom (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.dpComparison Y).toGradedHom = X.gradedComparison Y := by
  rfl

/-- The divided-power graded comparison from a base-change model to itself is the identity. -/
@[simp]
theorem dpComparison_self (X : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.dpComparison X = 𝟙 X.algebra.toGradedAlgebra := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext_toGradedHom
  exact X.gradedComparison_self

/-- Divided-power graded comparisons between base-change models compose transitively. -/
@[simp]
theorem dpComparison_comp (X Y Z : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.dpComparison Y ≫ Y.dpComparison Z = X.dpComparison Z := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext_toGradedHom
  exact X.gradedComparison_comp Y Z

/-- The explicit homogeneous linear map underlying the comparison of two base-change models.
It uses the tensor-product comparison in nonnegative degrees and the zero map in negative
degrees, where both chain DGAs are supported trivially. -/
def comparisonLinearMap (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℤ) :
    X.algebra.toChainDGAlgebra.X n →ₗ[R'] Y.algebra.toChainDGAlgebra.X n :=
  if hn : 0 ≤ n then
    (ChainDGAlgebra.ModuleCat.castLinearMap Y.algebra.toChainDGAlgebra
      (Int.toNat_of_nonneg hn)).comp
      ((X.comparisonPiece Y n.toNat).toLinearMap.comp
        (ChainDGAlgebra.ModuleCat.castLinearMap X.algebra.toChainDGAlgebra
          (Int.toNat_of_nonneg hn).symm))
  else
    0

/-- In a natural degree, the homogeneous comparison is the tensor-product comparison. -/
theorem comparisonLinearMap_ofNat (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℕ) :
    X.comparisonLinearMap Y n = (X.comparisonPiece Y n).toLinearMap := by
  ext x
  rfl

/-- Homogeneous comparison commutes with transport of the integer degree. -/
theorem comparisonLinearMap_cast (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A)
    {i j : ℤ} (h : i = j) (x : X.algebra.toChainDGAlgebra.X i) :
    X.comparisonLinearMap Y j
        (ChainDGAlgebra.ModuleCat.castLinearMap X.algebra.toChainDGAlgebra h x) =
      ChainDGAlgebra.ModuleCat.castLinearMap Y.algebra.toChainDGAlgebra h
        (X.comparisonLinearMap Y i x) := by
  subst j
  rfl

/-- Homogeneous comparisons intertwine the differentials in positive natural degrees. -/
theorem comparisonPiece_d (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A)
    (n : ℕ+) (x : X.algebra.toChainDGAlgebra.nonnegativePiece n) :
    Y.algebra.toChainDGAlgebra.nonnegativeDifferential n (X.comparisonPiece Y n x) =
      X.comparisonPiece Y ((n : ℕ) - 1)
        (X.algebra.toChainDGAlgebra.nonnegativeDifferential n x) := by
  obtain ⟨x, rfl⟩ := (X.pieceIso n).surjective x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    simp only [comparisonPiece, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [X.map_d, Y.map_d, LinearEquiv.symm_apply_apply]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- The explicit homogeneous comparisons commute with the chain differentials. -/
theorem comparisonLinearMap_comm (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    ModuleCat.ofHom (X.comparisonLinearMap Y i) ≫
        Y.algebra.toChainDGAlgebra.toChainComplex.d i j =
      X.algebra.toChainDGAlgebra.toChainComplex.d i j ≫
        ModuleCat.ofHom (X.comparisonLinearMap Y j) := by
  change j + 1 = i at hij
  by_cases hj : j < 0
  · exact (Y.algebra.toChainDGAlgebra.isZero_X_of_neg j hj).eq_of_tgt _ _
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = j :=
      ⟨j.toNat, Int.toNat_of_nonneg (le_of_not_gt hj)⟩
    subst i
    ext x
    have h := X.comparisonPiece_d Y ⟨n + 1, Nat.succ_pos n⟩ x
    change Y.algebra.toChainDGAlgebra.toChainComplex.d (n + 1 : ℕ) (n : ℤ)
        (X.comparisonLinearMap Y (n + 1 : ℕ) x) =
      X.comparisonLinearMap Y n
        (X.algebra.toChainDGAlgebra.toChainComplex.d (n + 1 : ℕ) (n : ℤ) x)
    have hidx : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    change ChainDGAlgebra.ModuleCat.castLinearMap Y.algebra.toChainDGAlgebra hidx
        (Y.algebra.toChainDGAlgebra.d (n + 1 : ℕ)
          (X.comparisonLinearMap Y (n + 1 : ℕ) x)) =
      X.comparisonLinearMap Y n
        (ChainDGAlgebra.ModuleCat.castLinearMap X.algebra.toChainDGAlgebra hidx
          (X.algebra.toChainDGAlgebra.d (n + 1 : ℕ) x)) at h
    rw [X.comparisonLinearMap_cast Y] at h
    have h' := congrArg
      (ChainDGAlgebra.ModuleCat.castLinearMap Y.algebra.toChainDGAlgebra hidx.symm) h
    dsimp only [ChainDGAlgebra.ModuleCat.castLinearMap] at h'
    have h'' :
        Y.algebra.toChainDGAlgebra.toChainComplex.d (n + 1 : ℕ)
            (((n + 1 : ℕ) : ℤ) - 1)
            (X.comparisonLinearMap Y (n + 1 : ℕ) x) =
          X.comparisonLinearMap Y (((n + 1 : ℕ) : ℤ) - 1)
            (X.algebra.toChainDGAlgebra.toChainComplex.d (n + 1 : ℕ)
              (((n + 1 : ℕ) : ℤ) - 1) x) := by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, cast_cast, cast_eq] using h'
    exact hidx ▸ h''


/-- The explicit chain map comparing two scalar-extension models. -/
def comparisonChainMap (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.algebra.toChainDGAlgebra.toChainComplex ⟶
      Y.algebra.toChainDGAlgebra.toChainComplex where
  f n := ModuleCat.ofHom (X.comparisonLinearMap Y n)
  comm' := X.comparisonLinearMap_comm Y

/-- The explicit comparison chain map preserves the homogeneous unit. -/
theorem comparisonChainMap_one (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.comparisonChainMap Y).f 0 X.algebra.toChainDGAlgebra.one =
      Y.algebra.toChainDGAlgebra.one := by
  exact X.comparisonPiece_one Y

/-- The explicit comparison chain map preserves homogeneous multiplication. -/
theorem comparisonChainMap_mul (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n m : ℤ)
    (x : X.algebra.toChainDGAlgebra.X n) (y : X.algebra.toChainDGAlgebra.X m) :
    (X.comparisonChainMap Y).f (n + m) (X.algebra.toChainDGAlgebra.mul n m x y) =
      Y.algebra.toChainDGAlgebra.mul n m
        ((X.comparisonChainMap Y).f n x) ((X.comparisonChainMap Y).f m y) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ℤ) = n :=
      ⟨n.toNat, Int.toNat_of_nonneg hn⟩
    by_cases hm : 0 ≤ m
    · obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ℤ) = m :=
        ⟨m.toNat, Int.toNat_of_nonneg hm⟩
      have h := X.comparisonPiece_mul Y a b x y
      change X.comparisonLinearMap Y (a + b : ℕ)
          (ChainDGAlgebra.ModuleCat.castLinearMap X.algebra.toChainDGAlgebra
            (ChainDGAlgebra.ofNat_add a b) (X.algebra.toChainDGAlgebra.mul a b x y)) =
        ChainDGAlgebra.ModuleCat.castLinearMap Y.algebra.toChainDGAlgebra
          (ChainDGAlgebra.ofNat_add a b)
          (Y.algebra.toChainDGAlgebra.mul a b
            (X.comparisonLinearMap Y a x) (X.comparisonLinearMap Y b y)) at h
      rw [X.comparisonLinearMap_cast Y] at h
      have h' := congrArg
        (ChainDGAlgebra.ModuleCat.castLinearMap Y.algebra.toChainDGAlgebra
          (ChainDGAlgebra.ofNat_add a b).symm) h
      change X.comparisonLinearMap Y (a + b)
          (X.algebra.toChainDGAlgebra.mul a b x y) =
        Y.algebra.toChainDGAlgebra.mul a b
          (X.comparisonLinearMap Y a x) (X.comparisonLinearMap Y b y)
      simpa only [ChainDGAlgebra.ModuleCat.castLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk, cast_cast, cast_eq] using h'
    · letI := ModuleCat.subsingleton_of_isZero
        (X.algebra.toChainDGAlgebra.isZero_X_of_neg m (lt_of_not_ge hm))
      have hy : y = 0 := Subsingleton.elim _ _
      simp [hy]
  · letI := ModuleCat.subsingleton_of_isZero
      (X.algebra.toChainDGAlgebra.isZero_X_of_neg n (lt_of_not_ge hn))
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]

/-- The explicit chain-DGA comparison between two scalar-extension models. -/
def comparisonChainHom (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    ChainDGAlgebra.Hom X.algebra.toChainDGAlgebra Y.algebra.toChainDGAlgebra where
  toChainMap := X.comparisonChainMap Y
  map_one := X.comparisonChainMap_one Y
  map_mul := X.comparisonChainMap_mul Y

/-- The explicit chain-DGA comparison preserves the base-changed divided powers. -/
theorem comparisonChainHom_map_gamma (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℕ)
    (x : X.algebra.toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    (X.comparisonChainHom Y).nonnegativePart.evenMap (X.algebra.gamma n x) =
      Y.algebra.gamma n
        ((X.comparisonChainHom Y).nonnegativePart.evenPositiveMap x) := by
  exact X.gradedComparison_map_gamma Y n x

/-- The canonical divided-power chain-DGA comparison between two scalar-extension models. -/
def chainComparison (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.algebra ⟶ Y.algebra where
  toChainHom := X.comparisonChainHom Y
  map_gamma := X.comparisonChainHom_map_gamma Y

/-- Forgetting divided powers from the canonical comparison recovers the explicit chain-DGA
comparison. -/
@[simp]
theorem chainComparison_toChainHom (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.chainComparison Y).toChainHom = X.comparisonChainHom Y := by
  rfl

/-- The canonical comparison acts in every integer degree by the explicit homogeneous linear
comparison. -/
@[simp]
theorem chainComparison_apply_int (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (i : ℤ)
    (x : X.algebra.toChainDGAlgebra.X i) :
    (X.chainComparison Y).toChainHom i x = X.comparisonLinearMap Y i x := by
  rfl

/-- A divided-power chain-DGA map agrees with the canonical comparison when it induces the
degreewise tensor-product comparison in every nonnegative degree. -/
def AgreesOnPieces (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A)
    (f : X.algebra ⟶ Y.algebra) : Prop :=
  ∀ (n : ℕ) (x : X.algebra.toChainDGAlgebra.nonnegativePiece n),
    f.toChainHom.toChainMap.f (n : ℤ) x = X.comparisonPiece Y n x

/-- The canonical chain comparison agrees with the tensor-product comparison on every
nonnegative homogeneous piece. -/
theorem chainComparison_agrees (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.AgreesOnPieces Y (X.chainComparison Y) := by
  intro n x
  rfl

/-- The canonical chain comparison acts by the degreewise tensor-product comparison. -/
theorem chainComparison_apply (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) (n : ℕ)
    (x : X.algebra.toChainDGAlgebra.nonnegativePiece n) :
    (X.chainComparison Y).toChainHom.toChainMap.f (n : ℤ) x =
      X.comparisonPiece Y n x := by
  rfl

/-- Any divided-power chain-DGA map agreeing on the scalar-extended pieces is the canonical
comparison. -/
theorem chainComparison_unique (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A)
    (f : X.algebra ⟶ Y.algebra) (hf : X.AgreesOnPieces Y f) :
    f = X.chainComparison Y := by
  have h : f.toChainHom.toChainMap = (X.chainComparison Y).toChainHom.toChainMap := by
    ext i x
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = i :=
        ⟨i.toNat, Int.toNat_of_nonneg hi⟩
      exact hf n x
    · letI := ModuleCat.subsingleton_of_isZero
        (Y.algebra.toChainDGAlgebra.isZero_X_of_neg i (lt_of_not_ge hi))
      exact Subsingleton.elim _ _
  change DividedPowerChainAlgebra.Hom.mk _ _ = DividedPowerChainAlgebra.Hom.mk _ _
  congr 1
  exact ChainDGAlgebra.Hom.ext_toChainMap h

/-- There is a unique divided-power chain-DGA comparison inducing the tensor-product comparison
on every nonnegative homogeneous piece. -/
theorem existsUnique_chainComparison (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    ∃! f : X.algebra ⟶ Y.algebra, X.AgreesOnPieces Y f := by
  exact ⟨X.chainComparison Y, X.chainComparison_agrees Y,
    fun f hf ↦ X.chainComparison_unique Y f hf⟩

/-- Restricting the chain-DGA comparison to the nonnegative graded algebra recovers the explicit
divided-power graded comparison. -/
theorem chainComparison_toGradedHom (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.chainComparison Y).toGradedHom = X.dpComparison Y := by
  rfl

/-- The canonical comparison from a base-change model to itself is the identity. -/
@[simp]
theorem chainComparison_self (X : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.chainComparison X = 𝟙 X.algebra := by
  apply (X.chainComparison_unique X (𝟙 X.algebra) ?_).symm
  intro n x
  change x = X.comparisonPiece X n x
  rw [X.comparisonPiece_self]
  rfl

/-- Canonical comparisons between base-change models compose transitively. -/
@[simp]
theorem chainComparison_comp (X Y Z : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.chainComparison Y ≫ Y.chainComparison Z = X.chainComparison Z := by
  apply X.chainComparison_unique Z
  intro n x
  change Y.comparisonPiece Z n (X.comparisonPiece Y n x) = X.comparisonPiece Z n x
  simp [comparisonPiece]

/-- The forward and backward comparisons between two base-change models compose to the identity
on the source model. -/
theorem chainComparison_hom_inv_id (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.chainComparison Y ≫ Y.chainComparison X = 𝟙 X.algebra := by
  rw [X.chainComparison_comp Y X, X.chainComparison_self]

/-- The backward and forward comparisons between two base-change models compose to the identity
on the target model. -/
theorem chainComparison_inv_hom_id (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    Y.chainComparison X ≫ X.chainComparison Y = 𝟙 Y.algebra := by
  rw [Y.chainComparison_comp X Y, Y.chainComparison_self]

/-- The canonical isomorphism between two scalar-extension models. -/
@[stacks 09PL "canonical scalar-extension comparison"]
def comparisonIso (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) : X.algebra ≅ Y.algebra where
  hom := X.chainComparison Y
  inv := Y.chainComparison X
  hom_inv_id := X.chainComparison_hom_inv_id Y
  inv_hom_id := X.chainComparison_inv_hom_id Y

/-- The forward map of the canonical base-change isomorphism is the canonical comparison. -/
@[simp]
theorem comparisonIso_hom (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.comparisonIso Y).hom = X.chainComparison Y := by
  rfl

/-- The inverse map of the canonical base-change isomorphism is the reverse comparison. -/
@[simp]
theorem comparisonIso_inv (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.comparisonIso Y).inv = Y.chainComparison X := by
  rfl

/-- The canonical isomorphism from a scalar-extension model to itself is the identity
isomorphism. -/
@[simp]
theorem comparisonIso_self (X : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    X.comparisonIso X = Iso.refl X.algebra := by
  ext
  exact X.chainComparison_self

/-- Reversing a canonical scalar-extension isomorphism exchanges its two models. -/
@[simp]
theorem comparisonIso_symm (X Y : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.comparisonIso Y).symm = Y.comparisonIso X := by
  ext <;> rfl

/-- Canonical scalar-extension isomorphisms compose transitively. -/
@[simp]
theorem comparisonIso_trans (X Y Z : BaseChange.{uR, uR', uA, uB} (R' := R') A) :
    (X.comparisonIso Y).trans (Y.comparisonIso Z) = X.comparisonIso Z := by
  ext
  exact X.chainComparison_comp Y Z

end BaseChange

/-- Lemma 23.6.7 (Tag 09PL): every compatible divided-power chain DGA admits a scalar-extension
model along a ring map. -/
@[stacks 09PL]
theorem nonemptyBaseChange (A : DividedPowerChainAlgebra.{uR, uA} R) :
    Nonempty (BaseChange.{uR, uR', uA, max uR' uA} (R' := R') A) := sorry

end

end DividedPowerChainAlgebra
