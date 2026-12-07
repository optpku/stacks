module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section

noncomputable section

universe u v w

open scoped TensorProduct DirectSum

namespace WeilCohomology


namespace Tate

/-- The external Tate line F(n), formed from tensor powers of L or its dual. -/
abbrev Power (F : Type u) [Field F] (L : Type v) [AddCommGroup L] [Module F L] :
    ℤ → Type (max u v)
  | .ofNat n => TensorPower F n L
  | .negSucc n => TensorPower F (n + 1) (Module.Dual F L)

instance powerAddCommGroup (F : Type u) [Field F] (L : Type v)
    [AddCommGroup L] [Module F L] : (n : ℤ) → AddCommGroup (Power F L n)
  | .ofNat n => inferInstanceAs (AddCommGroup (TensorPower F n L))
  | .negSucc n => inferInstanceAs (AddCommGroup (TensorPower F (n + 1) (Module.Dual F L)))

instance powerModule (F : Type u) [Field F] (L : Type v)
    [AddCommGroup L] [Module F L] : (n : ℤ) → Module F (Power F L n)
  | .ofNat n => inferInstanceAs (Module F (TensorPower F n L))
  | .negSucc n => inferInstanceAs (Module F (TensorPower F (n + 1) (Module.Dual F L)))

/-- Coordinate adapter on a one-dimensional line. This choice is not part of
the canonical Tate tensor operations. -/
def lineCoordinate {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1) : L ≃ₗ[F] F :=
  (Module.basisUnique Unit hL).equivFun ≪≫ₗ LinearEquiv.funUnique Unit F F

/-- Tensor-power coordinates induced by a specified coordinate on the line. -/
def tensorCoordinate {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (e : L ≃ₗ[F] F) :
    (n : ℕ) → TensorPower F n L ≃ₗ[F] F
  | 0 => PiTensorProduct.isEmptyEquiv (Fin 0)
  | n + 1 => (TensorPower.mulEquiv (R := F) (M := L) (n := n) (m := 1)).symm ≪≫ₗ
      TensorProduct.congr (tensorCoordinate e n)
        ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)) ≪≫ₗ e) ≪≫ₗ
      TensorProduct.lid F F

/-- Coordinates on positive and negative Tate powers. These are auxiliary
coordinates; the twisted objects themselves are external tensor products. -/
def coordinate {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1) :
    (n : ℤ) → Power F L n ≃ₗ[F] F
  | .ofNat n => tensorCoordinate (lineCoordinate hL) n
  | .negSucc n => tensorCoordinate
      ((lineCoordinate hL).dualMap.symm ≪≫ₗ LinearMap.ringLmapEquivSelf F F F) (n + 1)

/-- An n-th twist of a vector space. It is not a summand of that vector space. -/
abbrev Twist (F : Type u) [Field F] (L : Type v) [AddCommGroup L] [Module F L]
    (M : Type w) [AddCommGroup M] [Module F M] (n : ℤ) := M ⊗[F] Power F L n

def trivialization {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (M : Type w) [AddCommGroup M] [Module F M] (n : ℤ) : Twist F L M n ≃ₗ[F] M :=
  TensorProduct.congr (LinearEquiv.refl F M) (coordinate hL n) ≪≫ₗ TensorProduct.rid F M

@[simp] theorem trivialization_tmul {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (M : Type w) [AddCommGroup M] [Module F M] (n : ℤ) (a : M) (t : Power F L n) :
    trivialization hL M n (a ⊗ₜ[F] t) = coordinate hL n t • a := by
  simp [trivialization]

/-- Coordinates commute with tensoring a genuine linear map by the identity. -/
theorem trivialization_map {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) (n : ℤ) :
    (trivialization hL N n).toLinearMap.comp (TensorProduct.map f LinearMap.id) =
      f.comp (trivialization hL M n).toLinearMap := by
  ext a t
  simp

/-- Reindex a Tate power along an equality of integers. -/
def powerCongr {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    {r s : ℤ} (h : r = s) : Power F L r ≃ₗ[F] Power F L s := by
  subst s
  exact LinearEquiv.refl F _

@[simp] theorem powerCongr_trans_apply {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] {r s t : ℤ} (h : r = s) (h' : s = t)
    (x : Power F L r) : powerCongr h' (powerCongr h x) = powerCongr (h.trans h') x := by
  subst s
  subst t
  rfl

/-- On nonnegative powers reindexing agrees with tensor-power reindexing. -/
theorem powerCongr_ofNat {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] {n m : ℕ} (h : (n : ℤ) = (m : ℤ)) :
    powerCongr (F := F) (L := L) h = TensorPower.cast F L (by omega : n = m) := by
  have hn : n = m := by omega
  subst m
  simp [powerCongr, TensorPower.cast_refl]

/-- The tensor unit, without a coordinate on the line. -/
def unit {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L] :
    F ≃ₗ[F] Power F L 0 :=
  (PiTensorProduct.isEmptyEquiv (Fin 0)).symm

/-- A one-fold tensor power is the line itself. -/
def oneEquiv {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L] :
    Power F L 1 ≃ₗ[F] L := PiTensorProduct.subsingletonEquiv (0 : Fin 1)

/-- Actual dual evaluation, with the line on the left. -/
def evaluation {F : Type u} [Field F] (L : Type v) [AddCommGroup L] [Module F L] :
    L ⊗[F] Module.Dual F L →ₗ[F] F :=
  (TensorProduct.lift (LinearMap.id : Module.Dual F L →ₗ[F] Module.Dual F L)).comp
    (TensorProduct.comm F L (Module.Dual F L)).toLinearMap

@[simp] theorem evaluation_tmul {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (x : L) (ell : Module.Dual F L) :
    evaluation L (x ⊗ₜ[F] ell) = ell x := rfl

/-- Evaluation is invertible for a line. Coordinates occur only in this proof. -/
theorem evaluation_bijective {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1) :
    Function.Bijective (evaluation (F := F) L) := by
  let e := lineCoordinate hL
  let d := e.dualMap.symm ≪≫ₗ LinearMap.ringLmapEquivSelf F F F
  let c := TensorProduct.congr e d ≪≫ₗ TensorProduct.lid F F
  have hc : c.toLinearMap = evaluation L := by
    ext x ell
    change e x * ell (e.symm 1) = ell x
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    apply e.injective
    simp
  rw [← hc]
  exact c.bijective

/-- The unique inverse of actual evaluation; its bijectivity is proved above. -/
def evaluationEquiv {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1) :
    L ⊗[F] Module.Dual F L ≃ₗ[F] F :=
  LinearEquiv.ofBijective (evaluation L) (evaluation_bijective hL)

/-- Split off the final factor of a tensor power. -/
def tensorSnoc {F : Type u} [Field F] (L : Type v) [AddCommGroup L] [Module F L]
    (n : ℕ) : TensorPower F (n + 1) L ≃ₗ[F] TensorPower F n L ⊗[F] L :=
  (TensorPower.mulEquiv (n := n) (m := 1)).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl F _) oneEquiv

/-- Cancel positive and negative powers by successively evaluating a line
against its genuine dual. No line coordinate is used in this recursion. -/
def cancel {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    (hL : Module.finrank F L = 1) : (n m : ℕ) →
    TensorPower F n L ⊗[F] TensorPower F m (Module.Dual F L) ≃ₗ[F]
      Power F L ((n : ℤ) - (m : ℤ))
  | 0, 0 => TensorProduct.congr unit.symm unit.symm ≪≫ₗ TensorProduct.lid F F ≪≫ₗ unit
  | 0, m + 1 => TensorProduct.congr unit.symm (LinearEquiv.refl F _) ≪≫ₗ
      TensorProduct.lid F _ ≪≫ₗ powerCongr (r := Int.negSucc m) (by simp only [Int.negSucc_eq]; omega)
  | n + 1, 0 => TensorProduct.congr (LinearEquiv.refl F _) unit.symm ≪≫ₗ
      TensorProduct.rid F _ ≪≫ₗ powerCongr (F := F) (L := L) (r := Int.ofNat (n + 1))
        (by simp only [Int.ofNat_eq_natCast]; omega)
  | n + 1, m + 1 =>
      TensorProduct.congr (tensorSnoc L n) (tensorSnoc (Module.Dual F L) m) ≪≫ₗ
      TensorProduct.tensorTensorTensorComm F _ L _ (Module.Dual F L) ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl F _) (evaluationEquiv hL) ≪≫ₗ
      TensorProduct.rid F _ ≪≫ₗ cancel hL n m ≪≫ₗ powerCongr (by omega)

/-- Canonical multiplication: concatenate powers of the same sign, and
contract opposite signs by dual evaluation. -/
def mul {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    (hL : Module.finrank F L = 1) (r s : ℤ) :
    Power F L r ⊗[F] Power F L s ≃ₗ[F] Power F L (r + s) :=
  match r, s with
  | .ofNat n, .ofNat m => TensorPower.mulEquiv (n := n) (m := m) ≪≫ₗ
      powerCongr (F := F) (L := L) (r := Int.ofNat (n + m))
        (by simp only [Int.ofNat_eq_natCast]; omega)
  | .ofNat n, .negSucc m => cancel hL n (m + 1) ≪≫ₗ powerCongr (by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)
  | .negSucc n, .ofNat m => TensorProduct.comm F _ _ ≪≫ₗ
      cancel hL m (n + 1) ≪≫ₗ powerCongr (by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)
  | .negSucc n, .negSucc m => TensorPower.mulEquiv ≪≫ₗ
      TensorPower.cast F (Module.Dual F L)
        (show (n + 1) + (m + 1) = (n + m + 1) + 1 by omega) ≪≫ₗ
      powerCongr (show Int.negSucc (n + m + 1) = Int.negSucc n + Int.negSucc m by omega)

/-- Perfect pairing of opposite Tate powers, induced by actual evaluation. -/
def pairing {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    (hL : Module.finrank F L = 1) (n : ℤ) :
    Power F L n ⊗[F] Power F L (-n) ≃ₗ[F] F :=
  mul hL n (-n) ≪≫ₗ powerCongr (add_neg_cancel n) ≪≫ₗ unit.symm

/-- Tensoring with the Tate line raises the external index canonically. -/
def shift {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    (hL : Module.finrank F L = 1) (M : Type w) [AddCommGroup M] [Module F M]
    (n : ℤ) : Twist F L M n ⊗[F] L ≃ₗ[F] Twist F L M (n + 1) :=
  TensorProduct.congr (LinearEquiv.refl F _) oneEquiv.symm ≪≫ₗ
    TensorProduct.assoc F M (Power F L n) (Power F L 1) ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl F M) (mul hL n 1)

/-- Tensor a linear map with the identity of the external Tate power. -/
def twistMap {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) (n : ℤ) : Twist F L M n →ₗ[F] Twist F L N n :=
  TensorProduct.map f LinearMap.id

/-- Coordinate adapter transporting a map between possibly different twists.
Changing the twist index requires this auxiliary choice; use `twistMap` when
the index is unchanged. -/
def map {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    (hL : Module.finrank F L = 1) {M : Type w} {N : Type*}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) (r s : ℤ) : Twist F L M r →ₗ[F] Twist F L N s :=
  (trivialization hL N s).symm.toLinearMap.comp
    (f.comp (trivialization hL M r).toLinearMap)

/-- Exterior product on external twists, with the middle factors interchanged
and the two Tate powers multiplied canonically. -/
def tensorMap {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]
    (hL : Module.finrank F L = 1) {M N P : Type*}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] (f : M ⊗[F] N →ₗ[F] P) (r s : ℤ) :
    Twist F L M r ⊗[F] Twist F L N s →ₗ[F] Twist F L P (r + s) :=
  (TensorProduct.map f (mul hL r s).toLinearMap).comp
    (TensorProduct.tensorTensorTensorComm F M (Power F L r) N
      (Power F L s)).toLinearMap

@[simp] theorem tensorMap_tmul {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] (f : M ⊗[F] N →ₗ[F] P) (r s : ℤ)
    (a : M) (b : N) (x : Power F L r) (y : Power F L s) :
    tensorMap hL f r s ((a ⊗ₜ[F] x) ⊗ₜ[F] (b ⊗ₜ[F] y)) =
      f (a ⊗ₜ[F] b) ⊗ₜ[F] mul hL r s (x ⊗ₜ[F] y) := rfl

/-- A line isomorphism acts by tensor powers and inverse dual tensor powers. -/
def powerEquiv {F : Type u} [Field F] {L : Type v} {L' : Type w}
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F L']
    (e : L ≃ₗ[F] L') : (n : ℤ) → Power F L n ≃ₗ[F] Power F L' n
  | .ofNat _ => PiTensorProduct.congr (fun _ => e)
  | .negSucc _ => PiTensorProduct.congr (fun _ => e.dualMap.symm)

@[simp] theorem powerEquiv_one_symm {F : Type u} [Field F] {L : Type v} {L' : Type w}
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F L']
    (e : L ≃ₗ[F] L') (x : L) :
    powerEquiv e 1 (oneEquiv.symm x) = oneEquiv.symm (e x) := by
  simp [powerEquiv, oneEquiv, PiTensorProduct.subsingletonEquiv_symm_apply']

/-- Nonnegative powers multiply by ordinary tensor concatenation. -/
theorem mul_ofNat {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1) (n m : ℕ) :
    mul hL (n : ℤ) (m : ℤ) = TensorPower.mulEquiv (n := n) (m := m) ≪≫ₗ
      powerCongr (F := F) (L := L) (r := Int.ofNat (n + m))
        (by simp only [Int.ofNat_eq_natCast]; omega) := rfl

/-- The mixed-sign computation rule: cancel one actual line/dual pair. -/
theorem cancel_succ_tmul {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (n m : ℕ) (a : TensorPower F n L) (b : TensorPower F m (Module.Dual F L))
    (x : L) (ell : Module.Dual F L) :
    cancel hL (n + 1) (m + 1)
        ((tensorSnoc L n).symm (a ⊗ₜ[F] x) ⊗ₜ[F]
          (tensorSnoc (Module.Dual F L) m).symm (b ⊗ₜ[F] ell)) =
      powerCongr (by omega : (n : ℤ) - m = (↑(n + 1) : ℤ) - ↑(m + 1))
        (ell x • cancel hL n m (a ⊗ₜ[F] b)) := by
  rw [cancel]
  dsimp only [LinearEquiv.trans_apply]
  simp [evaluationEquiv, evaluation]

/-- Left unit law, with the necessary reindexing made explicit. -/
theorem mul_unit_left {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (n : ℤ) (x : Power F L n) :
    powerCongr (zero_add n) (mul hL 0 n (unit 1 ⊗ₜ[F] x)) = x := by
  cases n with
  | ofNat k =>
    rw [mul.eq_def]
    dsimp only [LinearEquiv.trans_apply]
    rw [powerCongr_trans_apply, powerCongr_ofNat]
    simpa only [unit, TensorPower.gMul_def, ← TensorPower.algebraMap₀_one,
      TensorPower.algebraMap₀] using (TensorPower.one_mul (R := F) (M := L) x)
  | negSucc k =>
    simp [mul, cancel, unit, powerCongr]
    rfl

/- The following coordinate adapters are used only to verify the canonical
operations above. In particular, none of the operations is defined using them.
Allowing an arbitrary specified coordinate makes the naturality proof independent
of the auxiliary basis used by `lineCoordinate`. -/
section CoherenceCoordinates

variable {F : Type u} [Field F] {L : Type v} [AddCommGroup L] [Module F L]

private theorem tensorCoordinate_tprod (e : L ≃ₗ[F] F) (n : ℕ) (a : Fin n → L) :
    tensorCoordinate e n (PiTensorProduct.tprod F a) = ∏ i, e (a i) := by
  induction n with
  | zero => simp [tensorCoordinate]
  | succ n ih =>
    have ha : Fin.append (fun i : Fin n => a i.castSucc)
        (fun _ : Fin 1 => a (Fin.last n)) = a := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        congr 1
      · fin_cases i
        simp
        rfl
    have ht := TensorPower.tprod_mul_tprod F (fun i : Fin n => a i.castSucc)
      (fun _ : Fin 1 => a (Fin.last n))
    rw [ha, TensorPower.gMul_def] at ht
    rw [← ht]
    simp [tensorCoordinate, ih, Fin.prod_univ_castSucc]

private theorem tensorCoordinate_mul (e : L ≃ₗ[F] F) (n m : ℕ)
    (a : TensorPower F n L) (b : TensorPower F m L) :
    tensorCoordinate e (n + m) (TensorPower.mulEquiv (a ⊗ₜ[F] b)) =
      tensorCoordinate e n a * tensorCoordinate e m b := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod c a =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod d b =>
      simp only [TensorProduct.smul_tmul_smul, map_smul]
      rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
      simp [tensorCoordinate_tprod,
        Fin.prod_univ_add,
        _root_.mul_assoc, _root_.mul_left_comm]
    | add b b' hb hb' => simp_all [TensorProduct.tmul_add, map_add, mul_add]
  | add a a' ha ha' => simp_all [TensorProduct.add_tmul, map_add, add_mul]

private theorem tensorCoordinate_cast (e : L ≃ₗ[F] F) {n m : ℕ} (h : n = m)
    (a : TensorPower F n L) :
    tensorCoordinate e m (TensorPower.cast F L h a) = tensorCoordinate e n a := by
  subst m
  simp

/-- Explicit coordinate adapter for integer powers, with a specified line coordinate. -/
private def powerCoordinate (e : L ≃ₗ[F] F) :
    (n : ℤ) → Power F L n ≃ₗ[F] F
  | .ofNat n => tensorCoordinate e n
  | .negSucc n => tensorCoordinate
      (e.dualMap.symm ≪≫ₗ LinearMap.ringLmapEquivSelf F F F) (n + 1)

@[simp] private theorem powerCoordinate_congr (e : L ≃ₗ[F] F) {r s : ℤ} (h : r = s)
    (a : Power F L r) :
    powerCoordinate e s (powerCongr h a) = powerCoordinate e r a := by
  subst s
  rfl

private theorem tensorCoordinate_snoc (e : L ≃ₗ[F] F) (n : ℕ)
    (a : TensorPower F n L) (x : L) :
    tensorCoordinate e (n + 1) ((tensorSnoc L n).symm (a ⊗ₜ[F] x)) =
      tensorCoordinate e n a * e x := by
  simp [tensorSnoc, tensorCoordinate_mul, oneEquiv, tensorCoordinate_tprod]

private theorem dual_coordinate_eval (e : L ≃ₗ[F] F) (x : L) (ell : Module.Dual F L) :
    ell x = e x * (e.dualMap.symm ≪≫ₗ LinearMap.ringLmapEquivSelf F F F) ell := by
  change ell x = e x * ell (e.symm 1)
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  apply e.injective
  simp

private theorem powerCoordinate_cancel (hL : Module.finrank F L = 1) (e : L ≃ₗ[F] F)
    (n m : ℕ) (a : TensorPower F n L) (b : TensorPower F m (Module.Dual F L)) :
    powerCoordinate e ((n : ℤ) - m) (cancel hL n m (a ⊗ₜ[F] b)) =
      tensorCoordinate e n a *
        tensorCoordinate (e.dualMap.symm ≪≫ₗ LinearMap.ringLmapEquivSelf F F F) m b := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp only [cancel, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        TensorProduct.lid_tmul]
      exact (unit (F := F) (L := L)).symm_apply_apply _
    | succ m =>
      simp only [cancel, LinearEquiv.trans_apply]
      simp only [TensorProduct.congr_tmul, TensorProduct.lid_tmul, LinearEquiv.refl_apply]
      rw [powerCoordinate_congr]
      simp only [powerCoordinate, tensorCoordinate, unit, LinearEquiv.symm_symm,
        map_smul, smul_eq_mul]
  | succ n ih =>
    cases m with
    | zero =>
      simp only [cancel, LinearEquiv.trans_apply]
      simp only [TensorProduct.congr_tmul, TensorProduct.rid_tmul, LinearEquiv.refl_apply]
      rw [powerCoordinate_congr]
      simp only [powerCoordinate, tensorCoordinate, unit, LinearEquiv.symm_symm,
        map_smul, smul_eq_mul]
      all_goals first | rfl | exact _root_.mul_comm _ _
    | succ m =>
      obtain ⟨a, rfl⟩ := (tensorSnoc (F := F) L n).symm.surjective a
      obtain ⟨b, rfl⟩ := (tensorSnoc (F := F) (Module.Dual F L) m).symm.surjective b
      induction a using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero, TensorProduct.zero_tmul, zero_mul]
      | tmul a x =>
        induction b using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero, TensorProduct.tmul_zero, mul_zero]
        | tmul b ell =>
          rw [cancel_succ_tmul, powerCoordinate_congr, map_smul, ih,
            tensorCoordinate_snoc, tensorCoordinate_snoc, dual_coordinate_eval e x ell]
          simp [_root_.mul_assoc, _root_.mul_left_comm, _root_.mul_comm]
        | add b b' hb hb' =>
          simp only [map_add, TensorProduct.tmul_add, mul_add]
          rw [hb, hb']
      | add a a' ha ha' =>
        simp only [map_add, TensorProduct.add_tmul, add_mul]
        rw [ha, ha']

private theorem powerCoordinate_mul (hL : Module.finrank F L = 1) (e : L ≃ₗ[F] F)
    (r s : ℤ) (x : Power F L r) (y : Power F L s) :
    powerCoordinate e (r + s) (mul hL r s (x ⊗ₜ[F] y)) =
      powerCoordinate e r x * powerCoordinate e s y := by
  cases r <;> cases s <;>
    simp only [mul, LinearEquiv.trans_apply, TensorProduct.comm_tmul]
  all_goals rw [powerCoordinate_congr]
  all_goals first
    | exact powerCoordinate_cancel hL e _ _ _ _
    | simpa only [powerCoordinate] using (powerCoordinate_cancel hL e _ _ y x).trans
        (_root_.mul_comm _ _)
    | simp only [powerCoordinate, tensorCoordinate_cast, tensorCoordinate_mul]

private theorem tensorCoordinate_congr {L' : Type w} [AddCommGroup L'] [Module F L']
    (e : L ≃ₗ[F] L') (c : L' ≃ₗ[F] F) (n : ℕ) (x : TensorPower F n L) :
    tensorCoordinate c n (PiTensorProduct.congr (fun _ => e) x) =
      tensorCoordinate (e ≪≫ₗ c) n x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod a x => simp [tensorCoordinate_tprod]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem powerCoordinate_powerEquiv {L' : Type w} [AddCommGroup L'] [Module F L']
    (e : L ≃ₗ[F] L') (c : L' ≃ₗ[F] F) (n : ℤ) (x : Power F L n) :
    powerCoordinate c n (powerEquiv e n x) = powerCoordinate (e ≪≫ₗ c) n x := by
  cases n with
  | ofNat n => exact tensorCoordinate_congr e c n x
  | negSucc n =>
    simp only [powerEquiv, powerCoordinate, tensorCoordinate_congr]
    rfl

end CoherenceCoordinates

set_option maxHeartbeats 4000000 in
/-- The canonical exterior product agrees with its coordinate adapter. -/
theorem tensorMap_eq_trivialization {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] (f : M ⊗[F] N →ₗ[F] P) (r s : ℤ) :
    tensorMap hL f r s =
      (trivialization hL P (r + s)).symm.toLinearMap.comp
        (f.comp (TensorProduct.congr (trivialization hL M r)
          (trivialization hL N s)).toLinearMap) := by
  apply TensorProduct.ext
  apply TensorProduct.ext'
  intro a x
  apply TensorProduct.ext'
  intro b y
  change tensorMap hL f r s ((a ⊗ₜ[F] x) ⊗ₜ[F] (b ⊗ₜ[F] y)) =
    (trivialization hL P (r + s)).symm
      (f (trivialization hL M r (a ⊗ₜ[F] x) ⊗ₜ[F]
        trivialization hL N s (b ⊗ₜ[F] y)))
  apply (trivialization hL P (r + s)).injective
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, tensorMap_tmul, trivialization_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul]
  change powerCoordinate (lineCoordinate hL) (r + s) (mul hL r s (x ⊗ₜ[F] y)) •
      f (a ⊗ₜ[F] b) = f ((coordinate hL r x • a) ⊗ₜ[F] (coordinate hL s y • b))
  rw [powerCoordinate_mul]
  simp [coordinate, powerCoordinate, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    smul_smul, _root_.mul_comm]

/-- Associativity of canonical multiplication in all integer degrees. -/
theorem mul_assoc {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (r s t : ℤ) (x : Power F L r) (y : Power F L s) (z : Power F L t) :
    powerCongr (add_assoc r s t)
        (mul hL (r + s) t (mul hL r s (x ⊗ₜ[F] y) ⊗ₜ[F] z)) =
      mul hL r (s + t) (x ⊗ₜ[F] mul hL s t (y ⊗ₜ[F] z)) := by
  apply (powerCoordinate (lineCoordinate hL) (r + (s + t))).injective
  simp only [powerCoordinate_congr, powerCoordinate_mul]
  exact _root_.mul_assoc _ _ _

/-- The Tate line has even cohomological degree, so its symmetry has no sign. -/
theorem mul_comm {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (r s : ℤ) (x : Power F L r) (y : Power F L s) :
    powerCongr (add_comm r s) (mul hL r s (x ⊗ₜ[F] y)) =
      mul hL s r (y ⊗ₜ[F] x) := by
  apply (powerCoordinate (lineCoordinate hL) (s + r)).injective
  simp only [powerCoordinate_congr, powerCoordinate_mul]
  exact _root_.mul_comm _ _

/-- Right unit law. -/
theorem mul_unit_right {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (n : ℤ) (x : Power F L n) :
    powerCongr (add_zero n) (mul hL n 0 (x ⊗ₜ[F] unit 1)) = x := by
  cases n with
  | ofNat k =>
    rw [mul.eq_def]
    dsimp only [LinearEquiv.trans_apply]
    rw [powerCongr_trans_apply, powerCongr_ofNat]
    simpa only [unit, TensorPower.gMul_def, ← TensorPower.algebraMap₀_one,
      TensorPower.algebraMap₀] using (TensorPower.mul_one (R := F) (M := L) x)
  | negSucc k =>
    simp [mul, cancel, unit, powerCongr]
    rfl

/-- Canonical multiplication is natural under a specified line isomorphism. -/
theorem mul_natural {F : Type u} [Field F] {L : Type v} {L' : Type w}
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F L']
    (hL : Module.finrank F L = 1) (e : L ≃ₗ[F] L')
    (r s : ℤ) (x : Power F L r) (y : Power F L s) :
    powerEquiv e (r + s) (mul hL r s (x ⊗ₜ[F] y)) =
      mul (e.finrank_eq ▸ hL) r s
        (powerEquiv e r x ⊗ₜ[F] powerEquiv e s y) := by
  apply (powerCoordinate (lineCoordinate (e.finrank_eq ▸ hL)) (r + s)).injective
  simp only [powerCoordinate_powerEquiv, powerCoordinate_mul]

/-- Naturality of the exterior product under a specified line isomorphism. -/
theorem tensorMap_natural {F : Type u} [Field F] {L : Type v} {L' : Type w}
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F L']
    (hL : Module.finrank F L = 1) (e : L ≃ₗ[F] L')
    {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P] (f : M ⊗[F] N →ₗ[F] P) (r s : ℤ) :
    (TensorProduct.map LinearMap.id (powerEquiv e (r + s)).toLinearMap).comp
        (tensorMap hL f r s) =
      (tensorMap (e.finrank_eq ▸ hL) f r s).comp
        (TensorProduct.map
          (TensorProduct.map LinearMap.id (powerEquiv e r).toLinearMap)
          (TensorProduct.map LinearMap.id (powerEquiv e s).toLinearMap)) := by
  ext a x b y
  simp [mul_natural]

@[simp] theorem shift_tmul {F : Type u} [Field F] {L : Type v}
    [AddCommGroup L] [Module F L] (hL : Module.finrank F L = 1)
    (M : Type w) [AddCommGroup M] [Module F M] (n : ℤ)
    (a : M) (t : Power F L n) (x : L) :
    shift hL M n ((a ⊗ₜ[F] t) ⊗ₜ[F] x) =
      a ⊗ₜ[F] mul hL n 1 (t ⊗ₜ[F] oneEquiv.symm x) := rfl

/-- The index-raising isomorphism is natural under a line isomorphism. -/
theorem shift_natural {F : Type u} [Field F] {L : Type v} {L' : Type w}
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F L']
    (hL : Module.finrank F L = 1) (e : L ≃ₗ[F] L')
    (M : Type*) [AddCommGroup M] [Module F M] (n : ℤ) :
    (TensorProduct.map LinearMap.id (powerEquiv e (n + 1)).toLinearMap).comp
        (shift hL M n).toLinearMap =
      (shift (e.finrank_eq ▸ hL) M n).toLinearMap.comp
        (TensorProduct.map (TensorProduct.map LinearMap.id (powerEquiv e n).toLinearMap)
          e.toLinearMap) := by
  ext a t x
  simp
  rw [mul_natural, powerEquiv_one_symm]

/-- Tensor powers of a specified scalar-extension equivalence.  The recursion
uses the canonical tensor-product base-change map and the actual given line
map, rather than identifying independently chosen line coordinates. -/
def tensorPowerBaseChangeEquiv
    {F F' L L' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    (e : F' ⊗[F] L ≃ₗ[F'] L') :
    (n : ℕ) → F' ⊗[F] TensorPower F n L ≃ₗ[F'] TensorPower F' n L'
  | 0 => (PiTensorProduct.isEmptyEquiv (R := F) (s := fun _ : Fin 0 ↦ L)
        (Fin 0)).baseChange F F' _ _ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid F F' F' ≪≫ₗ
      (PiTensorProduct.isEmptyEquiv (R := F') (s := fun _ : Fin 0 ↦ L') (Fin 0)).symm
  | 1 => (PiTensorProduct.subsingletonEquiv (R := F) (s := fun _ : Fin 1 ↦ L)
        (0 : Fin 1)).baseChange F F' _ _ ≪≫ₗ e ≪≫ₗ
      (PiTensorProduct.subsingletonEquiv (R := F')
        (s := fun _ : Fin 1 ↦ L') (0 : Fin 1)).symm
  | n + 2 =>
      ((TensorPower.mulEquiv (R := F) (M := L) (n := n + 1) (m := 1)).symm).baseChange
          F F' _ _ ≪≫ₗ
        TensorProduct.AlgebraTensorModule.distribBaseChange F F'
          (TensorPower F (n + 1) L) (TensorPower F 1 L) ≪≫ₗ
        TensorProduct.congr (tensorPowerBaseChangeEquiv e (n + 1))
          ((PiTensorProduct.subsingletonEquiv (R := F) (s := fun _ : Fin 1 ↦ L)
              (0 : Fin 1)).baseChange F F' _ _ ≪≫ₗ e ≪≫ₗ
            (PiTensorProduct.subsingletonEquiv (R := F')
              (s := fun _ : Fin 1 ↦ L') (0 : Fin 1)).symm) ≪≫ₗ
        TensorPower.mulEquiv

/-- The recursively constructed comparison commutes with concatenating one
more tensor factor.  Both sides are genuine quotient tensor maps, so the
identity is independent of a presentation as a sum of pure tensors. -/
theorem tensorPowerBaseChangeEquiv_succ_tmul
    {F F' L L' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    (e : F' ⊗[F] L ≃ₗ[F'] L') (n : ℕ) (s : F')
    (a : TensorPower F (n + 1) L) (b : TensorPower F 1 L) :
    tensorPowerBaseChangeEquiv e (n + 2)
        (s ⊗ₜ[F] TensorPower.mulEquiv (n := n + 1) (m := 1) (a ⊗ₜ[F] b)) =
      TensorPower.mulEquiv (n := n + 1) (m := 1)
        (tensorPowerBaseChangeEquiv e (n + 1) (s ⊗ₜ[F] a) ⊗ₜ[F']
          tensorPowerBaseChangeEquiv e 1 (1 ⊗ₜ[F] b)) := by
  simp [tensorPowerBaseChangeEquiv]

/-- The scalar-extension equivalence on the dual Tate line.  Its evaluation
is the scalar extension of evaluation followed by precomposition with `e⁻¹`.
The only finiteness input is the proved rank-one hypothesis. -/
def dualBaseChangeEquiv
    {F F' L L' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    (hL : Module.finrank F L = 1) (e : F' ⊗[F] L ≃ₗ[F'] L') :
    F' ⊗[F] Module.Dual F L ≃ₗ[F'] Module.Dual F' L' := by
  letI : Module.Finite F L := Module.finite_of_finrank_eq_succ hL
  exact (TensorProduct.isBaseChange F L F').toDualBaseChange ≪≫ₗ e.dualMap.symm

/-- The comparison of every external Tate power induced by the given Tate-line
equivalence: tensor powers for nonnegative indices, dual tensor powers for
negative indices.  No auxiliary line coordinate enters this construction. -/
def powerBaseChangeEquiv
    {F F' L L' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    (hL : Module.finrank F L = 1) (e : F' ⊗[F] L ≃ₗ[F'] L') :
    (n : ℤ) → F' ⊗[F] Power F L n ≃ₗ[F'] Power F' L' n
  | .ofNat n => tensorPowerBaseChangeEquiv e n
  | .negSucc n => tensorPowerBaseChangeEquiv (dualBaseChangeEquiv hL e) (n + 1)

/-- External cohomology comparison, induced by the supplied cohomology and
Tate-line comparisons and canonical distribution of scalar extension over a
tensor product. -/
def twistBaseChangeEquiv
    {F F' L L' M M' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F' M']
    (hL : Module.finrank F L = 1) (e : F' ⊗[F] L ≃ₗ[F'] L')
    (f : F' ⊗[F] M ≃ₗ[F'] M') (n : ℤ) :
    F' ⊗[F] Twist F L M n ≃ₗ[F'] Twist F' L' M' n :=
  TensorProduct.AlgebraTensorModule.distribBaseChange F F' M (Power F L n) ≪≫ₗ
    TensorProduct.congr f (powerBaseChangeEquiv hL e n)

/-- In twist one the induced comparison is exactly the given Tate-line map,
under the canonical identification of a one-fold tensor power with the line. -/
theorem powerBaseChangeEquiv_one_tmul
    {F F' L L' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    (hL : Module.finrank F L = 1) (e : F' ⊗[F] L ≃ₗ[F'] L') (s : F') (t : L) :
    powerBaseChangeEquiv hL e 1
        (s ⊗ₜ[F] (PiTensorProduct.subsingletonEquiv (R := F)
          (s := fun _ : Fin 1 ↦ L) (0 : Fin 1)).symm t) =
      (PiTensorProduct.subsingletonEquiv (R := F')
        (s := fun _ : Fin 1 ↦ L') (0 : Fin 1)).symm (e (s ⊗ₜ[F] t)) := by
  simp [powerBaseChangeEquiv, tensorPowerBaseChangeEquiv]

/-- The external first-twist comparison is the tensor product of the given
cohomology comparison with the given Tate-line comparison. -/
theorem twistBaseChangeEquiv_one_tmul
    {F F' L L' M M' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F' M']
    (hL : Module.finrank F L = 1) (e : F' ⊗[F] L ≃ₗ[F'] L')
    (f : F' ⊗[F] M ≃ₗ[F'] M') (s : F') (a : M) (t : L) :
    twistBaseChangeEquiv hL e f 1
        (s ⊗ₜ[F] (a ⊗ₜ[F] (PiTensorProduct.subsingletonEquiv (R := F)
          (s := fun _ : Fin 1 ↦ L) (0 : Fin 1)).symm t)) =
      f (s ⊗ₜ[F] a) ⊗ₜ[F']
        (PiTensorProduct.subsingletonEquiv (R := F')
          (s := fun _ : Fin 1 ↦ L') (0 : Fin 1)).symm (e (1 ⊗ₜ[F] t)) := by
  simp only [twistBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul]
  rw [powerBaseChangeEquiv_one_tmul]

/-- The dual comparison is anchored to the scalar extension of evaluation.
This determines its action independently of a basis or representative. -/
theorem dualBaseChangeEquiv_eval
    {F F' L L' : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup L] [Module F L] [AddCommGroup L'] [Module F' L']
    (hL : Module.finrank F L = 1) (e : F' ⊗[F] L ≃ₗ[F'] L')
    (s : F') (ell : Module.Dual F L) (t : L) :
    dualBaseChangeEquiv hL e (s ⊗ₜ[F] ell) (e (1 ⊗ₜ[F] t)) =
      s * algebraMap F F' (ell t) := by
  letI : Module.Finite F L := Module.finite_of_finrank_eq_succ hL
  simp only [dualBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  exact IsBaseChange.toDualBaseChange_tmul (TensorProduct.isBaseChange F L F') s ell t

end Tate

/-- Canonical projection to one cohomological degree of a single graded total space. -/
def gradeProjection {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (G : ℤ → Submodule F M) (hG : DirectSum.IsInternal G) (i : ℤ) : M →ₗ[F] G i :=
  (DirectSum.component F ℤ (fun i ↦ G i) i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG).symm.toLinearMap

/-- The inclusion of a twisted homogeneous piece into externally twisted total cohomology. -/
def twistedInclusion {F L M : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup M] [Module F M] (G : ℤ → Submodule F M) (i n : ℤ) :
    Tate.Twist F L (G i) n →ₗ[F] Tate.Twist F L M n :=
  TensorProduct.map (G i).subtype LinearMap.id

/-- Extend a trace from the twisted top cohomological degree by zero in all other degrees. -/
def extendTopTrace {F L M : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup M] [Module F M] (G : ℤ → Submodule F M)
    (hG : DirectSum.IsInternal G) (d : ℕ)
    (ell : Tate.Twist F L (G (2 * (d : ℤ))) d →ₗ[F] F) :
    Tate.Twist F L M d →ₗ[F] F :=
  ell.comp (TensorProduct.map (gradeProjection G hG (2 * (d : ℤ))) LinearMap.id)

/-- Contraction permits different modules in its left and right factors. -/
def contractTwistedRight {F M N : Type*} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (ell : N →ₗ[F] F) : M ⊗[F] N →ₗ[F] M :=
  (TensorProduct.rid F M).toLinearMap.comp (TensorProduct.map LinearMap.id ell)

/-- The functional on a Künneth product obtained by transporting the tensor product of
two trace functionals across a bijective Künneth map. -/
noncomputable def tensorProductTrace
    {F : Type u} [Field F] {M : Type v} {N : Type w} {P : Type max v w}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P]
    (kunnethMap : M ⊗[F] N →ₗ[F] P) (h_kunneth : Function.Bijective kunnethMap)
    (traceM : M →ₗ[F] F) (traceN : N →ₗ[F] F) : P →ₗ[F] F :=
  (TensorProduct.lift ((LinearMap.mul F F).compl₁₂ traceM traceN)).comp
    (LinearEquiv.ofBijective kunnethMap h_kunneth).symm.toLinearMap

/-- The tensor-product trace evaluates on an exterior product as the product of traces. -/
theorem tensorProductTrace_kunnethMap_tmul
    {F : Type u} [Field F] {M : Type v} {N : Type w} {P : Type max v w}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup P] [Module F P]
    (kunnethMap : M ⊗[F] N →ₗ[F] P) (h_kunneth : Function.Bijective kunnethMap)
    (traceM : M →ₗ[F] F) (traceN : N →ₗ[F] F) (x : M) (y : N) :
    tensorProductTrace kunnethMap h_kunneth traceM traceN (kunnethMap (x ⊗ₜ[F] y)) =
      traceM x * traceN y := sorry

/-- Contract the right tensor factor against a linear functional. -/
noncomputable def contractRight
    {F : Type u} [Field F] {M : Type v} [AddCommGroup M] [Module F M]
    (trace : M →ₗ[F] F) : M ⊗[F] M →ₗ[F] M :=
  (TensorProduct.rid F M).toLinearMap.comp (TensorProduct.map LinearMap.id trace)

/-- The canonical interchange of the middle two factors in a fourfold tensor product
for internally graded modules.  The middle swap is the graded Koszul braiding, so
homogeneous tensors acquire `(-1)^(deg right · deg left)` as required by the
graded-commutative cup product. -/
noncomputable def tensorInterchange
    (F : Type u) [Field F] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (GM : ℤ → Submodule F M) (GN : ℤ → Submodule F N)
    (hM : DirectSum.IsInternal GM) (hN : DirectSum.IsInternal GN) :
    (M ⊗[F] N) ⊗[F] (M ⊗[F] N) ≃ₗ[F] (M ⊗[F] M) ⊗[F] (N ⊗[F] N) := by
  let dM : M ≃ₗ[F] (⨁ i, GM i) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap GM) hM).symm
  let dN : N ≃ₗ[F] (⨁ i, GN i) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap GN) hN).symm
  let gradedRightComm :
      (((⨁ i, GM i) ⊗[F] (⨁ i, GN i)) ⊗[F] (⨁ i, GM i)) ≃ₗ[F]
        (((⨁ i, GM i) ⊗[F] (⨁ i, GM i)) ⊗[F] (⨁ i, GN i)) :=
    TensorProduct.assoc F (⨁ i, GM i) (⨁ i, GN i) (⨁ i, GM i) ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl F (⨁ i, GM i))
        ((@TensorProduct.gradedComm F ℤ _ _ _ (fun i => GN i) (fun i => GM i) _ _ _ _ _) :
          ((⨁ i, GN i) ⊗[F] (⨁ i, GM i)) ≃ₗ[F]
            ((⨁ i, GM i) ⊗[F] (⨁ i, GN i))) ≪≫ₗ
      (TensorProduct.assoc F (⨁ i, GM i) (⨁ i, GM i) (⨁ i, GN i)).symm
  exact
    TensorProduct.congr
        (TensorProduct.congr dM dN) (TensorProduct.congr dM dN) ≪≫ₗ
      (TensorProduct.assoc F ((⨁ i, GM i) ⊗[F] (⨁ i, GN i))
          (⨁ i, GM i) (⨁ i, GN i)).symm ≪≫ₗ
      TensorProduct.congr gradedRightComm (LinearEquiv.refl F (⨁ i, GN i)) ≪≫ₗ
      TensorProduct.assoc F ((⨁ i, GM i) ⊗[F] (⨁ i, GM i))
        (⨁ i, GN i) (⨁ i, GN i) ≪≫ₗ
      TensorProduct.congr
        (TensorProduct.congr dM.symm dM.symm)
        (TensorProduct.congr dN.symm dN.symm)

/-- The graded interchange on homogeneous tensors has precisely the sign from
moving the second factor past the third. -/
theorem tensorInterchange_tmul
    (F : Type u) [Field F] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (GM : ℤ → Submodule F M) (GN : ℤ → Submodule F N)
    (hM : DirectSum.IsInternal GM) (hN : DirectSum.IsInternal GN)
    {i j k l : ℤ} (a : GM i) (b : GN j) (c : GM k) (d : GN l) :
    tensorInterchange F GM GN hM hN
        (((a : M) ⊗ₜ[F] (b : N)) ⊗ₜ[F] ((c : M) ⊗ₜ[F] (d : N))) =
      (-1 : ℤˣ) ^ (k * j) •
        (((a : M) ⊗ₜ[F] (c : M)) ⊗ₜ[F] ((b : N) ⊗ₜ[F] (d : N))) := by
  have hMc (p : ℤ) (x : GM p) :
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap GM) hM).symm (x : M) =
        DirectSum.lof F ℤ (fun p ↦ GM p) p x := by
    apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap GM) hM).symm_apply_eq.mpr
    exact (DirectSum.coeLinearMap_lof GM p x).symm
  have hNc (p : ℤ) (x : GN p) :
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap GN) hN).symm (x : N) =
        DirectSum.lof F ℤ (fun p ↦ GN p) p x := by
    apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap GN) hN).symm_apply_eq.mpr
    exact (DirectSum.coeLinearMap_lof GN p x).symm
  simp [tensorInterchange, hMc, hNc, TensorProduct.gradedComm_of_tmul_of,
    Units.smul_def, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

end WeilCohomology
