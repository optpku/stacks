module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.DividedPowers.DPMorphism

@[expose] public section

universe u v w

namespace DividedPowers

/-- The explicit triple carrier for a bilinear second-order extension. -/
def BilinearExtension (A : Type u) (M : Type v) (N : Type w)
    [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (q : M →ₗ[A] M →ₗ[A] N) := A × M × N

namespace BilinearExtension

variable {A : Type u} {M : Type v} {N : Type w}
variable [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable (q : M →ₗ[A] M →ₗ[A] N)

/-- The canonical element of the extension represented by an explicit triple. -/
def ofTriple (x : A × M × N) : BilinearExtension A M N q := x

/-- The underlying triple of an element of the bilinear extension. -/
def toTriple (a : BilinearExtension A M N q) : A × M × N := a

/-- Converting an explicit triple to the extension and back is the identity. -/
theorem toTriple_ofTriple (x : A × M × N) : toTriple q (ofTriple q x) = x := rfl

/-- Every element of the extension is determined by its underlying triple. -/
theorem ofTriple_toTriple (a : BilinearExtension A M N q) :
    ofTriple q (toTriple q a) = a := rfl

/-- Addition on the explicit triple carrier. -/
instance instAdd : Add (BilinearExtension A M N q) where
  add a b := ofTriple q (toTriple q a + toTriple q b)

/-- Zero on the explicit triple carrier. -/
instance instZero : Zero (BilinearExtension A M N q) where
  zero := ofTriple q 0

/-- Negation on the explicit triple carrier. -/
instance instNeg : Neg (BilinearExtension A M N q) where
  neg a := ofTriple q (-toTriple q a)

/-- Scalar multiplication on the explicit triple carrier. -/
instance instSMul : SMul A (BilinearExtension A M N q) where
  smul a x := ofTriple q (a • toTriple q x)

/-- The displayed symmetrized multiplication on triples. -/
def mul (a b : BilinearExtension A M N q) : BilinearExtension A M N q :=
  ofTriple q (
    (toTriple q a).1 * (toTriple q b).1,
    (toTriple q a).1 • (toTriple q b).2.1 + (toTriple q b).1 • (toTriple q a).2.1,
    (toTriple q a).1 • (toTriple q b).2.2 + (toTriple q b).1 • (toTriple q a).2.2 +
      q (toTriple q a).2.1 (toTriple q b).2.1 + q (toTriple q b).2.1 (toTriple q a).2.1)

/-- The q-dependent multiplication on the extension. -/
instance instMul : Mul (BilinearExtension A M N q) where
  mul := mul q

/-- The unit for the explicit triple multiplication. -/
instance instOne : One (BilinearExtension A M N q) where
  one := ofTriple q (1, 0, 0)

/-- The commutative-ring laws for the displayed triple multiplication. -/
instance instCommRing : CommRing (BilinearExtension A M N q) :=
  CommRing.ofMinimalAxioms
    (by
      intro a b c
      change ofTriple q (toTriple q a + toTriple q b + toTriple q c) =
        ofTriple q (toTriple q a + (toTriple q b + toTriple q c))
      rw [add_assoc])
    (by
      intro a
      change ofTriple q (0 + toTriple q a) = a
      rw [zero_add]
      exact ofTriple_toTriple q a)
    (by
      intro a
      change ofTriple q (-toTriple q a + toTriple q a) = 0
      rw [neg_add_cancel]
      rfl)
    (by
      intro a b c
      change mul q (mul q a b) c = mul q a (mul q b c)
      simp only [mul, toTriple, ofTriple]
      apply Prod.ext
      · simp [mul_assoc]
      · apply Prod.ext
        · simp [smul_add, add_smul, smul_smul, mul_assoc, mul_comm,
            add_assoc, add_comm, add_left_comm]
        · simp only [smul_add, add_smul, smul_smul, map_add, map_smul,
            LinearMap.smul_apply, LinearMap.add_apply,
            mul_comm, mul_left_comm, mul_assoc]
          abel)
    (by
      intro a b
      change mul q a b = mul q b a
      simp [mul, add_comm, add_left_comm, add_assoc, mul_comm])
    (by
      intro a
      change mul q (ofTriple q (1, 0, 0)) a = a
      simp [mul, toTriple, ofTriple])
    (by
      intro a b c
      change mul q a (ofTriple q (toTriple q b + toTriple q c)) =
        ofTriple q (toTriple q (mul q a b) + toTriple q (mul q a c))
      simp [mul, toTriple, ofTriple, mul_add, add_mul, add_assoc, add_comm, add_left_comm,
        smul_add, add_smul])

/-- The A-algebra structure induced by the first-coordinate inclusion. -/
instance instAlgebra : Algebra A (BilinearExtension A M N q) where
  toSMul := instSMul q
  algebraMap := {
    toFun := fun a => ofTriple q (a, 0, 0)
    map_one' := by rfl
    map_mul' := by
      intro a b
      change ofTriple q (a * b, 0, 0) =
        mul q (ofTriple q (a, 0, 0)) (ofTriple q (b, 0, 0))
      simp [mul, toTriple, ofTriple]
    map_zero' := by rfl
    map_add' := by
      intro a b
      change ofTriple q (a + b, 0, 0) =
        ofTriple q (toTriple q (ofTriple q (a, 0, 0)) +
          toTriple q (ofTriple q (b, 0, 0)))
      simp [toTriple, ofTriple]
  }
  commutes' := by
    intro a b
    rcases b with ⟨b, z, w⟩
    simp [mul, toTriple, ofTriple, mul_comm]
  smul_def' := by
    intro a b
    rcases b with ⟨b, z, w⟩
    change (a • b, a • z, a • w) =
      (a * b, a • z + b • (0 : M),
        a • w + b • (0 : N) + q 0 z + q z 0)
    simp [smul_eq_mul]

/-- The A-algebra inclusion as a ring homomorphism. -/
def inclusion : A →+* BilinearExtension A M N q where
  toFun a := ofTriple q (a, 0, 0)
  map_one' := by rfl
  map_mul' := by
    intro a b
    change ofTriple q (a * b, 0, 0) =
      mul q (ofTriple q (a, 0, 0)) (ofTriple q (b, 0, 0))
    simp [mul, toTriple, ofTriple]
  map_zero' := by rfl
  map_add' := by
    intro a b
    change ofTriple q (a + b, 0, 0) =
      ofTriple q (toTriple q (ofTriple q (a, 0, 0)) +
        toTriple q (ofTriple q (b, 0, 0)))
    simp [toTriple, ofTriple]

/-- The coordinate formula for the q-dependent multiplication. -/
theorem mul_apply (a b : BilinearExtension A M N q) :
    mul q a b =
      ofTriple q (
        (toTriple q a).1 * (toTriple q b).1,
          (toTriple q a).1 • (toTriple q b).2.1 + (toTriple q b).1 • (toTriple q a).2.1,
          (toTriple q a).1 • (toTriple q b).2.2 + (toTriple q b).1 • (toTriple q a).2.2 +
            q (toTriple q a).2.1 (toTriple q b).2.1 +
              q (toTriple q b).2.1 (toTriple q a).2.1) := rfl

/-- The first-coordinate formula for the divided-power extension inclusion. -/
theorem inclusion_apply (a : A) : inclusion q a = ofTriple q (a, 0, 0) := rfl

/-- The first-coordinate projection of the explicit triple ring. -/
def projection : BilinearExtension A M N q →+* A where
  toFun a := (toTriple q a).1
  map_one' := by rfl
  map_mul' := by
    intro a b
    rfl
  map_zero' := by rfl
  map_add' := by
    intro a b
    rfl

/-- The projection returns the first coordinate of the underlying triple. -/
theorem projection_apply (a : BilinearExtension A M N q) :
    projection q a = (toTriple q a).1 := rfl

/-- The distinguished ideal obtained by pulling `I` back along the first-coordinate projection. -/
def ideal (I : Ideal A) : Ideal (BilinearExtension A M N q) :=
  I.comap (projection q)

/-- Membership in the distinguished ideal is first-coordinate membership in `I`. -/
theorem ideal_mem_iff (I : Ideal A) (a : BilinearExtension A M N q) :
    a ∈ ideal q I ↔ (toTriple q a).1 ∈ I := Iff.rfl

/-- The predecessor divided power, with the negative index convention interpreted as zero. -/
def dpowPred {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n = 0 then 0 else gamma.dpow (n - 1) x

/-- The predecessor divided power vanishes at index zero. -/
theorem dpowPred_zero {I : Ideal A} (gamma : DividedPowers I) (x : A) :
    dpowPred gamma 0 x = 0 := by simp [dpowPred]

/-- At a successor index, the predecessor divided power is the preceding divided power. -/
theorem dpowPred_succ {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) :
    dpowPred gamma (n + 1) x = gamma.dpow n x := by simp [dpowPred]

/-- The twice-predecessor divided power, with negative indices interpreted as zero. -/
def dpowPredTwo {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n < 2 then 0 else gamma.dpow (n - 2) x

/-- The twice-predecessor divided power vanishes at index zero. -/
theorem dpowPredTwo_zero {I : Ideal A} (gamma : DividedPowers I) (x : A) :
    dpowPredTwo gamma 0 x = 0 := by simp [dpowPredTwo]

/-- The twice-predecessor divided power vanishes at index one. -/
theorem dpowPredTwo_one {I : Ideal A} (gamma : DividedPowers I) (x : A) :
    dpowPredTwo gamma 1 x = 0 := by simp [dpowPredTwo]

/-- Two indices above `n`, the twice-predecessor operation is `gamma.dpow n`. -/
theorem dpowPredTwo_add_two {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) :
    dpowPredTwo gamma (n + 2) x = gamma.dpow n x := by simp [dpowPredTwo]

/-- Taking coordinates commutes with addition. -/
theorem toTriple_add (a b : BilinearExtension A M N q) :
    toTriple q (a + b) = toTriple q a + toTriple q b := rfl

/-- The coordinates of a product use the symmetrized bilinear pairing. -/
theorem toTriple_mul (a b : BilinearExtension A M N q) :
    toTriple q (a * b) =
      ((toTriple q a).1 * (toTriple q b).1,
        (toTriple q a).1 • (toTriple q b).2.1 + (toTriple q b).1 • (toTriple q a).2.1,
        (toTriple q a).1 • (toTriple q b).2.2 + (toTriple q b).1 • (toTriple q a).2.2 +
          q (toTriple q a).2.1 (toTriple q b).2.1 +
          q (toTriple q b).2.1 (toTriple q a).2.1) := rfl

/-- Powers of order at least two in the explicit triple ring. -/
theorem toTriple_pow_add_two (a : BilinearExtension A M N q) (n : ℕ) :
    toTriple q (a ^ (n + 2)) =
      ((toTriple q a).1 ^ (n + 2),
        ((n + 2 : ℕ) : A) • ((toTriple q a).1 ^ (n + 1) • (toTriple q a).2.1),
        ((n + 2 : ℕ) : A) • ((toTriple q a).1 ^ (n + 1) • (toTriple q a).2.2) +
          (((n + 2 : ℕ) : A) * ((n + 1 : ℕ) : A)) •
            ((toTriple q a).1 ^ n • q (toTriple q a).2.1 (toTriple q a).2.1)) := by
  induction n with
  | zero =>
    rw [pow_two, toTriple_mul]
    apply Prod.ext
    · simp [pow_two]
    · apply Prod.ext
      · simp only [pow_one, Nat.cast_ofNat]
        module
      · simp only [pow_one, pow_zero, one_smul, Nat.cast_one, mul_one, Nat.cast_ofNat]
        module
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, toTriple_mul, ih]
    apply Prod.ext
    · simp only [pow_succ]
    · apply Prod.ext
      · simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        module
      · simp only [map_smul, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one, pow_succ]
        module

/-- Taking coordinates commutes with finite sums. -/
theorem toTriple_sum {ι : Type*} (s : Finset ι)
    (f : ι → BilinearExtension A M N q) :
    toTriple q (∑ i ∈ s, f i) = ∑ i ∈ s, toTriple q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change toTriple q (f i) + toTriple q (∑ j ∈ s, f j) = _
    rw [ih]

omit [Module A M] [Module A N] in
/-- Finite sums of triples are computed coordinate by coordinate. -/
theorem sum_triples {ι : Type*} (s : Finset ι) (a : ι → A) (z : ι → M) (w : ι → N) :
    (∑ i ∈ s, (a i, z i, w i)) =
      (∑ i ∈ s, a i, ∑ i ∈ s, z i, ∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, ih]; rfl

/-- Increasing the index once turns the twice-predecessor into the predecessor. -/
theorem dpowPredTwo_succ {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) :
    dpowPredTwo gamma (n + 1) x = dpowPred gamma n x := by
  cases n <;> simp [dpowPredTwo, dpowPred]

/-- The convolution identity with a predecessor in the first factor. -/
theorem sum_dpowPred_mul {I : Ideal A} (gamma : DividedPowers I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) :
    (∑ k ∈ Finset.antidiagonal n, dpowPred gamma k.1 x * gamma.dpow k.2 y) =
      dpowPred gamma n (x + y) := by
  cases n with
  | zero => simp [dpowPred_zero]
  | succ n =>
    simp only [Finset.Nat.sum_antidiagonal_succ, dpowPred_zero, zero_mul, zero_add,
      dpowPred_succ]
    exact (gamma.dpow_add hx hy).symm

/-- The convolution identity with a predecessor in the second factor. -/
theorem sum_mul_dpowPred {I : Ideal A} (gamma : DividedPowers I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) :
    (∑ k ∈ Finset.antidiagonal n, gamma.dpow k.1 x * dpowPred gamma k.2 y) =
      dpowPred gamma n (x + y) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa only [Prod.swap, mul_comm, add_comm] using sum_dpowPred_mul gamma hy hx n

/-- The convolution identity with a twice-predecessor in the first factor. -/
theorem sum_dpowPredTwo_mul {I : Ideal A} (gamma : DividedPowers I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) :
    (∑ k ∈ Finset.antidiagonal n, dpowPredTwo gamma k.1 x * gamma.dpow k.2 y) =
      dpowPredTwo gamma n (x + y) := by
  cases n with
  | zero => simp [dpowPredTwo_zero]
  | succ n =>
    simp only [Finset.Nat.sum_antidiagonal_succ, dpowPredTwo_zero, zero_mul, zero_add,
      dpowPredTwo_succ]
    exact sum_dpowPred_mul gamma hx hy n

/-- The convolution identity with a twice-predecessor in the second factor. -/
theorem sum_mul_dpowPredTwo {I : Ideal A} (gamma : DividedPowers I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) :
    (∑ k ∈ Finset.antidiagonal n, gamma.dpow k.1 x * dpowPredTwo gamma k.2 y) =
      dpowPredTwo gamma n (x + y) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa only [Prod.swap, mul_comm, add_comm] using sum_dpowPredTwo_mul gamma hy hx n

/-- Convolving two predecessors shifts the divided-power sum twice. -/
theorem sum_dpowPred_mul_dpowPred {I : Ideal A} (gamma : DividedPowers I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) :
    (∑ k ∈ Finset.antidiagonal n, dpowPred gamma k.1 x * dpowPred gamma k.2 y) =
      dpowPredTwo gamma n (x + y) := by
  cases n with
  | zero => simp [dpowPred_zero, dpowPredTwo_zero]
  | succ n =>
    simp only [Finset.Nat.sum_antidiagonal_succ, dpowPred_zero, zero_mul, zero_add,
      dpowPred_succ, dpowPredTwo_succ]
    exact sum_mul_dpowPred gamma hx hy n

/-- Pascal's identity gives the coefficient of a module coordinate in a product. -/
theorem mul_dpowPred {I : Ideal A} (gamma : DividedPowers I)
    {x : A} (hx : x ∈ I) (m n : ℕ) :
    gamma.dpow m x * dpowPred gamma n x + dpowPred gamma m x * gamma.dpow n x =
      ((m + n).choose m : A) * dpowPred gamma (m + n) x := by
  cases m with
  | zero => simp [dpowPred_zero, gamma.dpow_zero hx]
  | succ m =>
    cases n with
    | zero => simp [dpowPred_zero, gamma.dpow_zero hx]
    | succ n =>
      simp only [dpowPred_succ]
      rw [gamma.mul_dpow hx, gamma.mul_dpow hx]
      have h₁ : m + 1 + n = (m + n) + 1 := by omega
      have h₂ : m + (n + 1) = (m + n) + 1 := by omega
      have h₃ : m + 1 + (n + 1) = ((m + n) + 1) + 1 := by omega
      rw [h₁, h₂, h₃, dpowPred_succ, Nat.choose_succ_succ' (m + n + 1) m, Nat.cast_add]
      ring

/-- Applying Pascal's identity twice gives the quadratic-coordinate coefficient. -/
theorem mul_dpowPredTwo {I : Ideal A} (gamma : DividedPowers I)
    {x : A} (hx : x ∈ I) (m n : ℕ) :
    gamma.dpow m x * dpowPredTwo gamma n x +
        dpowPredTwo gamma m x * gamma.dpow n x +
        dpowPred gamma m x * dpowPred gamma n x +
        dpowPred gamma m x * dpowPred gamma n x =
      ((m + n).choose m : A) * dpowPredTwo gamma (m + n) x := by
  cases m with
  | zero => simp [dpowPred_zero, dpowPredTwo_zero, gamma.dpow_zero hx]
  | succ m =>
    cases n with
    | zero => simp [dpowPred_zero, dpowPredTwo_zero, gamma.dpow_zero hx]
    | succ n =>
      simp only [dpowPredTwo_succ, dpowPred_succ]
      calc
        _ = (gamma.dpow (m + 1) x * dpowPred gamma n x +
              dpowPred gamma (m + 1) x * gamma.dpow n x) +
            (gamma.dpow m x * dpowPred gamma (n + 1) x +
              dpowPred gamma m x * gamma.dpow (n + 1) x) := by
          rw [dpowPred_succ, dpowPred_succ]
          abel
        _ = _ := by
          rw [mul_dpowPred gamma hx, mul_dpowPred gamma hx]
          have h₁ : m + 1 + n = (m + n) + 1 := by omega
          have h₂ : m + (n + 1) = (m + n) + 1 := by omega
          have h₃ : m + 1 + (n + 1) = (m + n) + 2 := by omega
          rw [h₁, h₂, h₃, dpowPred_succ, dpowPredTwo_add_two,
            Nat.choose_succ_succ' (m + n + 1) m, Nat.cast_add]
          ring

/-- Natural-number scalars have only a first coordinate. -/
theorem natCast_eq (n : ℕ) :
    (n : BilinearExtension A M N q) = ofTriple q (n, 0, 0) :=
  (map_natCast (inclusion q) n).symm

/-- Multiplication by the input raises a divided-power index once. -/
theorem mul_dpow_succ {I : Ideal A} (gamma : DividedPowers I)
    {x : A} (hx : x ∈ I) (n : ℕ) :
    x * gamma.dpow n x = ((n + 1 : ℕ) : A) * gamma.dpow (n + 1) x := by
  simpa only [gamma.dpow_one hx, Nat.choose_one_right, Nat.add_comm] using
    (gamma.mul_dpow (m := 1) (n := n) hx)

/-- The predecessor coefficient in an iterated divided power. -/
theorem comp_dpowPred {I : Ideal A} (gamma : DividedPowers I)
    {x : A} (hx : x ∈ I) (m n : ℕ) (hn : n ≠ 0) :
    dpowPred gamma m (gamma.dpow n x) * dpowPred gamma n x =
      (Nat.uniformBell m n : A) * dpowPred gamma (m * n) x := by
  cases m with
  | zero => simp [dpowPred_zero]
  | succ m =>
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      rw [dpowPred_succ, dpowPred_succ, gamma.dpow_comp (by omega) hx,
        mul_assoc, gamma.mul_dpow hx, Nat.choose_symm_add]
      have h₁ : (m + 1) * (n + 1) = (m * (n + 1) + n) + 1 := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      have h₂ : m * (n + 1) + (n + 1) - 1 = m * (n + 1) + n := by omega
      rw [h₁, dpowPred_succ, Nat.uniformBell_succ_left, h₂]
      simp only [Nat.add_sub_cancel, Nat.cast_mul]
      ring

/-- The binomial identity for the quadratic coefficient in a composite divided power. -/
theorem uniformBell_quadratic (m n : ℕ) :
    Nat.uniformBell (m + 1) (n + 2) * (m * (n + 2) + 2 * (n + 1)).choose n +
      Nat.uniformBell m (n + 2) * (2 * (n + 1)).choose (n + 1) *
        (m * (n + 2) + 2 * (n + 1)).choose (m * (n + 2)) =
      Nat.uniformBell (m + 2) (n + 2) := by
  let d := m * (n + 2)
  let t := d + 2 * (n + 1)
  have hc : t.choose d * (2 * (n + 1)).choose (n + 1) =
      t.choose (n + 1) * (d + (n + 1)).choose (n + 1) := by
    rw [show t.choose d = t.choose (2 * (n + 1)) from Nat.choose_symm_add]
    have h := Nat.choose_mul (n := t) (k := 2 * (n + 1)) (s := n + 1) (by omega)
    simpa only [show t - (n + 1) = d + (n + 1) by dsimp [t]; omega,
      show 2 * (n + 1) - (n + 1) = n + 1 by omega] using h
  have hb₁ : Nat.uniformBell (m + 1) (n + 2) =
      (d + (n + 1)).choose (n + 1) * Nat.uniformBell m (n + 2) := by
    rw [Nat.uniformBell_succ_left]
    congr 2
  have hb₂ : Nat.uniformBell (m + 2) (n + 2) =
      (t + 1).choose (n + 1) * Nat.uniformBell (m + 1) (n + 2) := by
    rw [Nat.uniformBell_succ_left (m + 1)]
    congr 2
    · dsimp [t, d]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
  change Nat.uniformBell (m + 1) (n + 2) * t.choose n +
    Nat.uniformBell m (n + 2) * (2 * (n + 1)).choose (n + 1) * t.choose d = _
  calc
    _ = t.choose n * Nat.uniformBell (m + 1) (n + 2) +
        Nat.uniformBell m (n + 2) * (t.choose d * (2 * (n + 1)).choose (n + 1)) := by ring
    _ = t.choose n * Nat.uniformBell (m + 1) (n + 2) +
        Nat.uniformBell m (n + 2) *
          (t.choose (n + 1) * (d + (n + 1)).choose (n + 1)) := by rw [hc]
    _ = (t.choose n + t.choose (n + 1)) * Nat.uniformBell (m + 1) (n + 2) := by
      rw [hb₁]
      ring
    _ = _ := by rw [hb₂, Nat.choose_succ_succ']

/-- The twice-predecessor coefficient in an iterated divided power. -/
theorem comp_dpowPredTwo {I : Ideal A} (gamma : DividedPowers I)
    {x : A} (hx : x ∈ I) (m n : ℕ) (hn : n ≠ 0) :
    dpowPred gamma m (gamma.dpow n x) * dpowPredTwo gamma n x +
        dpowPredTwo gamma m (gamma.dpow n x) *
          (dpowPred gamma n x * dpowPred gamma n x) =
      (Nat.uniformBell m n : A) * dpowPredTwo gamma (m * n) x := by
  have hmem := gamma.dpow_mem hn hx
  cases m with
  | zero => simp [dpowPred_zero, dpowPredTwo_zero]
  | succ m =>
    cases m with
    | zero =>
      simp [dpowPred_succ, dpowPredTwo_one, gamma.dpow_zero hmem,
        Nat.uniformBell_one_left]
    | succ m =>
      cases n with
      | zero => exact (hn rfl).elim
      | succ n =>
        cases n with
        | zero =>
          simp [gamma.dpow_one hx, dpowPred_succ, dpowPredTwo_one,
            gamma.dpow_zero hx, Nat.uniformBell_one_right]
        | succ n =>
          simp only [dpowPred_succ, dpowPredTwo_add_two, gamma.dpow_comp (by omega) hx]
          let t := m * (n + 2) + 2 * (n + 1)
          have ht : (m + 2) * (n + 2) = t + 2 := by dsimp [t]; ring
          have hfirst : gamma.dpow ((m + 1) * (n + 2)) x * gamma.dpow n x =
              (t.choose n : A) * gamma.dpow t x := by
            rw [gamma.mul_dpow hx, Nat.choose_symm_add]
            congr 2 <;> dsimp [t] <;> ring
          have hsecond : gamma.dpow (m * (n + 2)) x *
              (gamma.dpow (n + 1) x * gamma.dpow (n + 1) x) =
              ((2 * (n + 1)).choose (n + 1) : A) *
                (t.choose (m * (n + 2)) : A) * gamma.dpow t x := by
            rw [gamma.mul_dpow hx, show n + 1 + (n + 1) = 2 * (n + 1) by omega]
            calc
              _ = ((2 * (n + 1)).choose (n + 1) : A) *
                  (gamma.dpow (m * (n + 2)) x * gamma.dpow (2 * (n + 1)) x) := by ring
              _ = _ := by rw [gamma.mul_dpow hx]; ring
          rw [ht, dpowPredTwo_add_two]
          calc
            _ = (Nat.uniformBell (m + 1) (n + 2) : A) *
                  (gamma.dpow ((m + 1) * (n + 2)) x * gamma.dpow n x) +
                (Nat.uniformBell m (n + 2) : A) *
                  (gamma.dpow (m * (n + 2)) x *
                    (gamma.dpow (n + 1) x * gamma.dpow (n + 1) x)) := by ring
            _ = ((Nat.uniformBell (m + 1) (n + 2) : A) * (t.choose n : A) +
                (Nat.uniformBell m (n + 2) : A) * ((2 * (n + 1)).choose (n + 1) : A) *
                  (t.choose (m * (n + 2)) : A)) * gamma.dpow t x := by
              rw [hfirst, hsecond]
              ring
            _ = _ := by
              have h := congrArg (fun c : ℕ => (c : A) * gamma.dpow t x)
                (uniformBell_quadratic m n)
              simpa only [Nat.cast_add, Nat.cast_mul] using h

/-- The explicit divided-power operations on the distinguished ideal. -/
noncomputable def dividedPowers {I : Ideal A} (gamma : DividedPowers I) :
    DividedPowers (ideal q I) := by
  classical
  refine {
    dpow := fun n a =>
      if h : a ∈ ideal q I then
        ofTriple q (
          (gamma.dpow n (toTriple q a).1,
            dpowPred gamma n (toTriple q a).1 • (toTriple q a).2.1,
            dpowPred gamma n (toTriple q a).1 • (toTriple q a).2.2 +
              dpowPredTwo gamma n (toTriple q a).1 •
                q (toTriple q a).2.1 (toTriple q a).2.1))
      else 0
    dpow_null := by
      intro n a ha
      simp [ha]
    dpow_zero := by
      intro a ha
      have ha' : (toTriple q a).1 ∈ I := (ideal_mem_iff q I a).1 ha
      simp [ha, gamma.dpow_zero ha', dpowPred_zero gamma (toTriple q a).1,
        dpowPredTwo_zero gamma (toTriple q a).1, instOne, ofTriple_toTriple]
      change ofTriple q (1, 0, 0) = ofTriple q (1, 0, 0)
      rfl
    dpow_one := by
      intro a ha
      have ha' : (toTriple q a).1 ∈ I := (ideal_mem_iff q I a).1 ha
      simp [ha, gamma.dpow_one ha', dpowPred_succ gamma 0 (toTriple q a).1,
        dpowPredTwo_one gamma (toTriple q a).1, gamma.dpow_zero ha',
        ofTriple_toTriple]
    dpow_mem := by
      intro n a hn ha
      have ha' : (toTriple q a).1 ∈ I := (ideal_mem_iff q I a).1 ha
      rw [ideal_mem_iff q I]
      simpa [ha, toTriple, ofTriple] using gamma.dpow_mem hn ha'
    dpow_add := by
      intro n a b ha hb
      have hx := (ideal_mem_iff q I a).1 ha
      have hy := (ideal_mem_iff q I b).1 hb
      have hab := (ideal q I).add_mem ha hb
      simp only [dif_pos ha, dif_pos hb, dif_pos hab]
      apply (show Function.Injective (toTriple q) from fun _ _ h => h)
      rw [toTriple_sum]
      simp only [toTriple_mul, toTriple_ofTriple, toTriple_add, sum_triples,
        Prod.fst_add, Prod.snd_add]
      apply Prod.ext
      · exact gamma.dpow_add hx hy
      · apply Prod.ext
        · simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
          simp_rw [mul_comm (gamma.dpow _ (toTriple q b).1)]
          rw [sum_dpowPred_mul gamma hx hy, sum_mul_dpowPred gamma hx hy]
          abel
        · simp only [map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, smul_add, smul_smul,
            Finset.sum_add_distrib, ← Finset.sum_smul]
          simp_rw [mul_comm (gamma.dpow _ (toTriple q b).1),
            mul_comm (dpowPred gamma _ (toTriple q b).1)]
          rw [sum_dpowPred_mul gamma hx hy, sum_mul_dpowPred gamma hx hy,
            sum_dpowPredTwo_mul gamma hx hy, sum_mul_dpowPredTwo gamma hx hy,
            sum_dpowPred_mul_dpowPred gamma hx hy]
          abel
    dpow_mul := by
      intro n a x hx
      have hs := (ideal_mem_iff q I x).1 hx
      have hax := (ideal q I).mul_mem_left a hx
      have has := (ideal_mem_iff q I (a * x)).1 hax
      simp only [dif_pos hx, dif_pos hax]
      cases n with
      | zero =>
        simp only [gamma.dpow_zero hs, gamma.dpow_zero has, dpowPred_zero,
          dpowPredTwo_zero, zero_smul, add_zero, pow_zero, one_mul]
      | succ n =>
        cases n with
        | zero =>
          simp only [Nat.zero_add, gamma.dpow_one hs, gamma.dpow_one has, dpowPred_succ,
            gamma.dpow_zero hs, gamma.dpow_zero has, dpowPredTwo_one,
            one_smul, zero_smul, add_zero, pow_one]
          rfl
        | succ n =>
          have h₁ := mul_dpow_succ gamma hs (n + 1)
          have h₂ := mul_dpow_succ gamma hs n
          have h₃ : (toTriple q x).1 * (toTriple q x).1 * gamma.dpow n (toTriple q x).1 =
              ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) *
                gamma.dpow (n + 2) (toTriple q x).1 := by
            calc
              _ = (toTriple q x).1 * ((toTriple q x).1 * gamma.dpow n (toTriple q x).1) :=
                mul_assoc _ _ _
              _ = ((n + 1 : ℕ) : A) *
                  ((toTriple q x).1 * gamma.dpow (n + 1) (toTriple q x).1) := by
                rw [h₂]
                ring
              _ = _ := by rw [h₁]; ring
          simp only [Nat.cast_add, Nat.cast_one] at h₁ h₂ h₃
          apply (show Function.Injective (toTriple q) from fun _ _ h => h)
          conv_rhs => rw [toTriple_mul, toTriple_pow_add_two]
          simp only [toTriple_ofTriple, toTriple_mul,
            dpowPred_succ, dpowPredTwo_add_two,
            gamma.dpow_mul hs, map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, Nat.cast_add, Nat.cast_one, pow_succ]
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · match_scalars
              all_goals solve
                | ring
                | linear_combination (toTriple q a).1 ^ (n + 1) * h₁
            · match_scalars
              all_goals solve
                | ring
                | linear_combination (toTriple q a).1 ^ (n + 1) * h₁
                | linear_combination (toTriple q a).1 ^ (n + 1) * h₂
                | linear_combination (toTriple q a).1 ^ n * h₃
    mul_dpow := by
      intro m n a ha
      have hx := (ideal_mem_iff q I a).1 ha
      simp only [dif_pos ha, natCast_eq q]
      change mul q _ _ = mul q _ _
      simp only [mul, toTriple_ofTriple]
      apply congrArg (ofTriple q)
      apply Prod.ext
      · exact gamma.mul_dpow hx
      · apply Prod.ext
        · simp only [smul_smul, smul_zero, add_zero, ← add_smul]
          rw [mul_comm (gamma.dpow n _), mul_dpowPred gamma hx]
        · simp only [smul_add, smul_smul, map_smul, LinearMap.smul_apply,
            smul_zero, map_zero, LinearMap.zero_apply, add_zero]
          calc
            _ = (gamma.dpow m (toTriple q a).1 * dpowPred gamma n (toTriple q a).1 +
                  dpowPred gamma m (toTriple q a).1 * gamma.dpow n (toTriple q a).1) •
                    (toTriple q a).2.2 +
                (gamma.dpow m (toTriple q a).1 * dpowPredTwo gamma n (toTriple q a).1 +
                  dpowPredTwo gamma m (toTriple q a).1 * gamma.dpow n (toTriple q a).1 +
                  dpowPred gamma m (toTriple q a).1 * dpowPred gamma n (toTriple q a).1 +
                  dpowPred gamma m (toTriple q a).1 * dpowPred gamma n (toTriple q a).1) •
                    q (toTriple q a).2.1 (toTriple q a).2.1 := by
              simp only [add_smul, mul_comm (gamma.dpow n (toTriple q a).1),
                mul_comm (dpowPred gamma n (toTriple q a).1)]
              abel
            _ = _ := by rw [mul_dpowPred gamma hx, mul_dpowPredTwo gamma hx]

    dpow_comp := by
      intro m n a hn ha
      have hx := (ideal_mem_iff q I a).1 ha
      have hmem : ofTriple q
          (gamma.dpow n (toTriple q a).1,
            dpowPred gamma n (toTriple q a).1 • (toTriple q a).2.1,
            dpowPred gamma n (toTriple q a).1 • (toTriple q a).2.2 +
              dpowPredTwo gamma n (toTriple q a).1 •
                q (toTriple q a).2.1 (toTriple q a).2.1) ∈ ideal q I :=
        gamma.dpow_mem hn hx
      simp only [dif_pos ha, dif_pos hmem, natCast_eq q]
      change ofTriple q _ = mul q _ _
      simp only [mul, toTriple_ofTriple]
      apply congrArg (ofTriple q)
      apply Prod.ext
      · exact gamma.dpow_comp hn hx
      · apply Prod.ext
        · simp only [smul_smul, smul_zero, add_zero]
          rw [comp_dpowPred gamma hx m n hn]
        · simp only [smul_add, smul_smul, map_smul, LinearMap.smul_apply,
            smul_zero, map_zero, LinearMap.zero_apply, add_zero]
          calc
            _ = (dpowPred gamma m (gamma.dpow n (toTriple q a).1) *
                  dpowPred gamma n (toTriple q a).1) • (toTriple q a).2.2 +
                (dpowPred gamma m (gamma.dpow n (toTriple q a).1) *
                    dpowPredTwo gamma n (toTriple q a).1 +
                  dpowPredTwo gamma m (gamma.dpow n (toTriple q a).1) *
                    (dpowPred gamma n (toTriple q a).1 * dpowPred gamma n (toTriple q a).1)) •
                  q (toTriple q a).2.1 (toTriple q a).2.1 := by
              simp only [add_smul]
              abel
            _ = _ := by rw [comp_dpowPred gamma hx m n hn, comp_dpowPredTwo gamma hx m n hn]
  }

/-- The coordinate formula for the explicit divided powers on `J`. -/
theorem dividedPowers_apply {I : Ideal A} (gamma : DividedPowers I)
    (n : ℕ) (x : A) (hx : x ∈ I) (z : M) (w : N) :
    dividedPowers q gamma n (ofTriple q (x, z, w)) =
      ofTriple q (gamma.dpow n x,
        dpowPred gamma n x • z,
        dpowPred gamma n x • w + dpowPredTwo gamma n x • q z z) := by
  simp [dividedPowers, ideal_mem_iff, hx, toTriple, ofTriple]

/-- The bundled divided-power morphism carried by the first-coordinate inclusion. -/
def inclusionDPMorphism {I : Ideal A} (gamma : DividedPowers I) :
    DPMorphism gamma (dividedPowers q gamma) where
  toRingHom := inclusion q
  ideal_comp := by
    refine (Ideal.map_le_iff_le_comap (f := inclusion q) (I := I)
      (K := ideal q I)).2 ?_
    intro a ha
    exact (ideal_mem_iff q I (inclusion q a)).2 ha
  dpow_comp := by
    intro n a ha
    rw [inclusion_apply q a, dividedPowers_apply q gamma n a ha 0 0]
    simp [inclusion]

/-- The underlying ring homomorphism of the bundled inclusion morphism. -/
theorem inclusionDPMorphism_toRingHom {I : Ideal A} (gamma : DividedPowers I) :
    (inclusionDPMorphism q gamma).toRingHom = inclusion q := rfl

/-- The first-coordinate inclusion is a divided-power morphism. -/
theorem inclusion_isDPMorphism
    {A : Type u} {M : Type v} {N : Type w} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {I : Ideal A} (gamma : DividedPowers I)
    (q : M →ₗ[A] M →ₗ[A] N) :
    IsDPMorphism gamma (dividedPowers q gamma) (inclusion q) := by
  rw [← inclusionDPMorphism_toRingHom q gamma]
  exact (inclusionDPMorphism q gamma).isDPMorphism

end BilinearExtension
end DividedPowers
