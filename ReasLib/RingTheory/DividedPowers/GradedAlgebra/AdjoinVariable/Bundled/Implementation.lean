module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category

/-!
# Finite-support coefficient evaluation for adjoining a variable

Degree casts, finite sums, coefficient multiplication, and homogeneous evaluation.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

namespace Implementation

theorem cast_zero (A : NonnegGradedAlgebra.{u, v} R) {m n : ℕ} (h : m = n) :
    cast (congrArg A.piece h) (0 : A.piece m) = 0 := by
  cases h
  rfl

theorem cast_add (A : NonnegGradedAlgebra.{u, v} R) {m n : ℕ} (h : m = n)
    (x y : A.piece m) :
    cast (congrArg A.piece h) (x + y) =
      cast (congrArg A.piece h) x + cast (congrArg A.piece h) y := by
  cases h
  rfl

theorem cast_smul (A : NonnegGradedAlgebra.{u, v} R) {m n : ℕ} (h : m = n)
    (r : R) (x : A.piece m) :
    cast (congrArg A.piece h) (r • x) = r • cast (congrArg A.piece h) x := by
  cases h
  rfl

theorem pieceCast_apply (A : NonnegGradedAlgebra.{u, v} R) {m n : ℕ} (h : m = n)
    (x : A.piece m) : A.pieceCast h x = cast (congrArg A.piece h) x := by
  cases h
  rfl

theorem hom_map_cast {A B : NonnegGradedAlgebra.{u, v} R}
    (f : NonnegGradedAlgebra.Hom A B) {m n : ℕ} (h : m = n) (x : A.piece m) :
    f.map n (cast (congrArg A.piece h) x) =
      cast (congrArg B.piece h) (f.map m x) := by
  cases h
  rfl

theorem cast_roundtrip {α β : Type v} (h : α = β) (h' : β = α) (x : α) :
    cast h' (cast h x) = x := by
  cases h
  rfl

theorem cast_comp {α β γ : Type v} (h : α = β) (h' : β = γ) (h'' : α = γ) (x : α) :
    cast h' (cast h x) = cast h'' x := by
  cases h
  rfl

theorem recOn_eq_cast {ι : Type*} {β : ι → Type v} {i j : ι} (h : i = j) (x : β i) :
    Eq.recOn h x = cast (congrArg β h) x := by
  cases h
  rfl

theorem cast_single {ι : Type*} [DecidableEq ι]
    (A : NonnegGradedAlgebra.{u, v} R) (weight : ι → ℕ) {m n : ℕ} (h : m = n)
    (i : {i : ι // weight i ≤ m}) (x : A.piece (m - weight i)) :
    cast (congrArg (ShiftSum A weight) h) (DFinsupp.single i x) =
      DFinsupp.single (β := fun j : {j : ι // weight j ≤ n} ↦ A.piece (n - weight j))
        ⟨i.val, h ▸ i.property⟩
        (cast (congrArg A.piece (congrArg (fun q ↦ q - weight i) h)) x) := by
  cases h
  rfl

/-- Evaluation of a dependent finitely supported sum with its classical decidability arguments
made explicit, so adjoining constructions do not modify the ambient instance environment. -/
def sum {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)]
    {M : Type*} [AddCommMonoid M] (x : Π₀ i, β i) (f : ∀ i, β i → M) : M :=
  @DFinsupp.sum ι M β (Classical.decEq ι) _
    (fun _ xi ↦ Classical.propDecidable (xi ≠ 0)) _ x f

theorem sum_eq {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)]
    [DecidableEq ι] [∀ i (x : β i), Decidable (x ≠ 0)]
    {M : Type*} [AddCommMonoid M] (x : Π₀ i, β i) (f : ∀ i, β i → M) :
    sum x f = DFinsupp.sum x f := by
  exact congrArg₂
    (fun deq dne ↦ @DFinsupp.sum ι M β deq _ dne _ x f)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

@[simp]
theorem sum_zero_index {ι : Type*} {β : ι → Type*} [∀ i, AddCommMonoid (β i)]
    {M : Type*} [AddCommMonoid M] (f : ∀ i, β i → M) :
    sum (0 : Π₀ i, β i) f = 0 := by
  classical
  rw [sum_eq]
  exact DFinsupp.sum_zero_index

@[simp]
theorem sum_zero {ι : Type*} {β : ι → Type*} [∀ i, AddCommMonoid (β i)]
    {M : Type*} [AddCommMonoid M] (x : Π₀ i, β i) :
    sum x (fun _ _ ↦ (0 : M)) = 0 := by
  classical
  rw [sum_eq]
  exact DFinsupp.sum_zero

theorem sum_single_index {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)] [DecidableEq ι]
    {M : Type*} [AddCommMonoid M] (i : ι) (x : β i) (f : ∀ i, β i → M)
    (h : f i 0 = 0) : sum (DFinsupp.single i x) f = f i x := by
  classical
  rw [sum_eq]
  exact DFinsupp.sum_single_index h

theorem sum_add_index {ι : Type*} {β : ι → Type*} [∀ i, AddCommMonoid (β i)]
    {M : Type*} [AddCommMonoid M] (x y : Π₀ i, β i) (f : ∀ i, β i → M)
    (hzero : ∀ i, f i 0 = 0) (hadd : ∀ i a b, f i (a + b) = f i a + f i b) :
    sum (x + y) f = sum x f + sum y f := by
  classical
  simp only [sum_eq]
  exact DFinsupp.sum_add_index hzero hadd

theorem sum_add {ι : Type*} {β : ι → Type*} [∀ i, AddCommMonoid (β i)]
    {M : Type*} [AddCommMonoid M] (x : Π₀ i, β i) (f g : ∀ i, β i → M) :
    sum x (fun i a ↦ f i a + g i a) = sum x f + sum x g := by
  classical
  simp only [sum_eq]
  exact DFinsupp.sum_add

/-- Multiply two base coefficients and reindex the result into the coefficient degree belonging
to the sum of their exponents. -/
def coefficientMul (A : NonnegGradedAlgebra.{u, v} R) (d m n i j : ℕ)
    (hi : i * d ≤ m) (hj : j * d ≤ n)
    (x : A.piece (m - i * d)) (y : A.piece (n - j * d)) :
    A.piece ((m + n) - (i + j) * d) :=
  cast (congrArg A.piece <|
    (tsub_add_eq_add_tsub hi).trans <|
      (congrArg (fun q ↦ q - i * d) (add_tsub_assoc_of_le hj m).symm).trans <|
        (tsub_tsub (m + n) (j * d) (i * d)).trans <|
          congrArg (fun q ↦ (m + n) - q) <|
            (Nat.add_comm (j * d) (i * d)).trans (Nat.add_mul i j d).symm) <|
    (GradedMonoid.GMul.mul x y)

theorem coefficientMulDegree (d m n i j : ℕ) (hi : i * d ≤ m) (hj : j * d ≤ n) :
    (m - i * d) + (n - j * d) = (m + n) - (i + j) * d :=
  (tsub_add_eq_add_tsub hi).trans <|
    (congrArg (fun q ↦ q - i * d) (add_tsub_assoc_of_le hj m).symm).trans <|
      (tsub_tsub (m + n) (j * d) (i * d)).trans <|
        congrArg (fun q ↦ (m + n) - q) <|
          (Nat.add_comm (j * d) (i * d)).trans (Nat.add_mul i j d).symm

theorem coefficientMul_zero_right (A : NonnegGradedAlgebra.{u, v} R) (d m n i j : ℕ)
    (hi : i * d ≤ m) (hj : j * d ≤ n) (x : A.piece (m - i * d)) :
    coefficientMul A d m n i j hi hj x 0 = 0 := by
  unfold coefficientMul
  rw [DirectSum.GNonUnitalNonAssocSemiring.mul_zero]
  exact cast_zero A (coefficientMulDegree d m n i j hi hj)

theorem coefficientMul_zero_left (A : NonnegGradedAlgebra.{u, v} R) (d m n i j : ℕ)
    (hi : i * d ≤ m) (hj : j * d ≤ n) (y : A.piece (n - j * d)) :
    coefficientMul A d m n i j hi hj 0 y = 0 := by
  unfold coefficientMul
  rw [DirectSum.GNonUnitalNonAssocSemiring.zero_mul]
  exact cast_zero A (coefficientMulDegree d m n i j hi hj)

theorem coefficientMul_add_right (A : NonnegGradedAlgebra.{u, v} R) (d m n i j : ℕ)
    (hi : i * d ≤ m) (hj : j * d ≤ n)
    (x : A.piece (m - i * d)) (y z : A.piece (n - j * d)) :
    coefficientMul A d m n i j hi hj x (y + z) =
      coefficientMul A d m n i j hi hj x y + coefficientMul A d m n i j hi hj x z := by
  unfold coefficientMul
  rw [DirectSum.GNonUnitalNonAssocSemiring.mul_add]
  exact cast_add A (coefficientMulDegree d m n i j hi hj) _ _

theorem coefficientMul_add_left (A : NonnegGradedAlgebra.{u, v} R) (d m n i j : ℕ)
    (hi : i * d ≤ m) (hj : j * d ≤ n)
    (x y : A.piece (m - i * d)) (z : A.piece (n - j * d)) :
    coefficientMul A d m n i j hi hj (x + y) z =
      coefficientMul A d m n i j hi hj x z + coefficientMul A d m n i j hi hj y z := by
  unfold coefficientMul
  rw [DirectSum.GNonUnitalNonAssocSemiring.add_mul]
  exact cast_add A (coefficientMulDegree d m n i j hi hj) _ _

/-- Evaluate one coefficient monomial against a degree-preserving base map and a chosen family of
target monomials. -/
def evalMonomial {ι : Type*} (exponent : ι → ℕ)
    (A B : NonnegGradedAlgebra.{u, v} R) (d m : ℕ) (g : NonnegGradedAlgebra.Hom A B)
    (power : ∀ i, B.piece (exponent i * d))
    (i : {i : ι // exponent i * d ≤ m}) (a : A.piece (m - exponent i * d)) : B.piece m :=
  cast (congrArg B.piece (Nat.sub_add_cancel i.property))
    (GradedMonoid.GMul.mul (g.map (m - exponent i * d) a) (power i))

/-- Evaluate a finitely supported homogeneous coefficient family in a target graded algebra. -/
def eval {ι : Type*} (exponent : ι → ℕ)
    (A B : NonnegGradedAlgebra.{u, v} R) (d m : ℕ) (g : NonnegGradedAlgebra.Hom A B)
    (power : ∀ i, B.piece (exponent i * d))
    (z : ShiftSum A (fun i ↦ exponent i * d) m) : B.piece m :=
  sum z fun i a ↦ evalMonomial exponent A B d m g power i a

theorem eval_eq_lsum {ι : Type*} (exponent : ι → ℕ)
    (A B : NonnegGradedAlgebra.{u, v} R) (d m : ℕ) (g : NonnegGradedAlgebra.Hom A B)
    (power : ∀ i, B.piece (exponent i * d))
    (z : ShiftSum A (fun i ↦ exponent i * d) m) :
    eval exponent A B d m g power z =
      (by classical exact DFinsupp.lsum ℕ (fun i : {i : ι // exponent i * d ≤ m} ↦
        (B.pieceCast (Nat.sub_add_cancel i.property)).comp
          (((DirectSum.gMulLHom R B.piece).flip (power i)).comp
            (g.map (m - exponent i * d)))) z) := by
  classical
  rw [eval, sum_eq, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  congr 1
  funext i a
  simp only [evalMonomial, LinearMap.toAddMonoidHom_coe,
    LinearMap.comp_apply, LinearMap.flip_apply, DirectSum.gMulLHom_apply_apply,
    pieceCast_apply]

/-- Homogeneous coefficient evaluation preserves addition. -/
theorem eval_add {ι : Type*} (exponent : ι → ℕ)
    (A B : NonnegGradedAlgebra.{u, v} R) (d m : ℕ) (g : NonnegGradedAlgebra.Hom A B)
    (power : ∀ i, B.piece (exponent i * d))
    (x y : ShiftSum A (fun i ↦ exponent i * d) m) :
    eval exponent A B d m g power (x + y) =
      eval exponent A B d m g power x + eval exponent A B d m g power y := by
  simp only [eval_eq_lsum, map_add]

/-- Homogeneous coefficient evaluation preserves scalar multiplication. -/
theorem eval_smul {ι : Type*} (exponent : ι → ℕ)
    (A B : NonnegGradedAlgebra.{u, v} R) (d m : ℕ) (g : NonnegGradedAlgebra.Hom A B)
    (power : ∀ i, B.piece (exponent i * d)) (r : R)
    (x : ShiftSum A (fun i ↦ exponent i * d) m) :
    eval exponent A B d m g power (r • x) = r • eval exponent A B d m g power x := by
  simp only [eval_eq_lsum, map_smul]

/-- The degreewise linear map obtained by evaluating a homogeneous coefficient family. -/
def evalMap {ι : Type*} (exponent : ι → ℕ)
    (A B : NonnegGradedAlgebra.{u, v} R) (d m : ℕ) (g : NonnegGradedAlgebra.Hom A B)
    (power : ∀ i, B.piece (exponent i * d)) :
    ShiftSum A (fun i ↦ exponent i * d) m →ₗ[R] B.piece m where
  toFun := eval exponent A B d m g power
  map_add' := eval_add exponent A B d m g power
  map_smul' := eval_smul exponent A B d m g power

end Implementation

end NonnegGradedAlgebra.Adjoin
