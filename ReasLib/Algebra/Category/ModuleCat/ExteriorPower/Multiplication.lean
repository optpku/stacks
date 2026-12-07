module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication of exterior powers in `ModuleCat`

The internal grading of `ExteriorAlgebra R M` supplies heterogeneous multiplication
`Λ^n(M) × Λ^m(M) → Λ^(n + m)(M)`.  This file bundles it as a morphism from the tensor
product and records the API needed by graded algebras and Koszul complexes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- Heterogeneous multiplication between two degrees of the exterior algebra. -/
def gradedMulFun (M : ModuleCat.{v} R) {n m : ℕ}
    (x : M.exteriorPower n) (y : M.exteriorPower m) :
    M.exteriorPower (n + m) :=
  @GradedMonoid.GMul.mul ℕ (fun i ↦ ⋀[R]^i M) _ _ _ _ x y

/-- Exterior-power multiplication is additive in its left argument. -/
theorem gradedMulFun_add_left (M : ModuleCat.{v} R) {n m : ℕ}
    (x x' : M.exteriorPower n) (y : M.exteriorPower m) :
    gradedMulFun M (x + x') y = gradedMulFun M x y + gradedMulFun M x' y := by
  apply Subtype.ext
  exact add_mul x.1 x'.1 y.1

/-- Exterior-power multiplication is linear in its left argument. -/
theorem gradedMulFun_smul_left (M : ModuleCat.{v} R) {n m : ℕ}
    (r : R) (x : M.exteriorPower n) (y : M.exteriorPower m) :
    gradedMulFun M (r • x) y = r • gradedMulFun M x y := by
  apply Subtype.ext
  exact smul_mul_assoc r x.1 y.1

/-- Exterior-power multiplication is additive in its right argument. -/
theorem gradedMulFun_add_right (M : ModuleCat.{v} R) {n m : ℕ}
    (x : M.exteriorPower n) (y y' : M.exteriorPower m) :
    gradedMulFun M x (y + y') = gradedMulFun M x y + gradedMulFun M x y' := by
  apply Subtype.ext
  exact mul_add x.1 y.1 y'.1

/-- Exterior-power multiplication is linear in its right argument. -/
theorem gradedMulFun_smul_right (M : ModuleCat.{v} R) {n m : ℕ}
    (r : R) (x : M.exteriorPower n) (y : M.exteriorPower m) :
    gradedMulFun M x (r • y) = r • gradedMulFun M x y := by
  apply Subtype.ext
  exact mul_smul_comm r x.1 y.1

/-- The multiplication morphism `Λ^n(M) ⊗ Λ^m(M) ⟶ Λ^(n + m)(M)`. -/
@[stacks 01CF "exterior-power multiplication"]
noncomputable def mul (M : ModuleCat.{v} R) (n m : ℕ) :
    ModuleCat.of R (M.exteriorPower n ⊗[R] M.exteriorPower m) ⟶
      M.exteriorPower (n + m) :=
  ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.mk₂ R (gradedMulFun M)
    (gradedMulFun_add_left M) (gradedMulFun_smul_left M)
    (gradedMulFun_add_right M) (gradedMulFun_smul_right M)

/-- Exterior-power multiplication evaluates on a pure tensor by heterogeneous multiplication. -/
@[simp]
theorem mul_tmul (M : ModuleCat.{v} R) (n m : ℕ)
    (x : M.exteriorPower n) (y : M.exteriorPower m) :
    mul M n m (x ⊗ₜ[R] y) = gradedMulFun M x y := rfl

/-- Exterior-power multiplication concatenates alternating generators. -/
@[simp]
theorem mul_tmul_mk (M : ModuleCat.{v} R) (n m : ℕ)
    (x : Fin n → M) (y : Fin m → M) :
    mul M n m (mk x ⊗ₜ[R] mk y) = mk (Fin.append x y) := by
  apply Subtype.ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti x y

/-- Exterior-power multiplication is natural in the module. -/
theorem mul_naturality {M N : ModuleCat.{v} R} (f : M ⟶ N) (n m : ℕ) :
    ModuleCat.ofHom (TensorProduct.map (map f n).hom (map f m).hom) ≫ mul N n m =
      mul M n m ≫ map f (n + m) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply _root_.exteriorPower.linearMap_ext
  apply _root_.AlternatingMap.ext
  intro x
  apply _root_.exteriorPower.linearMap_ext
  apply _root_.AlternatingMap.ext
  intro y
  change mul N n m (map f n (mk x) ⊗ₜ[R] map f m (mk y)) =
    map f (n + m) (mul M n m (mk x ⊗ₜ[R] mk y))
  rw [map_mk, map_mk, mul_tmul_mk N n m, mul_tmul_mk M n m, map_mk]
  congr 1
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- The linear degree-zero unit of exterior-power multiplication, available independently of
the universe restriction on Mathlib's monoidal structure for `ModuleCat`. -/
@[stacks 01CF "universe-general degree-zero exterior unit"]
noncomputable def oneLinear (M : ModuleCat.{v} R) :
    R →ₗ[R] M.exteriorPower 0 :=
  (exteriorPower.zeroEquiv R M).symm.toLinearMap

/-- The linear degree-zero unit sends one to the empty exterior product. -/
@[simp]
theorem oneLinear_apply_one (M : ModuleCat.{v} R) :
    oneLinear M (1 : R) = mk (fun i : Fin 0 ↦ Fin.elim0 i) := by
  change (exteriorPower.zeroEquiv R M).symm (1 : R) = exteriorPower.ιMulti R 0 _
  rw [exteriorPower.zeroEquiv_symm_apply, one_smul]
  congr 1

/-- The degree-zero unit of exterior-power multiplication in the same-universe monoidal
category supported by Mathlib. -/
@[stacks 01CF "degree-zero unit for exterior multiplication"]
noncomputable def one (M : ModuleCat.{u} R) :
    𝟙_ (ModuleCat.{u} R) ⟶ M.exteriorPower 0 :=
  ModuleCat.ofHom (oneLinear M)

/-- The degree-zero unit is the empty exterior product. -/
@[simp]
theorem one_apply_one (M : ModuleCat.{u} R) :
    one M (1 : R) = mk (fun i : Fin 0 ↦ Fin.elim0 i) :=
  oneLinear_apply_one M

/-- The degree-zero unit is natural in the module. -/
theorem one_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    one M ≫ map f 0 = one N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change map f 0 (one M (1 : R)) = one N (1 : R)
  simp only [one_apply_one, map_mk]
  congr 1
  exact Subsingleton.elim _ _

/-- The Koszul sign acting on the product of degrees `n` and `m`. -/
noncomputable def koszulSignHom (M : ModuleCat.{v} R) (n m : ℕ) :
    M.exteriorPower (n + m) ⟶ M.exteriorPower (n + m) :=
  ModuleCat.ofHom (((-1 : R) ^ (n * m)) •
    (LinearMap.id : M.exteriorPower (n + m) →ₗ[R] M.exteriorPower (n + m)))

/-- The Koszul-sign endomorphism acts by the scalar `(-1)^(n * m)`. -/
@[simp]
theorem koszulSignHom_apply (M : ModuleCat.{v} R) (n m : ℕ)
    (x : M.exteriorPower (n + m)) :
    koszulSignHom M n m x = (-1 : R) ^ (n * m) • x := rfl

/-- Heterogeneous exterior multiplication is associative before identifying the two
parenthesizations of the degree. -/
theorem gradedMulFun_assoc (M : ModuleCat.{v} R) {n m k : ℕ}
    (x : M.exteriorPower n) (y : M.exteriorPower m) (z : M.exteriorPower k) :
    HEq (gradedMulFun M (gradedMulFun M x y) z)
      (gradedMulFun M x (gradedMulFun M y z)) := by
  apply (Subtype.heq_iff_coe_eq (by intro t; simp [Nat.add_assoc])).2
  exact _root_.mul_assoc x.1 y.1 z.1

private theorem homogeneous_mul_ι (M : ModuleCat.{v} R) (a : M) {n : ℕ}
    (x : M.exteriorPower n) :
    x.1 * ExteriorAlgebra.ι R a = (-1 : R) ^ n • (ExteriorAlgebra.ι R a * x.1) := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
      simp only [pow_zero, one_smul]
      exact Algebra.commutes r (ExteriorAlgebra.ι R a)
  | add _ _ _ _ _ ihx ihy =>
      simp only [add_mul, mul_add, smul_add, ihx, ihy]
  | mem_mul _ hm i x _ ih =>
      obtain ⟨b, rfl⟩ := hm
      have hab : ExteriorAlgebra.ι R b * ExteriorAlgebra.ι R a =
          -(ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b) :=
        eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap (R := R) (M := M) b a)
      calc
        (ExteriorAlgebra.ι R b * x) * ExteriorAlgebra.ι R a =
            ExteriorAlgebra.ι R b * (x * ExteriorAlgebra.ι R a) := _root_.mul_assoc _ _ _
        _ = ExteriorAlgebra.ι R b * ((-1 : R) ^ i • (ExteriorAlgebra.ι R a * x)) := by
          rw [ih]
        _ = (-1 : R) ^ (i + 1) •
            (ExteriorAlgebra.ι R a * (ExteriorAlgebra.ι R b * x)) := by
          rw [mul_smul_comm, ← _root_.mul_assoc, hab, neg_mul, _root_.mul_assoc]
          simp [pow_succ]

/-- Heterogeneous exterior multiplication is graded commutative before identifying
`n + m` with `m + n`. -/
theorem gradedMulFun_comm (M : ModuleCat.{v} R) {n m : ℕ}
    (x : M.exteriorPower n) (y : M.exteriorPower m) :
    HEq (gradedMulFun M y x)
      ((-1 : R) ^ (n * m) • gradedMulFun M x y) := by
  apply (Subtype.heq_iff_coe_eq (by intro t; simp [Nat.add_comm])).2
  obtain ⟨x, hx⟩ := x
  change y.1 * x = (-1 : R) ^ (n * m) • (x * y.1)
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
      simp only [Nat.zero_mul, pow_zero, one_smul]
      exact (Algebra.commutes r y.1).symm
  | add _ _ _ _ _ ihx ihy =>
      simp only [mul_add, add_mul, smul_add, ihx, ihy]
  | mem_mul _ hm i x _ ih =>
      obtain ⟨a, rfl⟩ := hm
      calc
        y.1 * (ExteriorAlgebra.ι R a * x) =
            (y.1 * ExteriorAlgebra.ι R a) * x := (_root_.mul_assoc _ _ _).symm
        _ = ((-1 : R) ^ m • (ExteriorAlgebra.ι R a * y.1)) * x := by
          rw [homogeneous_mul_ι M a y]
        _ = (-1 : R) ^ ((i + 1) * m) • ((ExteriorAlgebra.ι R a * x) * y.1) := by
          rw [smul_mul_assoc, _root_.mul_assoc, ih, mul_smul_comm, smul_smul,
            ← _root_.mul_assoc]
          congr 1
          rw [Nat.add_mul, Nat.one_mul, pow_add, _root_.mul_comm]

private theorem eqToHom_exteriorPower_coe (M : ModuleCat.{v} R) {n m : ℕ}
    (h : n = m) (x : M.exteriorPower n) :
    (eqToHom (congrArg (fun d ↦ M.exteriorPower d) h) x : M.exteriorPower m).1 = x.1 := by
  subst m
  rfl

/-- Exterior-power multiplication is associative, with the degree reindexing made explicit. -/
theorem mul_assoc (M : ModuleCat.{u} R) (n m k : ℕ) :
    (α_ (M.exteriorPower n) (M.exteriorPower m) (M.exteriorPower k)).hom ≫
        (M.exteriorPower n ◁ mul M m k) ≫ mul M n (m + k) =
      (mul M n m ▷ M.exteriorPower k) ≫ mul M (n + m) k ≫
        eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.add_assoc n m k)) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y z
  change gradedMulFun M x (gradedMulFun M y z) =
    eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.add_assoc n m k))
      (gradedMulFun M (gradedMulFun M x y) z)
  apply Subtype.ext
  rw [eqToHom_exteriorPower_coe M (Nat.add_assoc n m k)]
  exact (_root_.mul_assoc x.1 y.1 z.1).symm

/-- The degree-zero element is a left unit for exterior-power multiplication. -/
theorem one_mul (M : ModuleCat.{u} R) (n : ℕ) :
    (λ_ (M.exteriorPower n)).hom =
      (one M ▷ M.exteriorPower n) ≫ mul M 0 n ≫
        eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.zero_add n)) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro r
  apply LinearMap.ext
  intro x
  change r • x =
    eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.zero_add n))
      (gradedMulFun M (oneLinear M r) x)
  apply Subtype.ext
  rw [eqToHom_exteriorPower_coe M (Nat.zero_add n)]
  change r • x.1 = ((exteriorPower.zeroEquiv R M).symm r).1 * x.1
  simp [exteriorPower.zeroEquiv_symm_apply]

/-- The degree-zero element is a right unit for exterior-power multiplication. -/
theorem mul_one (M : ModuleCat.{u} R) (n : ℕ) :
    (ρ_ (M.exteriorPower n)).hom =
      (M.exteriorPower n ◁ one M) ≫ mul M n 0 ≫
        eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.add_zero n)) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro r
  change r • x =
    eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.add_zero n))
      (gradedMulFun M x (oneLinear M r))
  apply Subtype.ext
  rw [eqToHom_exteriorPower_coe M (Nat.add_zero n)]
  change r • x.1 = x.1 * ((exteriorPower.zeroEquiv R M).symm r).1
  simp [exteriorPower.zeroEquiv_symm_apply]

/-- Exterior-power multiplication is graded commutative with respect to the symmetric
braiding and the Koszul sign. -/
theorem mul_braiding (M : ModuleCat.{u} R) (n m : ℕ) :
    (β_ (M.exteriorPower n) (M.exteriorPower m)).hom ≫ mul M m n =
      mul M n m ≫ koszulSignHom M n m ≫
        eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.add_comm n m)) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change gradedMulFun M y x =
    eqToHom (congrArg (fun d ↦ M.exteriorPower d) (Nat.add_comm n m))
      ((-1 : R) ^ (n * m) • gradedMulFun M x y)
  apply Subtype.ext
  rw [eqToHom_exteriorPower_coe M (Nat.add_comm n m)]
  exact (Subtype.heq_iff_coe_eq (by intro t; simp [Nat.add_comm])).mp
    (gradedMulFun_comm M x y)

end ModuleCat.exteriorPower

