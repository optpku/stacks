module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Derivation
public import Mathlib.Tactic.Abel

/-!
# Predifferentials on chain-graded algebras

A predifferential is a degree-`-1` graded derivation without a square-zero
assumption.  Its square is constructed explicitly as a degree-`-2` derivation,
and square-zero and graded-closed conditions are exposed as separate predicates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u v

variable {R : Type u} [CommRing R]

namespace ChainGradedAlgebra

variable (A : ChainGradedAlgebra.{u, v} R)

/-- A predifferential on `A` is a graded derivation of degree `-1`. -/
@[stacks 09PR "infrastructure: predifferentials on chain-graded algebras"]
abbrev Predifferential := Derivation A (-1)

private theorem predifferential_reindex_refl {A : ChainGradedAlgebra.{u, v} R}
    {i : ℤ} (x : A.X i) : A.reindex rfl x = x := rfl

private theorem predifferential_reindex_trans {A : ChainGradedAlgebra.{u, v} R}
    {i j k : ℤ} (h : i = j) (g : j = k) (x : A.X i) :
    A.reindex g (A.reindex h x) = A.reindex (h.trans g) x := by
  cases h
  cases g
  rfl

private theorem predifferential_map_reindex {A : ChainGradedAlgebra.{u, v} R}
    {k i j : ℤ} (f : HomogeneousMap A k) (h : i = j) (x : A.X i) :
    f j (A.reindex h x) =
      A.reindex (congrArg (fun n ↦ n + k) h) (f i x) := by
  cases h
  rfl

private theorem predifferential_mul_reindex_left {A : ChainGradedAlgebra.{u, v} R}
    {i i' j : ℤ} (h : i = i') (x : A.X i) (y : A.X j) :
    A.mul i' j (A.reindex h x) y =
      A.reindex (congrArg (fun n ↦ n + j) h) (A.mul i j x y) := by
  cases h
  rfl

private theorem predifferential_mul_reindex_right {A : ChainGradedAlgebra.{u, v} R}
    {i j j' : ℤ} (h : j = j') (x : A.X i) (y : A.X j) :
    A.mul i j' x (A.reindex h y) =
      A.reindex (congrArg (fun n ↦ i + n) h) (A.mul i j x y) := by
  cases h
  rfl

namespace Predifferential

variable {A : ChainGradedAlgebra.{u, v} R}

/-- The chain Leibniz rule for a predifferential on homogeneous elements. -/
theorem leibniz_apply (d : Predifferential A) (i j : ℤ)
    (a : A.X i) (b : A.X j) :
    d (i + j) (A.mul i j a b) =
      A.reindex (add_right_comm i (-1) j)
          (A.mul (i - 1) j (d i a) b) +
        i.negOnePow •
          A.reindex (add_assoc i j (-1)).symm
            (A.mul i (j - 1) a (d j b)) := by
  change d.val (i + j) (A.mul i j a b) =
    A.reindex (add_right_comm i (-1) j) (A.mul (i + -1) j (d.val i a) b) +
      i.negOnePow • A.reindex (add_assoc i j (-1)).symm
        (A.mul i (j + -1) a (d.val j b))
  have h := d.property i j a b
  change d.val (i + j) (A.mul i j a b) =
    A.reindex (add_right_comm i (-1) j) (A.mul (i + -1) j (d.val i a) b) +
      ((-1 : ℤ) * i).negOnePow • A.reindex (add_assoc i j (-1)).symm
        (A.mul i (j + -1) a (d.val j b)) at h
  simpa only [neg_mul, _root_.one_mul, Int.negOnePow_neg] using h

/-- The homogeneous degree-`-2` map obtained by applying a predifferential twice. -/
def squareMap (d : Predifferential A) : HomogeneousMap A (-2) :=
  HomogeneousMap.comp (Derivation.toHomogeneousMap d) (Derivation.toHomogeneousMap d)

/-- The square map is the composite of the two degree-`-1` component maps. -/
@[simp]
theorem squareMap_apply (d : Predifferential A) (i : ℤ) (x : A.X i) :
    squareMap d i x =
      A.reindex (add_assoc i (-1) (-1)) (d (i - 1) (d i x)) := by
  rfl

/-- The square of a predifferential satisfies the degree-`-2` graded Leibniz rule. -/
theorem squareMap_mem (d : Predifferential A) :
    squareMap d ∈ derivationSubmodule A (-2) := by
  change SatisfiesLeibniz A (-2) (squareMap d)
  intro i j a b
  have hs : ((-1 + -1) * i).negOnePow = 1 := by
    change (-2 * i).negOnePow = 1
    rw [neg_mul, Int.negOnePow_neg, Int.negOnePow_two_mul]
  have hd (p q : ℤ) (x : A.X p) (y : A.X q) := d.property p q x y
  change A.reindex (add_assoc (i + j) (-1) (-1))
      (d.val (i + j + -1) (d.val (i + j) (A.mul i j a b))) =
    A.reindex (add_right_comm i (-1 + -1) j)
      (A.mul (i + (-1 + -1)) j
        (A.reindex (add_assoc i (-1) (-1)) (d.val (i + -1) (d.val i a))) b) +
    ((-1 + -1) * i).negOnePow • A.reindex (add_assoc i j (-1 + -1)).symm
      (A.mul i (j + (-1 + -1)) a
        (A.reindex (add_assoc j (-1) (-1)) (d.val (j + -1) (d.val j b))))
  rw [hs, one_smul, hd i j a b]
  rw [map_add, Units.smul_def, map_zsmul]
  rw [predifferential_map_reindex d.val, predifferential_map_reindex d.val]
  rw [hd (i + -1) j (d.val i a) b, hd i (j + -1) a (d.val j b)]
  simp only [neg_mul, _root_.one_mul, Int.negOnePow_neg, map_add,
    Units.smul_def, map_zsmul, predifferential_mul_reindex_left,
    predifferential_mul_reindex_right, predifferential_reindex_trans]
  have hsign : ((i + -1).negOnePow : ℤ) = -(i.negOnePow : ℤ) := by
    rw [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one,
      mul_neg, _root_.mul_one, Units.val_neg]
  have hsq : (i.negOnePow : ℤ) * (i.negOnePow : ℤ) = 1 :=
    Int.isUnit_mul_self i.negOnePow.isUnit
  rw [hsign]
  simp only [neg_smul, smul_add, smul_smul, hsq,
    one_smul, map_zsmul]
  abel

/-- The square of a predifferential, bundled as a degree-`-2` derivation. -/
@[stacks 09PR "infrastructure: the square derivation of a predifferential"]
def square (d : Predifferential A) : Derivation A (-2) :=
  ⟨squareMap d, squareMap_mem d⟩

/-- The homogeneous map underlying `square d` is `squareMap d`. -/
@[simp]
theorem square_toHomogeneousMap (d : Predifferential A) :
    Derivation.toHomogeneousMap (square d) = squareMap d := by
  rfl

/-- Evaluation of the square derivation is evaluation of the square map. -/
@[simp]
theorem square_apply (d : Predifferential A) (i : ℤ) (x : A.X i) :
    square d i x = squareMap d i x := by
  rfl

/-- A predifferential is square-zero when its explicit square map vanishes. -/
@[stacks 09PR "infrastructure: square-zero predifferentials"]
def IsSquareZero (d : Predifferential A) : Prop :=
  squareMap d = 0

/-- Square-zero can be checked by applying the predifferential twice to homogeneous elements. -/
theorem isSquareZero_iff (d : Predifferential A) :
    IsSquareZero d ↔ ∀ i : ℤ, ∀ x : A.X i, d (i - 1) (d i x) = 0 := by
  constructor
  · intro h i x
    have hx := congrArg (fun f : HomogeneousMap A (-2) ↦ f i x) h
    change A.reindex (add_assoc i (-1) (-1)) (d (i - 1) (d i x)) = 0 at hx
    have hz := congrArg (A.reindex (add_assoc i (-1) (-1)).symm) hx
    simpa only [predifferential_reindex_trans, predifferential_reindex_refl,
      map_zero] using hz
  · intro h
    funext i
    apply LinearMap.ext
    intro x
    change A.reindex (add_assoc i (-1) (-1)) (d (i - 1) (d i x)) = 0
    rw [h i x, map_zero]

/-- The square map vanishes exactly when the bundled square derivation vanishes. -/
theorem isSquareZero_iff_square_eq_zero (d : Predifferential A) :
    IsSquareZero d ↔ square d = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg Subtype.val h

end Predifferential

namespace Derivation

variable {A : ChainGradedAlgebra.{u, v} R} {k : ℤ}

/-- A degree-`k` derivation is closed under a predifferential when the two maps
graded-commute. -/
@[stacks 09PR "infrastructure: closed graded derivations"]
def IsClosed (D : Derivation A k) (d : Predifferential A) : Prop :=
  HomogeneousMap.GradedCommutes (toHomogeneousMap D) (toHomogeneousMap d)

/-- Closedness is the usual signed commutation equation with sign `(-1)^k`. -/
theorem isClosed_iff (D : Derivation A k) (d : Predifferential A) :
    IsClosed D d ↔
      HomogeneousMap.comp (toHomogeneousMap d) (toHomogeneousMap D) =
        k.negOnePow •
          HomogeneousMap.castDegree (add_comm (-1) k)
            (HomogeneousMap.comp (toHomogeneousMap D) (toHomogeneousMap d)) := by
  unfold IsClosed HomogeneousMap.GradedCommutes
  simp only [mul_neg, _root_.mul_one, Int.negOnePow_neg]

/-- A degree-`-2` derivation is closed exactly when it commutes ordinarily
with the predifferential. -/
theorem isClosed_iff_commutes (D : Derivation A (-2)) (d : Predifferential A) :
    IsClosed D d ↔
      HomogeneousMap.Commutes (toHomogeneousMap D) (toHomogeneousMap d) := by
  unfold IsClosed HomogeneousMap.GradedCommutes HomogeneousMap.Commutes
  simp only [neg_mul, mul_neg, _root_.mul_one, neg_neg,
    show Int.negOnePow 2 = 1 from Int.negOnePow_two_mul 1, one_smul]

end Derivation

namespace Predifferential

variable {A : ChainGradedAlgebra.{u, v} R}

/-- The square derivation is closed under the original predifferential. -/
theorem square_isClosed (d : Predifferential A) :
    Derivation.IsClosed (square d) d := by
  rw [Derivation.isClosed_iff_commutes]
  unfold HomogeneousMap.Commutes
  funext i
  apply LinearMap.ext
  intro x
  change A.reindex (add_assoc i (-1 + -1) (-1))
      (d.val (i + (-1 + -1))
        (A.reindex (add_assoc i (-1) (-1)) (d.val (i + -1) (d.val i x)))) =
    A.reindex (congrArg (fun n : ℤ ↦ i + n) (add_comm (-1) (-1 + -1)))
      (A.reindex (add_assoc i (-1) (-1 + -1))
        (A.reindex (add_assoc (i + -1) (-1) (-1))
          (d.val (i + -1 + -1) (d.val (i + -1) (d.val i x)))))
  rw [predifferential_map_reindex d.val]
  simp only [predifferential_reindex_trans]

/-- The square derivation commutes ordinarily with the original predifferential. -/
theorem square_commutes (d : Predifferential A) :
    HomogeneousMap.Commutes (Derivation.toHomogeneousMap (square d))
      (Derivation.toHomogeneousMap d) := by
  exact (Derivation.isClosed_iff_commutes (square d) d).mp (square_isClosed d)

end Predifferential

end ChainGradedAlgebra
