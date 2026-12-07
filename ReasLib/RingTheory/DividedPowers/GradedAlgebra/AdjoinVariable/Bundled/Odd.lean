module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled.Implementation

/-!
# Bundled graded algebras obtained by adjoining an odd variable

The exterior-variable algebra, its coefficient decomposition, and its universal property.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

namespace Odd

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- The exponent-zero index in a homogeneous odd-variable coefficient piece. -/
def zeroIndex (m : ℕ) : {i : Fin 2 // (i : ℕ) * d ≤ m} :=
  ⟨(0 : Fin 2),
    Eq.mp (congrArg (fun q ↦ q ≤ m) (Nat.zero_mul d).symm) (Nat.zero_le m)⟩

/-- The exponent-one index in the degree of an odd variable. -/
def oneIndexOfLE {m : ℕ} (h : d ≤ m) : {i : Fin 2 // (i : ℕ) * d ≤ m} :=
  ⟨(1 : Fin 2),
    Eq.mp (congrArg (fun q ↦ q ≤ m) (Nat.one_mul d).symm) h⟩

/-- The exponent-one index in the degree of an odd variable. -/
def oneIndex : {i : Fin 2 // (i : ℕ) * d ≤ d} :=
  oneIndexOfLE d (le_refl d)

/-- Addition of odd exponents when their sum is still below two. -/
def addIndex {m n : ℕ} (i : {i : Fin 2 // (i : ℕ) * d ≤ m})
    (j : {j : Fin 2 // (j : ℕ) * d ≤ n})
    (hij : (i : ℕ) + (j : ℕ) < 2) :
    {k : Fin 2 // (k : ℕ) * d ≤ m + n} :=
  ⟨⟨(i : ℕ) + (j : ℕ), hij⟩,
    Eq.mp (congrArg (fun q ↦ q ≤ m + n) (Nat.add_mul i j d).symm)
      (Nat.add_le_add i.property j.property)⟩

/-- The Koszul sign produced by moving the left variable monomial past the right coefficient. -/
def koszulSign {n : ℕ} (i : Fin 2) (j : {j : Fin 2 // (j : ℕ) * d ≤ n}) : R :=
  (-1 : R) ^ ((i : ℕ) * d * (n - (j : ℕ) * d))

/-- Multiplication of two homogeneous odd-variable monomials.  A product containing `T * T`
is explicitly zero; all other products carry the Koszul sign forced by the coefficient degree. -/
def monomialMul {m n : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * d ≤ m}) (x : A.piece (m - (i : ℕ) * d))
    (j : {j : Fin 2 // (j : ℕ) * d ≤ n}) (y : A.piece (n - (j : ℕ) * d)) :
    Piece A d (m + n) :=
  if hij : (i : ℕ) + (j : ℕ) < 2 then
    DFinsupp.single (addIndex d i j hij)
      (koszulSign (R := R) d i j •
        Implementation.coefficientMul A d m n i j i.property j.property x y)
  else 0

/-- Explicit heterogeneous multiplication on the odd-variable coefficient pieces. -/
def mul {m n : ℕ} (x : Piece A d m) (y : Piece A d n) : Piece A d (m + n) :=
  Implementation.sum x fun i xi ↦
    Implementation.sum y fun j yj ↦ monomialMul A d i xi j yj

theorem monomialMul_zero_right {m n : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * d ≤ m}) (x : A.piece (m - (i : ℕ) * d))
    (j : {j : Fin 2 // (j : ℕ) * d ≤ n}) : monomialMul A d i x j 0 = 0 := by
  unfold monomialMul
  split_ifs
  · rw [Implementation.coefficientMul_zero_right]
    rw [smul_zero]
    exact DFinsupp.single_zero _
  · rfl

theorem monomialMul_zero_left {m n : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * d ≤ m})
    (j : {j : Fin 2 // (j : ℕ) * d ≤ n}) (y : A.piece (n - (j : ℕ) * d)) :
    monomialMul A d i 0 j y = 0 := by
  unfold monomialMul
  split_ifs
  · rw [Implementation.coefficientMul_zero_left]
    rw [smul_zero]
    exact DFinsupp.single_zero _
  · rfl

theorem monomialMul_add_right {m n : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * d ≤ m}) (x : A.piece (m - (i : ℕ) * d))
    (j : {j : Fin 2 // (j : ℕ) * d ≤ n}) (y z : A.piece (n - (j : ℕ) * d)) :
    monomialMul A d i x j (y + z) = monomialMul A d i x j y + monomialMul A d i x j z := by
  unfold monomialMul
  split_ifs
  · rw [Implementation.coefficientMul_add_right]
    rw [smul_add]
    exact DFinsupp.single_add _ _ _
  · exact (add_zero _).symm

theorem monomialMul_add_left {m n : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * d ≤ m}) (x y : A.piece (m - (i : ℕ) * d))
    (j : {j : Fin 2 // (j : ℕ) * d ≤ n}) (z : A.piece (n - (j : ℕ) * d)) :
    monomialMul A d i (x + y) j z = monomialMul A d i x j z + monomialMul A d i y j z := by
  unfold monomialMul
  split_ifs
  · rw [Implementation.coefficientMul_add_left]
    rw [smul_add]
    exact DFinsupp.single_add _ _ _
  · exact (add_zero _).symm

/-- Multiplication of two one-term odd-variable representatives is `monomialMul`. -/
@[simp]
theorem single_mul_single {m n : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * d ≤ m}) (x : A.piece (m - (i : ℕ) * d))
    (j : {j : Fin 2 // (j : ℕ) * d ≤ n}) (y : A.piece (n - (j : ℕ) * d)) :
    mul A d (DFinsupp.single i x) (DFinsupp.single j y) = monomialMul A d i x j y := by
  unfold mul
  rw [Implementation.sum_single_index]
  · change Implementation.sum (DFinsupp.single j y) (fun j yj ↦ monomialMul A d i x j yj) =
      monomialMul A d i x j y
    exact Implementation.sum_single_index
      (β := fun j : {j : Fin 2 // (j : ℕ) * d ≤ n} ↦ A.piece (n - (j : ℕ) * d))
      (M := Piece A d (m + n)) j y (fun j yj ↦ monomialMul A d i x j yj)
      (monomialMul_zero_right A d i x j)
  · change Implementation.sum (DFinsupp.single j y) (fun j yj ↦ monomialMul A d i 0 j yj) = 0
    simp only [monomialMul_zero_left, Implementation.sum_zero]

/-- The homogeneous unit of the odd-variable coefficient model. -/
def one : Piece A d 0 :=
  DFinsupp.single (zeroIndex d 0)
    (cast (congrArg A.piece <|
      (Nat.sub_zero 0).symm.trans <|
        congrArg (fun q ↦ 0 - q) (Nat.zero_mul d).symm) <|
      (GradedMonoid.GOne.one : A.piece 0))

/-- Odd-variable coefficient pieces carry their explicit heterogeneous multiplication. -/
noncomputable instance pieceGMul : GradedMonoid.GMul (Piece A d) where
  mul := mul A d

/-- Odd-variable coefficient pieces carry their explicit homogeneous unit. -/
noncomputable instance pieceGOne : GradedMonoid.GOne (Piece A d) where
  one := one A d

/-- The odd-variable coefficient unit is a left identity. -/
theorem one_mul (x : GradedMonoid (Piece A d)) : 1 * x = x := sorry

/-- The odd-variable coefficient unit is a right identity. -/
theorem mul_one (x : GradedMonoid (Piece A d)) : x * 1 = x := sorry

/-- Explicit odd-variable coefficient multiplication is associative. -/
theorem mul_assoc (x y z : GradedMonoid (Piece A d)) : x * y * z = x * (y * z) := sorry

/-- Odd-variable coefficient pieces form a graded monoid. -/
noncomputable instance pieceGMonoid : GradedMonoid.GMonoid (Piece A d) where
  one_mul := one_mul A d
  mul_one := mul_one A d
  mul_assoc := mul_assoc A d

/-- Multiplication by a zero odd-variable coefficient vanishes on the right. -/
theorem mul_zero {m n : ℕ} (x : Piece A d m) :
    GradedMonoid.GMul.mul x (0 : Piece A d n) = 0 := by
  change mul A d x 0 = 0
  simp only [mul, Implementation.sum_zero_index, Implementation.sum_zero]

/-- Multiplication by a zero odd-variable coefficient vanishes on the left. -/
theorem zero_mul {m n : ℕ} (y : Piece A d n) :
    GradedMonoid.GMul.mul (0 : Piece A d m) y = 0 := by
  change mul A d 0 y = 0
  simp only [mul, Implementation.sum_zero_index]

/-- Odd-variable coefficient multiplication distributes over addition on the right. -/
theorem mul_add {m n : ℕ} (x : Piece A d m) (y z : Piece A d n) :
    GradedMonoid.GMul.mul x (y + z) =
      GradedMonoid.GMul.mul x y + GradedMonoid.GMul.mul x z := by
  change mul A d x (y + z) = mul A d x y + mul A d x z
  unfold mul
  have hsum : ∀ (i : {i : Fin 2 // (i : ℕ) * d ≤ m}) (xi : A.piece (m - (i : ℕ) * d)),
      Implementation.sum (y + z) (fun j yj ↦ monomialMul A d i xi j yj) =
        Implementation.sum y (fun j yj ↦ monomialMul A d i xi j yj) +
          Implementation.sum z (fun j yj ↦ monomialMul A d i xi j yj) := by
    intro i xi
    exact Implementation.sum_add_index y z _ (monomialMul_zero_right A d i xi)
      (fun j a b ↦ monomialMul_add_right A d i xi j a b)
  simp only [hsum, Implementation.sum_add]

/-- Odd-variable coefficient multiplication distributes over addition on the left. -/
theorem add_mul {m n : ℕ} (x y : Piece A d m) (z : Piece A d n) :
    GradedMonoid.GMul.mul (x + y) z =
      GradedMonoid.GMul.mul x z + GradedMonoid.GMul.mul y z := by
  change mul A d (x + y) z = mul A d x z + mul A d y z
  unfold mul
  apply Implementation.sum_add_index
  · change ∀ i, Implementation.sum z (fun j yj ↦ monomialMul A d i 0 j yj) = 0
    intro i
    simp only [monomialMul_zero_left, Implementation.sum_zero]
  · change ∀ i a b, Implementation.sum z (fun j yj ↦ monomialMul A d i (a + b) j yj) =
      Implementation.sum z (fun j yj ↦ monomialMul A d i a j yj) +
        Implementation.sum z (fun j yj ↦ monomialMul A d i b j yj)
    intro i a b
    simp only [monomialMul_add_left, Implementation.sum_add]

/-- Odd-variable coefficient pieces form a graded nonunital nonassociative semiring. -/
noncomputable instance pieceGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring (Piece A d) where
  mul_zero := mul_zero A d
  zero_mul := zero_mul A d
  mul_add := mul_add A d
  add_mul := add_mul A d

/-- The natural-number cast into degree zero of the odd-variable model. -/
def natCast (n : ℕ) : Piece A d 0 := n • one A d

/-- The odd-variable natural-number cast sends zero to zero. -/
theorem natCast_zero : natCast A d 0 = 0 := by
  simp [natCast]

/-- The odd-variable natural-number cast preserves successors. -/
theorem natCast_succ (n : ℕ) : natCast A d (n + 1) = natCast A d n + one A d := by
  simp [natCast, add_smul]

/-- Odd-variable coefficient pieces form a graded semiring. -/
noncomputable instance pieceGSemiring : DirectSum.GSemiring (Piece A d) where
  natCast := natCast A d
  natCast_zero := natCast_zero A d
  natCast_succ := natCast_succ A d

/-- The structural scalar map into degree zero of the odd-variable model. -/
def algebraMap : R →+ Piece A d 0 :=
  (LinearMap.toSpanSingleton R (Piece A d 0) (one A d)).toAddMonoidHom

/-- The odd-variable structural scalar map preserves one. -/
theorem algebraMap_one : algebraMap A d 1 = GradedMonoid.GOne.one := by
  change (1 : R) • one A d = one A d
  exact one_smul R _

/-- The odd-variable structural scalar map preserves multiplication. -/
theorem algebraMap_mul (r s : R) :
    GradedMonoid.mk 0 (algebraMap A d (r * s)) =
      GradedMonoid.mk 0 (GradedMonoid.GMul.mul (algebraMap A d r) (algebraMap A d s)) := sorry

/-- Scalars commute with every homogeneous odd-variable coefficient. -/
theorem algebraMap_commutes (r : R) (x : GradedMonoid (Piece A d)) :
    GradedMonoid.mk 0 (algebraMap A d r) * x =
      x * GradedMonoid.mk 0 (algebraMap A d r) := sorry

/-- Scalar multiplication agrees with multiplication by the degree-zero scalar image. -/
theorem algebraMap_smul (r : R) (x : GradedMonoid (Piece A d)) :
    r • x = GradedMonoid.mk 0 (algebraMap A d r) * x := sorry

/-- Odd-variable coefficient pieces inherit their graded `R`-algebra structure. -/
noncomputable instance pieceGAlgebra : DirectSum.GAlgebra R (Piece A d) where
  toFun := algebraMap A d
  map_one := algebraMap_one A d
  map_mul := algebraMap_mul A d
  commutes := algebraMap_commutes A d
  smul_def := algebraMap_smul A d

/-- Odd-degree adjoining multiplication obeys the Koszul commutativity rule. -/
theorem mul_comm (hd : Odd d) (m n : ℕ) (x : Piece A d m) (y : Piece A d n) :
    GradedMonoid.GMul.mul x y =
      cast (congrArg (Piece A d) (Nat.add_comm n m))
        (((-1 : R) ^ (m * n)) • GradedMonoid.GMul.mul y x) := sorry

/-- Odd homogeneous elements square to zero after adjoining an odd variable. -/
theorem sq_eq_zero_of_odd (hd : Odd d) {m : ℕ} (hm : Odd m) (x : Piece A d m) :
    GradedMonoid.GMul.mul x x = 0 := sorry

/-- The strictly graded-commutative law selected by an oddness proof for the adjoined degree. -/
theorem pieceIsStrictlyCommutative (hd : Odd d) :
    DirectSum.Graded.IsStrictlyCommutative R (Piece A d) := by
  exact {
    mul_comm := mul_comm A d hd
    sq_eq_zero_of_odd := sq_eq_zero_of_odd A d hd }

/-- Example 23.6.2 (Adjoining odd variable) (Tag 09PH): the canonical bundled nonnegative
graded algebra obtained by adjoining an exterior variable of positive odd degree `d`. -/
@[stacks 09PH "bundled odd-variable algebra"]
def algebra (hd : Odd d) : NonnegGradedAlgebra.{u, v} R where
  piece := Piece A d
  pieceAddCommGroup := fun _ ↦ inferInstance
  pieceModule := fun _ ↦ inferInstance
  pieceGSemiring := pieceGSemiring A d
  pieceGAlgebra := pieceGAlgebra A d
  pieceIsStrictlyCommutative := pieceIsStrictlyCommutative A d hd

/-- The constant-coefficient representative of a homogeneous base element. -/
def baseCoeff (m : ℕ) (x : A.piece m) : Piece A d m :=
  DFinsupp.single (zeroIndex d m)
    (cast (congrArg A.piece <|
      (Nat.sub_zero m).symm.trans <|
        congrArg (fun q ↦ m - q) (Nat.zero_mul d).symm) x)

/-- Constant-coefficient inclusion preserves addition. -/
theorem baseCoeff_add (m : ℕ) (x y : A.piece m) :
    baseCoeff A d m (x + y) = baseCoeff A d m x + baseCoeff A d m y := by
  unfold baseCoeff
  exact (congrArg (DFinsupp.single (zeroIndex d m))
    (Implementation.cast_add A ((Nat.sub_zero m).symm.trans (congrArg (fun q ↦ m - q) (Nat.zero_mul d).symm)) x y)).trans (DFinsupp.single_add _ _ _)

/-- Constant-coefficient inclusion preserves scalar multiplication. -/
theorem baseCoeff_smul (m : ℕ) (r : R) (x : A.piece m) :
    baseCoeff A d m (r • x) = r • baseCoeff A d m x := by
  unfold baseCoeff
  exact (congrArg (DFinsupp.single (zeroIndex d m))
    (Implementation.cast_smul A ((Nat.sub_zero m).symm.trans (congrArg (fun q ↦ m - q) (Nat.zero_mul d).symm)) r x)).trans (DFinsupp.single_smul r _)

/-- The degreewise linear constant-coefficient inclusion. -/
def baseMap (m : ℕ) : A.piece m →ₗ[R] Piece A d m where
  toFun := baseCoeff A d m
  map_add' := baseCoeff_add A d m
  map_smul' := baseCoeff_smul A d m

/-- The coefficient selected by the exponent-zero index lies in the unshifted base degree. -/
theorem zeroCoefficientDegree (m : ℕ) :
    m - (zeroIndex d m : ℕ) * d = m := by
  simp [zeroIndex]

/-- The coefficient selected by the exponent-one index lies in degree `m - d`. -/
theorem oneCoefficientDegree {m : ℕ} (h : d ≤ m) :
    m - (oneIndexOfLE d h : ℕ) * d = m - d := by
  simp [oneIndexOfLE]

/-- Projection of an odd-variable coefficient family onto its constant coefficient. -/
def baseProjection (m : ℕ) : Piece A d m →ₗ[R] A.piece m :=
  (A.pieceCast <|
    (congrArg (fun q : ℕ ↦ m - q) (Nat.zero_mul d)).trans (Nat.sub_zero m)).comp <|
      DFinsupp.lapply (zeroIndex d m)

/-- Projecting a constant coefficient recovers the original homogeneous element. -/
theorem baseProjection_baseMap (m : ℕ) (x : A.piece m) :
    baseProjection A d m (baseMap A d m x) = x := by
  change (A.pieceCast ((congrArg (fun q : ℕ ↦ m - q) (Nat.zero_mul d)).trans
    (Nat.sub_zero m))) (baseCoeff A d m x (zeroIndex d m)) = x
  rw [Implementation.pieceCast_apply]
  unfold baseCoeff
  rw [DFinsupp.single_eq_same]
  exact (cast_cast (congrArg A.piece ((Nat.sub_zero m).symm.trans (congrArg (fun q ↦ m - q) (Nat.zero_mul d).symm)))
    (congrArg A.piece ((Nat.sub_zero m).symm.trans (congrArg (fun q ↦ m - q) (Nat.zero_mul d).symm)).symm) x).trans (cast_eq _ x)

/-- Below the variable degree, a homogeneous odd-variable coefficient family has only its
constant coefficient. -/
theorem baseMap_baseProjection_of_lt {m : ℕ} (h : m < d) (x : Piece A d m) :
    baseMap A d m (baseProjection A d m x) = x := by
  apply DFinsupp.ext
  intro i
  have hi : i = zeroIndex d m := by
    apply Subtype.ext
    apply Fin.ext
    have hlt := (i : Fin 2).isLt
    have hcases : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hcases with hi | hi
    · exact hi
    · have hle : d ≤ m := by simpa only [hi, Nat.one_mul] using i.property
      omega
  subst i
  change DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (zeroIndex d m)
    (cast (congrArg A.piece (zeroCoefficientDegree d m).symm)
      (A.pieceCast (zeroCoefficientDegree d m) (x (zeroIndex d m)))) (zeroIndex d m) = _
  rw [DFinsupp.single_eq_same, Implementation.pieceCast_apply]
  exact Implementation.cast_roundtrip _ _ _

/-- Below the variable degree, the odd-variable homogeneous piece is canonically the
corresponding homogeneous piece of the base algebra. -/
@[stacks 09PH "odd-variable low-degree coefficient identification"]
def baseEquivOfLT {m : ℕ} (h : m < d) : Piece A d m ≃ₗ[R] A.piece m where
  toLinearMap := baseProjection A d m
  invFun := baseMap A d m
  left_inv := baseMap_baseProjection_of_lt A d h
  right_inv := baseProjection_baseMap A d m

/-- Projection of an odd-variable coefficient family onto its variable coefficient. -/
def variableProjection {m : ℕ} (h : d ≤ m) : Piece A d m →ₗ[R] A.piece (m - d) :=
  (A.pieceCast <| congrArg (fun q : ℕ ↦ m - q) (Nat.one_mul d)).comp <|
    DFinsupp.lapply (oneIndexOfLE d h)

/-- Insert a base coefficient as the coefficient of the odd variable in total degree `m`. -/
def variableMap {m : ℕ} (h : d ≤ m) : A.piece (m - d) →ₗ[R] Piece A d m :=
  (DFinsupp.lsingle (oneIndexOfLE d h)).comp <|
    A.pieceCast (congrArg (fun q : ℕ ↦ m - q) (Nat.one_mul d)).symm

theorem zeroIndex_ne_oneIndexOfLE {m : ℕ} (h : d ≤ m) :
    zeroIndex d m ≠ oneIndexOfLE d h := by
  intro e
  have he := congrArg (fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ (i : ℕ)) e
  simp only [zeroIndex, oneIndexOfLE, Fin.val_zero, Fin.val_one] at he
  exact Nat.zero_ne_one he

theorem baseMap_apply_baseProjection (m : ℕ) (x : Piece A d m) :
    baseMap A d m (baseProjection A d m x) (zeroIndex d m) = x (zeroIndex d m) := by
  change DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (zeroIndex d m)
    (cast (congrArg A.piece (zeroCoefficientDegree d m).symm)
      (A.pieceCast (zeroCoefficientDegree d m) (x (zeroIndex d m)))) (zeroIndex d m) = _
  rw [DFinsupp.single_eq_same, Implementation.pieceCast_apply]
  exact Implementation.cast_roundtrip _ _ _

theorem variableMap_apply_variableProjection {m : ℕ} (h : d ≤ m) (x : Piece A d m) :
    variableMap A d h (variableProjection A d h x) (oneIndexOfLE d h) =
      x (oneIndexOfLE d h) := by
  change DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (oneIndexOfLE d h)
    (A.pieceCast (oneCoefficientDegree d h).symm
      (A.pieceCast (oneCoefficientDegree d h) (x (oneIndexOfLE d h)))) (oneIndexOfLE d h) = _
  rw [DFinsupp.single_eq_same, Implementation.pieceCast_apply, Implementation.pieceCast_apply]
  exact Implementation.cast_roundtrip _ _ _

theorem baseProjection_variableMap {m : ℕ} (h : d ≤ m) (x : A.piece (m - d)) :
    baseProjection A d m (variableMap A d h x) = 0 := by
  change A.pieceCast (zeroCoefficientDegree d m)
    (DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (oneIndexOfLE d h)
      (A.pieceCast (oneCoefficientDegree d h).symm x) (zeroIndex d m)) = 0
  rw [DFinsupp.single_eq_of_ne (zeroIndex_ne_oneIndexOfLE d h), map_zero]

theorem variableProjection_baseMap {m : ℕ} (h : d ≤ m) (x : A.piece m) :
    variableProjection A d h (baseMap A d m x) = 0 := by
  change A.pieceCast (oneCoefficientDegree d h)
    (DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (zeroIndex d m)
      (cast (congrArg A.piece (zeroCoefficientDegree d m).symm) x) (oneIndexOfLE d h)) = 0
  rw [DFinsupp.single_eq_of_ne (zeroIndex_ne_oneIndexOfLE d h).symm, map_zero]

theorem variableProjection_variableMap {m : ℕ} (h : d ≤ m) (x : A.piece (m - d)) :
    variableProjection A d h (variableMap A d h x) = x := by
  change A.pieceCast (oneCoefficientDegree d h)
    (DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (oneIndexOfLE d h)
      (A.pieceCast (oneCoefficientDegree d h).symm x) (oneIndexOfLE d h)) = x
  rw [DFinsupp.single_eq_same, Implementation.pieceCast_apply, Implementation.pieceCast_apply]
  exact Implementation.cast_roundtrip _ _ _

/-- Split an odd-variable coefficient family into its constant and variable coefficients. -/
def split {m : ℕ} (h : d ≤ m) : Piece A d m →ₗ[R] A.piece m × A.piece (m - d) :=
  (baseProjection A d m).prod (variableProjection A d h)

/-- Assemble an odd-variable coefficient family from its constant and variable coefficients. -/
def combine {m : ℕ} (h : d ≤ m) : A.piece m × A.piece (m - d) →ₗ[R] Piece A d m :=
  (baseMap A d m).comp (LinearMap.fst R _ _) +
    (variableMap A d h).comp (LinearMap.snd R _ _)

/-- Splitting after assembling the two coefficients is the identity. -/
theorem split_combine {m : ℕ} (h : d ≤ m)
    (x : A.piece m × A.piece (m - d)) :
    split A d h (combine A d h x) = x := by
  apply Prod.ext
  · change baseProjection A d m (baseMap A d m x.1 + variableMap A d h x.2) = x.1
    rw [map_add, baseProjection_baseMap, baseProjection_variableMap, add_zero]
  · change variableProjection A d h (baseMap A d m x.1 + variableMap A d h x.2) = x.2
    rw [map_add, variableProjection_baseMap, variableProjection_variableMap, zero_add]

/-- Assembling the two projections of a coefficient family recovers that family. -/
theorem combine_split {m : ℕ} (h : d ≤ m) (x : Piece A d m) :
    combine A d h (split A d h x) = x := by
  apply DFinsupp.ext
  intro i
  have hlt := (i : Fin 2).isLt
  have hcases : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  rcases hcases with hi | hi
  · have he : i = zeroIndex d m := Subtype.ext (Fin.ext hi)
    subst i
    change (baseMap A d m (baseProjection A d m x) +
      variableMap A d h (variableProjection A d h x)) (zeroIndex d m) = _
    rw [DFinsupp.add_apply, baseMap_apply_baseProjection]
    change x (zeroIndex d m) + DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (oneIndexOfLE d h) _ (zeroIndex d m) = _
    rw [DFinsupp.single_eq_of_ne (zeroIndex_ne_oneIndexOfLE d h), add_zero]
  · have he : i = oneIndexOfLE d h := Subtype.ext (Fin.ext hi)
    subst i
    change (baseMap A d m (baseProjection A d m x) +
      variableMap A d h (variableProjection A d h x)) (oneIndexOfLE d h) = _
    rw [DFinsupp.add_apply, variableMap_apply_variableProjection]
    change DFinsupp.single (β := fun i : {i : Fin 2 // (i : ℕ) * d ≤ m} ↦ A.piece (m - (i : ℕ) * d)) (zeroIndex d m) _ (oneIndexOfLE d h) + x (oneIndexOfLE d h) = _
    rw [DFinsupp.single_eq_of_ne (zeroIndex_ne_oneIndexOfLE d h).symm, zero_add]

/-- An odd-variable piece is canonically the product of its constant coefficient and its
variable coefficient whenever the variable degree is at most the total degree. -/
@[stacks 09PH "odd-variable homogeneous coefficient splitting"]
def splitEquiv {m : ℕ} (h : d ≤ m) :
    Piece A d m ≃ₗ[R] A.piece m × A.piece (m - d) where
  toLinearMap := split A d h
  invFun := combine A d h
  left_inv := combine_split A d h
  right_inv := split_combine A d h

/-- Constant coefficients preserve the graded unit. -/
theorem baseMap_one : baseMap A d 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one := by
  rfl

/-- Constant coefficients preserve homogeneous multiplication. -/
theorem baseMap_mul (m n : ℕ) (x : A.piece m) (y : A.piece n) :
    baseMap A d (m + n) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (baseMap A d m x) (baseMap A d n y) := sorry

/-- The canonical graded-algebra inclusion into an odd-variable extension. -/
def inclusion (hd : Odd d) : A ⟶ algebra A d hd where
  map := baseMap A d
  map_one := baseMap_one A d
  map_mul := baseMap_mul A d

/-- The homogeneous coefficient vector representing the adjoined odd variable. -/
def generator : Piece A d d :=
  DFinsupp.single (oneIndex d)
    (cast (congrArg A.piece <|
      (Nat.sub_self d).symm.trans <|
        congrArg (fun q ↦ d - q) (Nat.one_mul d).symm) <|
      (GradedMonoid.GOne.one : A.piece 0))

/-- The adjoined odd generator squares to zero. -/
@[simp]
theorem generator_sq :
    GradedMonoid.GMul.mul (generator A d) (generator A d) = 0 := by
  change mul A d (generator A d) (generator A d) = 0
  unfold generator
  rw [single_mul_single]
  simp [monomialMul, oneIndex, oneIndexOfLE]

/-- The canonical inclusion is the constant-coefficient formula in every degree. -/
@[simp]
theorem inclusion_apply (hd : Odd d) (m : ℕ) (x : A.piece m) :
    (inclusion A d hd).map m x = baseCoeff A d m x := by
  rfl

/-- Maps out of an odd-variable extension are determined by their restriction to the base and
their value on the adjoined variable. -/
theorem hom_ext (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (f g : algebra A d hd ⟶ B) (hbase : inclusion A d hd ≫ f = inclusion A d hd ≫ g)
    (hgenerator : f.map d (generator A d) = g.map d (generator A d)) : f = g := sorry

/-- The exterior powers of a chosen odd homogeneous target element. -/
def powers {B : NonnegGradedAlgebra.{u, v} R} (x : B.piece d) (i : Fin 2) :
    B.piece ((i : ℕ) * d) :=
  cast (congrArg B.piece (Nat.nsmul_eq_mul i d))
    (GradedMonoid.GMonoid.gnpow (i : ℕ) x)

/-- The degreewise evaluation map determined by a base map and the image of the odd variable. -/
def liftMap {B : NonnegGradedAlgebra.{u, v} R} (g : A ⟶ B) (x : B.piece d) (m : ℕ) :
    Piece A d m →ₗ[R] B.piece m :=
  Implementation.evalMap (fun i : Fin 2 ↦ i) A B d m g (powers d x)

/-- Odd-variable evaluation preserves the graded unit. -/
theorem liftMap_one {B : NonnegGradedAlgebra.{u, v} R} (g : A ⟶ B) (x : B.piece d) :
    liftMap A d g x 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one := sorry

/-- Odd-variable evaluation preserves homogeneous multiplication when the adjoined degree is
odd, so the target image of the generator squares to zero. -/
theorem liftMap_mul (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) (m n : ℕ) (a : Piece A d m) (b : Piece A d n) :
    liftMap A d g x (m + n) (GradedMonoid.GMul.mul a b) =
      GradedMonoid.GMul.mul (liftMap A d g x m a) (liftMap A d g x n b) := sorry

/-- The explicit graded-algebra lift determined by a base map and an odd homogeneous element. -/
def lift (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R} (g : A ⟶ B) (x : B.piece d) :
    algebra A d hd ⟶ B where
  map := liftMap A d g x
  map_one := liftMap_one A d g x
  map_mul := liftMap_mul A d hd g x

/-- The explicit odd-variable lift restricts to the prescribed base map. -/
@[simp]
theorem lift_base (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) : inclusion A d hd ≫ lift A d hd g x = g := sorry

/-- The explicit odd-variable lift sends the generator to the prescribed homogeneous element. -/
@[simp]
theorem lift_generator (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) :
    (lift A d hd g x).map d (generator A d) = x := sorry

/-- Every morphism out of an odd-variable extension is the lift of its base restriction and its
value on the adjoined generator. -/
theorem hom_eq_lift (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (f : algebra A d hd ⟶ B) :
    f = lift A d hd (inclusion A d hd ≫ f) (f.map d (generator A d)) := by
  apply hom_ext A d hd
  · show inclusion A d hd ≫ f = inclusion A d hd ≫
      lift A d hd (inclusion A d hd ≫ f) (f.map d (generator A d))
    rw [lift_base]
  · show f.map d (generator A d) =
      (lift A d hd (inclusion A d hd ≫ f) (f.map d (generator A d))).map d (generator A d)
    rw [lift_generator]

/-- Postcomposition of an odd-variable lift acts on its base map and generator value. -/
@[simp]
theorem lift_comp (hd : Odd d) {B C : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) (f : B ⟶ C) :
    lift A d hd g x ≫ f = lift A d hd (g ≫ f) (f.map d x) := by
  apply hom_ext A d hd
  · show inclusion A d hd ≫ (lift A d hd g x ≫ f) =
      inclusion A d hd ≫ lift A d hd (g ≫ f) (f.map d x)
    rw [← Category.assoc, lift_base, lift_base]
  · show (lift A d hd g x ≫ f).map d (generator A d) =
      (lift A d hd (g ≫ f) (f.map d x)).map d (generator A d)
    change f.map d ((lift A d hd g x).map d (generator A d)) = _
    rw [lift_generator, lift_generator]

/-- A morphism from the odd-variable extension has the prescribed base restriction and generator
value. -/
def IsLift (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) (f : algebra A d hd ⟶ B) : Prop :=
  inclusion A d hd ≫ f = g ∧ f.map d (generator A d) = x

/-- The explicit odd-variable lift satisfies its universal specification. -/
theorem lift_isLift (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) : IsLift A d hd g x (lift A d hd g x) := by
  exact ⟨lift_base A d hd g x, lift_generator A d hd g x⟩

/-- Every morphism satisfying the odd-variable universal specification is the explicit lift. -/
theorem lift_unique (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) (f : algebra A d hd ⟶ B)
    (hf : IsLift A d hd g x f) : f = lift A d hd g x := by
  apply hom_ext A d hd
  · show inclusion A d hd ≫ f = inclusion A d hd ≫ lift A d hd g x
    rw [lift_base]
    exact hf.1
  · show f.map d (generator A d) = (lift A d hd g x).map d (generator A d)
    rw [lift_generator]
    exact hf.2

/-- A base map and a degree-`d` target element determine a unique odd-variable lift. -/
theorem existsUnique_lift (hd : Odd d) {B : NonnegGradedAlgebra.{u, v} R}
    (g : A ⟶ B) (x : B.piece d) :
    ∃! f : algebra A d hd ⟶ B, IsLift A d hd g x f := by
  exact ⟨lift A d hd g x, lift_isLift A d hd g x, fun f hf ↦
    lift_unique A d hd g x f hf⟩

end Odd

end NonnegGradedAlgebra.Adjoin
