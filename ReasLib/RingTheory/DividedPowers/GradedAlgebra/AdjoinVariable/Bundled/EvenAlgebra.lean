module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled.Implementation

/-!
# Bundled graded algebras obtained by adjoining an even variable

The divided-power variable algebra, its inclusion, and its divided monomials.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

namespace Even

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- The exponent-zero index in a homogeneous even-variable coefficient piece. -/
def zeroIndex (m : ℕ) : {i : ℕ // i * d ≤ m} :=
  ⟨0, Eq.mp (congrArg (fun q ↦ q ≤ m) (Nat.zero_mul d).symm) (Nat.zero_le m)⟩

/-- The exponent-one index in the degree of an even variable. -/
def oneIndex : {i : ℕ // i * d ≤ d} :=
  ⟨1, Eq.mp (congrArg (fun q ↦ q ≤ d) (Nat.one_mul d).symm) (le_refl d)⟩

/-- Addition of exponent indices in bounded even-variable coefficient pieces. -/
def addIndex {m n : ℕ} (i : {i : ℕ // i * d ≤ m}) (j : {j : ℕ // j * d ≤ n}) :
    {k : ℕ // k * d ≤ m + n} :=
  ⟨i + j, Eq.mp (congrArg (fun q ↦ q ≤ m + n) (Nat.add_mul i j d).symm)
    (Nat.add_le_add i.property j.property)⟩

/-- Multiplication of two homogeneous divided monomials, with coefficient
`Nat.choose (i + j) i`. -/
def monomialMul {m n : ℕ} (i : {i : ℕ // i * d ≤ m}) (x : A.piece (m - i * d))
    (j : {j : ℕ // j * d ≤ n}) (y : A.piece (n - j * d)) : Piece A d (m + n) :=
  DFinsupp.single (addIndex d i j)
    (Nat.choose (i + j) i •
      Implementation.coefficientMul A d m n i j i.property j.property x y)

/-- Explicit heterogeneous convolution on the even-variable divided-monomial pieces. -/
def pieceMul {m n : ℕ} (x : Piece A d m) (y : Piece A d n) : Piece A d (m + n) :=
  Implementation.sum x fun i xi ↦
    Implementation.sum y fun j yj ↦ monomialMul A d i xi j yj

theorem monomialMul_zero_right {m n : ℕ}
    (i : {i : ℕ // i * d ≤ m}) (x : A.piece (m - i * d))
    (j : {j : ℕ // j * d ≤ n}) : monomialMul A d i x j 0 = 0 := by
  unfold monomialMul
  rw [Implementation.coefficientMul_zero_right]
  rw [smul_zero]
  exact DFinsupp.single_zero _

theorem monomialMul_zero_left {m n : ℕ}
    (i : {i : ℕ // i * d ≤ m})
    (j : {j : ℕ // j * d ≤ n}) (y : A.piece (n - j * d)) :
    monomialMul A d i 0 j y = 0 := by
  unfold monomialMul
  rw [Implementation.coefficientMul_zero_left]
  rw [smul_zero]
  exact DFinsupp.single_zero _

theorem monomialMul_add_right {m n : ℕ}
    (i : {i : ℕ // i * d ≤ m}) (x : A.piece (m - i * d))
    (j : {j : ℕ // j * d ≤ n}) (y z : A.piece (n - j * d)) :
    monomialMul A d i x j (y + z) = monomialMul A d i x j y + monomialMul A d i x j z := by
  unfold monomialMul
  rw [Implementation.coefficientMul_add_right]
  rw [smul_add]
  exact DFinsupp.single_add _ _ _

theorem monomialMul_add_left {m n : ℕ}
    (i : {i : ℕ // i * d ≤ m}) (x y : A.piece (m - i * d))
    (j : {j : ℕ // j * d ≤ n}) (z : A.piece (n - j * d)) :
    monomialMul A d i (x + y) j z = monomialMul A d i x j z + monomialMul A d i y j z := by
  unfold monomialMul
  rw [Implementation.coefficientMul_add_left]
  rw [smul_add]
  exact DFinsupp.single_add _ _ _

/-- Multiplication of two one-term even-variable representatives is `monomialMul`. -/
@[simp]
theorem single_mul_single {m n : ℕ} (i : {i : ℕ // i * d ≤ m})
    (x : A.piece (m - i * d)) (j : {j : ℕ // j * d ≤ n})
    (y : A.piece (n - j * d)) :
    pieceMul A d (DFinsupp.single i x) (DFinsupp.single j y) =
      monomialMul A d i x j y := by
  unfold pieceMul
  rw [Implementation.sum_single_index]
  · change Implementation.sum (DFinsupp.single j y) (fun j yj ↦ monomialMul A d i x j yj) =
      monomialMul A d i x j y
    exact Implementation.sum_single_index
      (β := fun j : {j : ℕ // j * d ≤ n} ↦ A.piece (n - (j : ℕ) * d))
      (M := Piece A d (m + n)) j y (fun j yj ↦ monomialMul A d i x j yj)
      (monomialMul_zero_right A d i x j)
  · change Implementation.sum (DFinsupp.single j y) (fun j yj ↦ monomialMul A d i 0 j yj) = 0
    simp only [monomialMul_zero_left, Implementation.sum_zero]

/-- The homogeneous unit of the even-variable divided-monomial model. -/
def pieceOne : Piece A d 0 :=
  DFinsupp.single (zeroIndex d 0)
    (cast (congrArg A.piece <|
      (Nat.sub_zero 0).symm.trans <|
        congrArg (fun q ↦ 0 - q) (Nat.zero_mul d).symm) <|
      (GradedMonoid.GOne.one : A.piece 0))

/-- Even-variable coefficient pieces carry their explicit heterogeneous multiplication. -/
noncomputable instance pieceGMul : GradedMonoid.GMul (Piece A d) where
  mul := pieceMul A d

/-- Even-variable coefficient pieces carry their explicit homogeneous unit. -/
noncomputable instance pieceGOne : GradedMonoid.GOne (Piece A d) where
  one := pieceOne A d

/-- The even-variable coefficient unit is a left identity. -/
theorem one_mul (x : GradedMonoid (Piece A d)) : 1 * x = x := sorry

/-- The even-variable coefficient unit is a right identity. -/
theorem mul_one (x : GradedMonoid (Piece A d)) : x * 1 = x := sorry

/-- Explicit even-variable coefficient multiplication is associative. -/
theorem mul_assoc (x y z : GradedMonoid (Piece A d)) : x * y * z = x * (y * z) := sorry

/-- Even-variable coefficient pieces form a graded monoid. -/
noncomputable instance pieceGMonoid : GradedMonoid.GMonoid (Piece A d) where
  one_mul := one_mul A d
  mul_one := mul_one A d
  mul_assoc := mul_assoc A d

/-- Multiplication by a zero even-variable coefficient vanishes on the right. -/
theorem mul_zero {m n : ℕ} (x : Piece A d m) :
    GradedMonoid.GMul.mul x (0 : Piece A d n) = 0 := by
  change pieceMul A d x 0 = 0
  simp only [pieceMul, Implementation.sum_zero_index, Implementation.sum_zero]

/-- Multiplication by a zero even-variable coefficient vanishes on the left. -/
theorem zero_mul {m n : ℕ} (y : Piece A d n) :
    GradedMonoid.GMul.mul (0 : Piece A d m) y = 0 := by
  change pieceMul A d 0 y = 0
  simp only [pieceMul, Implementation.sum_zero_index]

/-- Even-variable coefficient multiplication distributes over addition on the right. -/
theorem mul_add {m n : ℕ} (x : Piece A d m) (y z : Piece A d n) :
    GradedMonoid.GMul.mul x (y + z) =
      GradedMonoid.GMul.mul x y + GradedMonoid.GMul.mul x z := by
  change pieceMul A d x (y + z) = pieceMul A d x y + pieceMul A d x z
  unfold pieceMul
  have hsum : ∀ (i : {i : ℕ // i * d ≤ m}) (xi : A.piece (m - (i : ℕ) * d)),
      Implementation.sum (y + z) (fun j yj ↦ monomialMul A d i xi j yj) =
        Implementation.sum y (fun j yj ↦ monomialMul A d i xi j yj) +
          Implementation.sum z (fun j yj ↦ monomialMul A d i xi j yj) := by
    intro i xi
    exact Implementation.sum_add_index y z _ (monomialMul_zero_right A d i xi)
      (fun j a b ↦ monomialMul_add_right A d i xi j a b)
  simp only [hsum, Implementation.sum_add]

/-- Even-variable coefficient multiplication distributes over addition on the left. -/
theorem add_mul {m n : ℕ} (x y : Piece A d m) (z : Piece A d n) :
    GradedMonoid.GMul.mul (x + y) z =
      GradedMonoid.GMul.mul x z + GradedMonoid.GMul.mul y z := by
  change pieceMul A d (x + y) z = pieceMul A d x z + pieceMul A d y z
  unfold pieceMul
  apply Implementation.sum_add_index
  · change ∀ i, Implementation.sum z (fun j yj ↦ monomialMul A d i 0 j yj) = 0
    intro i
    simp only [monomialMul_zero_left, Implementation.sum_zero]
  · change ∀ i a b, Implementation.sum z (fun j yj ↦ monomialMul A d i (a + b) j yj) =
      Implementation.sum z (fun j yj ↦ monomialMul A d i a j yj) +
        Implementation.sum z (fun j yj ↦ monomialMul A d i b j yj)
    intro i a b
    simp only [monomialMul_add_left, Implementation.sum_add]

/-- Even-variable coefficient pieces form a graded nonunital nonassociative semiring. -/
noncomputable instance pieceGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring (Piece A d) where
  mul_zero := mul_zero A d
  zero_mul := zero_mul A d
  mul_add := mul_add A d
  add_mul := add_mul A d

/-- The natural-number cast into degree zero of the even-variable model. -/
def natCast (n : ℕ) : Piece A d 0 := n • pieceOne A d

/-- The even-variable natural-number cast sends zero to zero. -/
theorem natCast_zero : natCast A d 0 = 0 := by
  simp [natCast]

/-- The even-variable natural-number cast preserves successors. -/
theorem natCast_succ (n : ℕ) :
    natCast A d (n + 1) = natCast A d n + pieceOne A d := by
  simp [natCast, add_smul]

/-- Even-variable coefficient pieces form a graded semiring. -/
noncomputable instance pieceGSemiring : DirectSum.GSemiring (Piece A d) where
  natCast := natCast A d
  natCast_zero := natCast_zero A d
  natCast_succ := natCast_succ A d

/-- The structural scalar map into degree zero of the even-variable model. -/
def algebraMap : R →+ Piece A d 0 :=
  (LinearMap.toSpanSingleton R (Piece A d 0) (pieceOne A d)).toAddMonoidHom

/-- The even-variable structural scalar map preserves one. -/
theorem algebraMap_one : algebraMap A d 1 = GradedMonoid.GOne.one := by
  change (1 : R) • pieceOne A d = pieceOne A d
  exact one_smul R _

/-- The even-variable structural scalar map preserves multiplication. -/
theorem algebraMap_mul (r s : R) :
    GradedMonoid.mk 0 (algebraMap A d (r * s)) =
      GradedMonoid.mk 0 (GradedMonoid.GMul.mul (algebraMap A d r) (algebraMap A d s)) := sorry

/-- Scalars commute with every homogeneous even-variable coefficient. -/
theorem algebraMap_commutes (r : R) (x : GradedMonoid (Piece A d)) :
    GradedMonoid.mk 0 (algebraMap A d r) * x =
      x * GradedMonoid.mk 0 (algebraMap A d r) := sorry

/-- Scalar multiplication agrees with multiplication by the degree-zero scalar image. -/
theorem algebraMap_smul (r : R) (x : GradedMonoid (Piece A d)) :
    r • x = GradedMonoid.mk 0 (algebraMap A d r) * x := sorry

/-- Even-variable coefficient pieces inherit their graded `R`-algebra structure. -/
noncomputable instance pieceGAlgebra : DirectSum.GAlgebra R (Piece A d) where
  toFun := algebraMap A d
  map_one := algebraMap_one A d
  map_mul := algebraMap_mul A d
  commutes := algebraMap_commutes A d
  smul_def := algebraMap_smul A d

/-- Even-degree adjoining multiplication obeys the Koszul commutativity rule. -/
theorem mul_comm (hd : Even d) (m n : ℕ) (x : Piece A d m) (y : Piece A d n) :
    GradedMonoid.GMul.mul x y =
      cast (congrArg (Piece A d) (Nat.add_comm n m))
        (((-1 : R) ^ (m * n)) • GradedMonoid.GMul.mul y x) := sorry

/-- Odd homogeneous elements square to zero after adjoining an even variable. -/
theorem sq_eq_zero_of_odd (hd : Even d) {m : ℕ} (hm : Odd m) (x : Piece A d m) :
    GradedMonoid.GMul.mul x x = 0 := sorry

/-- The strictly graded-commutative law selected by an evenness proof for the adjoined degree. -/
theorem pieceIsStrictlyCommutative (hd : Even d) :
    DirectSum.Graded.IsStrictlyCommutative R (Piece A d) := by
  exact {
    mul_comm := mul_comm A d hd
    sq_eq_zero_of_odd := sq_eq_zero_of_odd A d hd }

/-- Example 23.6.3 (Adjoining even variable) (Tag 09PI): the reusable bundled nonnegative
graded algebra obtained by adjoining a divided-power variable of even degree `d`.  The textbook's
positive-degree construction is its specialization under `0 < d`. -/
@[stacks 09PI "bundled even-variable algebra"]
def algebra (hd : Even d) : NonnegGradedAlgebra.{u, v} R where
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

/-- Constant coefficients preserve the graded unit. -/
theorem baseMap_one : baseMap A d 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one := by
  rfl

/-- Constant coefficients preserve homogeneous multiplication. -/
theorem baseMap_mul (m n : ℕ) (x : A.piece m) (y : A.piece n) :
    baseMap A d (m + n) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (baseMap A d m x) (baseMap A d n y) := sorry

/-- The canonical graded-algebra inclusion into an even-variable extension. -/
def inclusion (hd : Even d) : A ⟶ algebra A d hd where
  map := baseMap A d
  map_one := baseMap_one A d
  map_mul := baseMap_mul A d

/-- The homogeneous coefficient vector representing the `i`th divided monomial in the adjoined
even variable. -/
def dividedMonomial (i : ℕ) : Piece A d (i * d) :=
  DFinsupp.single ⟨i, le_refl (i * d)⟩
    (cast (congrArg A.piece (Nat.sub_self (i * d)).symm)
      (GradedMonoid.GOne.one : A.piece 0))

/-- The zeroth divided monomial is the graded unit. -/
@[simp]
theorem dividedMonomial_zero :
    dividedMonomial A d 0 =
      cast (congrArg (Piece A d) (Nat.zero_mul d).symm) GradedMonoid.GOne.one := by
  change dividedMonomial A d 0 =
    cast (congrArg (Piece A d) (Nat.zero_mul d).symm) (pieceOne A d)
  unfold dividedMonomial pieceOne
  rw [Implementation.cast_single A (fun i : ℕ ↦ i * d) (Nat.zero_mul d).symm]
  unfold zeroIndex
  apply congrArg (DFinsupp.single
    (β := fun i : {i : ℕ // i * d ≤ 0 * d} ↦ A.piece (0 * d - i * d))
    ⟨0, le_refl (0 * d)⟩)
  exact (Implementation.cast_comp _ _ _ _).symm

/-- Source divided monomials multiply with the canonical binomial coefficient. -/
theorem dividedMonomial_mul (i j : ℕ) :
    cast (congrArg (Piece A d) (Nat.add_mul i j d).symm)
        (GradedMonoid.GMul.mul (dividedMonomial A d i) (dividedMonomial A d j)) =
      Nat.choose (i + j) i • dividedMonomial A d (i + j) := sorry

/-- The homogeneous coefficient vector representing the adjoined even variable. -/
def generator : Piece A d d :=
  cast (congrArg (Piece A d) (Nat.one_mul d)) (dividedMonomial A d 1)

/-- The first divided monomial is the adjoined even generator. -/
@[simp]
theorem dividedMonomial_one :
    cast (congrArg (Piece A d) (Nat.one_mul d)) (dividedMonomial A d 1) =
      generator A d := by
  rfl

/-- The canonical inclusion is the constant-coefficient formula in every degree. -/
@[simp]
theorem inclusion_apply (hd : Even d) (m : ℕ) (x : A.piece m) :
    (inclusion A d hd).map m x = baseCoeff A d m x := by
  rfl

/-- Maps out of an even-variable extension are determined by their restriction to the base and
their values on all divided monomials. -/
theorem hom_ext (hd : Even d) {B : NonnegGradedAlgebra.{u, v} R}
    (f g : algebra A d hd ⟶ B) (hbase : inclusion A d hd ≫ f = inclusion A d hd ≫ g)
    (hmonomial : ∀ i, f.map (i * d) (dividedMonomial A d i) =
      g.map (i * d) (dividedMonomial A d i)) : f = g := sorry

end Even

end NonnegGradedAlgebra.Adjoin
