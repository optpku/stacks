module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers.Odd
import all ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers.Odd

/-! # The core divided-power structure for an even-degree adjoined variable -/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

namespace Even

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- Reindex one homogeneous coefficient of an even-degree even-variable piece by its divided
monomial exponent. -/
def evenCoeffTerm (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) (x : A.piece (2 * k - i * d)) : Coeffs A :=
  Finsupp.single i <| A.evenHom ((2 * k - i * d) / 2) <|
    cast (congrArg A.piece <| (Nat.two_mul_div_two_of_even <|
      (Nat.even_sub i.property).mpr <|
        Iff.intro (fun _ ↦ hd.mul_left i) (fun _ ↦ even_two_mul k)).symm) x

private theorem evenCoeffTerm_zero (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) :
    evenCoeffTerm A d hd k i 0 = 0 := by
  have hdeg : 2 * k - i * d = 2 * ((2 * k - i * d) / 2) :=
    (Nat.two_mul_div_two_of_even <| (Nat.even_sub i.property).mpr
      ⟨fun _ ↦ hd.mul_left i, fun _ ↦ even_two_mul k⟩).symm
  simp [evenCoeffTerm, castPiece_zero A hdeg, Finsupp.single_zero]

private theorem evenCoeffTerm_add (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) (x y : A.piece (2 * k - i * d)) :
    evenCoeffTerm A d hd k i (x + y) =
      evenCoeffTerm A d hd k i x + evenCoeffTerm A d hd k i y := by
  have hdeg : 2 * k - i * d = 2 * ((2 * k - i * d) / 2) :=
    (Nat.two_mul_div_two_of_even <| (Nat.even_sub i.property).mpr
      ⟨fun _ ↦ hd.mul_left i, fun _ ↦ even_two_mul k⟩).symm
  simp [evenCoeffTerm, castPiece_add A hdeg, Finsupp.single_add]

private theorem evenCoeffTerm_smul (hd : Even d) (k : ℕ)
    (i : {i : ℕ // i * d ≤ 2 * k}) (r : R) (x : A.piece (2 * k - i * d)) :
    evenCoeffTerm A d hd k i (r • x) = r • evenCoeffTerm A d hd k i x := by
  have hdeg : 2 * k - i * d = 2 * ((2 * k - i * d) / 2) :=
    (Nat.two_mul_div_two_of_even <| (Nat.even_sub i.property).mpr
      ⟨fun _ ↦ hd.mul_left i, fun _ ↦ even_two_mul k⟩).symm
  simp [evenCoeffTerm, castPiece_smul A hdeg, Finsupp.single_smul]

/-- Reindex an even element of the even-variable extension into divided-monomial coefficients. -/
def evenToCoeffsFun (hd : Even d) (z : (algebra A d hd).evenPart) : Coeffs A :=
  Implementation.sum z fun k x ↦
    Implementation.sum x fun i xi ↦ evenCoeffTerm A d hd k i xi

/-- Reindexing even even-variable coefficients preserves addition. -/
theorem evenToCoeffsFun_add (hd : Even d) (x y : (algebra A d hd).evenPart) :
    evenToCoeffsFun A d hd (x + y) = evenToCoeffsFun A d hd x + evenToCoeffsFun A d hd y := by
  unfold evenToCoeffsFun
  apply sum_add_of_add
  · intro k
    rfl
  · intro k x y
    exact sum_add_of_add (evenCoeffTerm A d hd k)
      (evenCoeffTerm_zero A d hd k) (evenCoeffTerm_add A d hd k) x y

/-- Reindexing even even-variable coefficients preserves scalar multiplication. -/
theorem evenToCoeffsFun_smul (hd : Even d) (r : R) (x : (algebra A d hd).evenPart) :
    evenToCoeffsFun A d hd (r • x) = r • evenToCoeffsFun A d hd x := by
  unfold evenToCoeffsFun
  apply sum_smul_of_linear
  · intro k
    rfl
  · intro k r x
    exact sum_smul_of_linear (evenCoeffTerm A d hd k)
      (evenCoeffTerm_zero A d hd k) (evenCoeffTerm_smul A d hd k) r x

/-- The linear coefficient reindexing from the even part of an even-variable extension. -/
def evenToCoeffs (hd : Even d) : (algebra A d hd).evenPart →ₗ[R] Coeffs A where
  toFun := evenToCoeffsFun A d hd
  map_add' := evenToCoeffsFun_add A d hd
  map_smul' := evenToCoeffsFun_smul A d hd

/-- Insert an even homogeneous base coefficient at a specified divided-monomial exponent. -/
def evenCoeffFun (i j : ℕ) (x : A.piece (2 * j)) : Piece A d (2 * j + i * d) :=
  DFinsupp.single ⟨i, Nat.le_add_left (i * d) (2 * j)⟩
    (cast (congrArg A.piece (Nat.add_sub_cancel_right (2 * j) (i * d)).symm) x)

/-- Insertion at a fixed divided-monomial exponent preserves addition. -/
theorem evenCoeffFun_add (i j : ℕ) (x y : A.piece (2 * j)) :
    evenCoeffFun A d i j (x + y) = evenCoeffFun A d i j x + evenCoeffFun A d i j y := by
  simp [evenCoeffFun, castPiece_add, DFinsupp.single_add]

/-- Insertion at a fixed divided-monomial exponent preserves scalar multiplication. -/
theorem evenCoeffFun_smul (i j : ℕ) (r : R) (x : A.piece (2 * j)) :
    evenCoeffFun A d i j (r • x) = r • evenCoeffFun A d i j x := by
  simp [evenCoeffFun, castPiece_smul, DFinsupp.single_smul]

/-- The linear insertion at a fixed divided-monomial exponent. -/
def evenCoeffMap (i j : ℕ) : A.piece (2 * j) →ₗ[R] Piece A d (2 * j + i * d) where
  toFun := evenCoeffFun A d i j
  map_add' := evenCoeffFun_add A d i j
  map_smul' := evenCoeffFun_smul A d i j

/-- Insert one even homogeneous coefficient into the even part of the extension. -/
def evenCoeffHom (hd : Even d) (i j : ℕ) :
    A.piece (2 * j) →ₗ[R] (algebra A d hd).evenPart :=
  ((algebra A d hd).evenHom ((2 * j + i * d) / 2)).comp <|
    ((algebra A d hd).pieceCast <|
      (Nat.two_mul_div_two_of_even ((even_two_mul j).add (hd.mul_left i))).symm).comp <|
        evenCoeffMap A d i j

/-- Insert a full even base coefficient at one divided-monomial exponent. -/
def evenFamilyHom (hd : Even d) (i : ℕ) :
    A.evenPart →ₗ[R] (algebra A d hd).evenPart :=
  DirectSum.toModule R ℕ (algebra A d hd).evenPart fun j ↦ evenCoeffHom A d hd i j

/-- Insert all divided-monomial coefficient families into the even part of the extension. -/
def evenOfCoeffsFun (hd : Even d) (x : Coeffs A) : (algebra A d hd).evenPart :=
  x.sum fun i xi ↦ evenFamilyHom A d hd i xi

/-- Inserting even-variable coefficient families preserves addition. -/
theorem evenOfCoeffsFun_add (hd : Even d) (x y : Coeffs A) :
    evenOfCoeffsFun A d hd (x + y) = evenOfCoeffsFun A d hd x + evenOfCoeffsFun A d hd y := by
  exact (Finsupp.lsum R (evenFamilyHom A d hd)).map_add x y

/-- Inserting even-variable coefficient families preserves scalar multiplication. -/
theorem evenOfCoeffsFun_smul (hd : Even d) (r : R) (x : Coeffs A) :
    evenOfCoeffsFun A d hd (r • x) = r • evenOfCoeffsFun A d hd x := by
  exact (Finsupp.lsum R (evenFamilyHom A d hd)).map_smul r x

/-- The linear insertion of divided-monomial coefficient families. -/
def evenOfCoeffs (hd : Even d) : Coeffs A →ₗ[R] (algebra A d hd).evenPart where
  toFun := evenOfCoeffsFun A d hd
  map_add' := evenOfCoeffsFun_add A d hd
  map_smul' := evenOfCoeffsFun_smul A d hd

/-- The explicit divided-monomial reindexings of the even part are mutually inverse. -/
theorem evenOfCoeffs_evenToCoeffs (hd : Even d) (x : (algebra A d hd).evenPart) :
    evenOfCoeffs A d hd (evenToCoeffs A d hd x) = x := sorry

/-- Reindexing after inserting divided-monomial coefficients is the identity. -/
theorem evenToCoeffs_evenOfCoeffs (hd : Even d) (x : Coeffs A) :
    evenToCoeffs A d hd (evenOfCoeffs A d hd x) = x := sorry

/-- The even part of an even-variable extension is the finitely supported family of its
divided-monomial coefficients. -/
@[stacks 09PI "even-variable even-part reindexing"]
def evenReindex (hd : Even d) : (algebra A d hd).evenPart ≃ₗ[R] Coeffs A where
  toLinearMap := evenToCoeffs A d hd
  invFun := evenOfCoeffs A d hd
  left_inv := evenOfCoeffs_evenToCoeffs A d hd
  right_inv := evenToCoeffs_evenOfCoeffs A d hd

/-- The linear map forgetting positivity in the even-variable coefficient model. -/
def positiveCoeffsToCoeffs : PositiveCoeffs A →ₗ[R] Coeffs A where
  toFun := PositiveCoeffs.toCoeffs A
  map_add' := PositiveCoeffs.toCoeffs_add A
  map_smul' := PositiveCoeffs.toCoeffs_smul A

/-- Project a full divided-monomial coefficient family onto the positive-even model. -/
def coeffsToPositiveFun (x : Coeffs A) : PositiveCoeffs A :=
  (A.evenToEvenPositive (x 0),
    Finsupp.comapDomain posEmbedding x posEmbedding.injective.injOn)

/-- Projection to positive even-variable coefficients preserves addition. -/
theorem coeffsToPositiveFun_add (x y : Coeffs A) :
    coeffsToPositiveFun A (x + y) = coeffsToPositiveFun A x + coeffsToPositiveFun A y := by
  apply Prod.ext
  · change A.evenToEvenPositive ((x + y) 0) = _
    simp [coeffsToPositiveFun]
  · change Finsupp.comapDomain posEmbedding (x + y) posEmbedding.injective.injOn = _
    exact Finsupp.comapDomain_add_of_injective posEmbedding.injective x y

/-- Projection to positive even-variable coefficients preserves scalar multiplication. -/
theorem coeffsToPositiveFun_smul (r : R) (x : Coeffs A) :
    coeffsToPositiveFun A (r • x) = r • coeffsToPositiveFun A x := by
  apply Prod.ext
  · change A.evenToEvenPositive ((r • x) 0) = _
    simp [coeffsToPositiveFun]
  · apply Finsupp.ext
    intro i
    simp [coeffsToPositiveFun]

/-- The linear projection from full to positive even-variable coefficients. -/
def coeffsToPositive : Coeffs A →ₗ[R] PositiveCoeffs A where
  toFun := coeffsToPositiveFun A
  map_add' := coeffsToPositiveFun_add A
  map_smul' := coeffsToPositiveFun_smul A

/-- The explicit forward reindexing on the positive-even part of an even-variable extension. -/
def positiveToCoeffs (hd : Even d) :
    (algebra A d hd).evenPositivePart →ₗ[R] PositiveCoeffs A :=
  (coeffsToPositive A).comp <| (evenToCoeffs A d hd).comp (algebra A d hd).evenPositiveToEven

/-- The explicit inverse reindexing on positive even-variable coefficients. -/
def positiveOfCoeffs (hd : Even d) :
    PositiveCoeffs A →ₗ[R] (algebra A d hd).evenPositivePart :=
  (algebra A d hd).evenToEvenPositive.comp <|
    (evenOfCoeffs A d hd).comp (positiveCoeffsToCoeffs A)

/-- The positive-even divided-monomial coefficient reindexings are mutually inverse when the
adjoined even degree is positive. -/
theorem positiveOfCoeffs_positiveToCoeffs (hd : Even d) (hpos : 0 < d)
    (x : (algebra A d hd).evenPositivePart) :
    positiveOfCoeffs A d hd (positiveToCoeffs A d hd x) = x := sorry

/-- Reindexing after inserting positive divided-monomial coefficients is the identity. -/
theorem positiveToCoeffs_positiveOfCoeffs (hd : Even d) (hpos : 0 < d)
    (x : PositiveCoeffs A) :
    positiveToCoeffs A d hd (positiveOfCoeffs A d hd x) = x := sorry

/-- For positive even degree, the positive-even part of an even-variable extension is its
positive divided-monomial coefficient model. -/
@[stacks 09PI "even-variable positive-even reindexing"]
def positiveReindex (hd : Even d) (hpos : 0 < d) :
    (algebra A d hd).evenPositivePart ≃ₗ[R] PositiveCoeffs A where
  toLinearMap := positiveToCoeffs A d hd
  invFun := positiveOfCoeffs A d hd
  left_inv := positiveOfCoeffs_positiveToCoeffs A d hd hpos
  right_inv := positiveToCoeffs_positiveOfCoeffs A d hd hpos

/-- The transported total divided-power family on the positive even-variable extension. -/
def extensionGamma (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (n : ℕ)
    (x : (algebra A d hd).evenPositivePart) : (algebra A d hd).evenPart :=
  evenOfCoeffs A d hd <| gamma A gammaA n (positiveToCoeffs A d hd x)

/-- The transported positive-index divided powers on the positive even-variable extension. -/
def extensionGammaPos (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (n : ℕ+)
    (x : (algebra A d hd).evenPositivePart) : (algebra A d hd).evenPositivePart :=
  positiveOfCoeffs A d hd <|
    coeffsToPositive A (gamma A gammaA n (positiveToCoeffs A d hd x))

/-- In coefficient coordinates, the transported even-variable operation is the explicit
coefficient formula. -/
@[simp]
theorem evenToCoeffs_extensionGamma
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Even d)
    (n : ℕ) (x : (algebra A d hd).evenPositivePart) :
    evenToCoeffs A d hd (extensionGamma A d gammaA hd n x) =
      gamma A gammaA n (positiveToCoeffs A d hd x) := by
  exact evenToCoeffs_evenOfCoeffs A d hd _

/-- Positive coefficient coordinates expose the positive-index even-variable formula. -/
@[simp]
theorem positiveToCoeffs_extensionGammaPos
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Even d) (hpos : 0 < d)
    (n : ℕ+) (x : (algebra A d hd).evenPositivePart) :
    positiveToCoeffs A d hd (extensionGammaPos A d gammaA hd n x) =
      coeffsToPositive A (gamma A gammaA n (positiveToCoeffs A d hd x)) := by
  exact positiveToCoeffs_positiveOfCoeffs A d hd hpos _

/-- The transported total and positive-index even-variable operations agree after inclusion. -/
theorem extensionGamma_eq_extensionGammaPos
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Even d) (hpos : 0 < d)
    (n : ℕ+) (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n x =
      (algebra A d hd).evenPositiveToEven (extensionGammaPos A d gammaA hd n x) := sorry

/-- Transported even-variable divided powers have the expected homogeneous degree. -/
theorem extensionGamma_degree (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n q : ℕ)
    (x : (algebra A d hd).piece (2 * (q + 1))) :
    ∃ y : (algebra A d hd).piece (2 * (n * (q + 1))),
      extensionGamma A d gammaA hd n ((algebra A d hd).evenPositiveHom q x) =
        (algebra A d hd).evenHom (n * (q + 1)) y := sorry

/-- The first transported even-variable divided power is positive-even inclusion. -/
theorem extensionGamma_one (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd 1 x = (algebra A d hd).evenPositiveToEven x := sorry

/-- The zeroth transported even-variable divided power is the graded unit. -/
theorem extensionGamma_zero (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd 0 x = (algebra A d hd).oneEven := sorry

/-- Transported even-variable divided powers obey the binomial multiplication law. -/
theorem extensionGamma_mul (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n m : ℕ)
    (x : (algebra A d hd).evenPositivePart) :
    (algebra A d hd).evenMul (extensionGamma A d gammaA hd n x)
        (extensionGamma A d gammaA hd m x) =
      Nat.choose (n + m) n • extensionGamma A d gammaA hd (n + m) x := sorry

/-- Transported even-variable divided powers are compatible with even multiplication. -/
theorem extensionGamma_evenMul (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n : ℕ) (x : (algebra A d hd).evenPart)
    (y : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n ((algebra A d hd).evenMulPositive x y) =
      (algebra A d hd).evenMul ((algebra A d hd).evenPow x n)
        (extensionGamma A d gammaA hd n y) := sorry

/-- Higher transported even-variable divided powers vanish on products of odd homogeneous terms. -/
theorem extensionGamma_oddMul (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) {n : ℕ} (hn : 1 < n) (i j : ℕ)
    (x : (algebra A d hd).piece (2 * i + 1))
    (y : (algebra A d hd).piece (2 * j + 1)) :
    extensionGamma A d gammaA hd n ((algebra A d hd).oddMulTerm i j x y) = 0 := sorry

/-- Transported even-variable divided powers send sums to antidiagonal convolution. -/
theorem extensionGamma_add (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n : ℕ)
    (x y : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n (x + y) =
      (Finset.antidiagonal n).sum fun ij ↦
        (algebra A d hd).evenMul (extensionGamma A d gammaA hd ij.1 x)
          (extensionGamma A d gammaA hd ij.2 y) := sorry

/-- Iterated transported even-variable divided powers use `Nat.uniformBell`. -/
theorem extensionGamma_comp (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n : ℕ) (m : ℕ+)
    (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n (extensionGammaPos A d gammaA hd m x) =
      Nat.uniformBell n m • extensionGamma A d gammaA hd (n * (m : ℕ)) x := sorry

/-- Example 23.6.3 (Adjoining even variable) (Tag 09PI): the canonical divided powers on the
bundled algebra obtained by adjoining one variable of positive even degree. -/
@[stacks 09PI "canonical even-variable divided powers"]
def dividedPowers (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) :
    NonnegGradedAlgebra.DividedPowers (algebra A d hd) where
  gamma := extensionGamma A d gammaA hd
  gammaPos := extensionGammaPos A d gammaA hd
  gamma_eq_gammaPos := extensionGamma_eq_extensionGammaPos A d gammaA hd hpos
  gamma_degree := extensionGamma_degree A d gammaA hd hpos
  gamma_one := extensionGamma_one A d gammaA hd hpos
  gamma_zero := extensionGamma_zero A d gammaA hd hpos
  gamma_mul := extensionGamma_mul A d gammaA hd hpos
  gamma_evenMul := extensionGamma_evenMul A d gammaA hd hpos
  gamma_oddMul := extensionGamma_oddMul A d gammaA hd hpos
  gamma_add := extensionGamma_add A d gammaA hd hpos
  gamma_comp := extensionGamma_comp A d gammaA hd hpos

/-- Evaluation of the canonical even-variable divided powers is the transported explicit formula. -/
@[simp]
theorem dividedPowers_apply (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n : ℕ)
    (x : (algebra A d hd).evenPositivePart) :
    dividedPowers A d gammaA hd hpos n x = extensionGamma A d gammaA hd n x := by
  rfl

/-- The positive component of the canonical even-variable divided powers is explicit. -/
@[simp]
theorem dividedPowers_gammaPos (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) (n : ℕ+)
    (x : (algebra A d hd).evenPositivePart) :
    (dividedPowers A d gammaA hd hpos).gammaPos n x = extensionGammaPos A d gammaA hd n x := by
  rfl

/-- The coefficient coordinates of a candidate divided-power operation on the even-variable
extension. -/
def gammaCoords (hd : Even d) (delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd))
    (n : ℕ) (z : PositiveCoeffs A) : Coeffs A :=
  evenToCoeffs A d hd (delta n (positiveOfCoeffs A d hd z))

/-- A divided-power structure on the positive even-variable extension is canonical when its
coordinates satisfy the coefficient-distribution formula, its divided monomials have the
expected divided powers, and its restriction to the base is `gammaA`. -/
structure IsCanonical (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d)
    (delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd)) : Prop where
  /-- The coefficient family is the antidiagonal convolution of the constant divided powers and
  the positive-tail exponent-distribution formula. -/
  coefficients (n : ℕ) (z : PositiveCoeffs A) :
    gammaCoords A d hd delta n z =
      (Finset.antidiagonal n).sum fun ab ↦
        mul A (monomial A 0 (gammaA ab.1 z.constant)) (tailGamma A ab.2 z.tail)
  /-- Divided powers of `T ^ (i)` satisfy
  `gamma n (T ^ (i)) = Nat.uniformBell n i • T ^ (n * i)`. -/
  tPower (n : ℕ) (i : ℕ+) :
    gammaCoords A d hd delta n (Even.tPower A i) =
      Nat.uniformBell n (i : ℕ) • monomial A (n * (i : ℕ)) A.oneEven
  /-- The candidate divided powers restrict to the prescribed divided powers on the base. -/
  base (n : ℕ) (x : A.evenPositivePart) :
    delta n ((inclusion A d hd).evenPositiveMap x) =
      (inclusion A d hd).evenMap (gammaA n x)

/-- The explicit positive even-variable divided powers satisfy the coefficient-distribution,
divided-monomial, and base-restriction specifications. -/
theorem dividedPowers_isCanonical (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) :
    IsCanonical A d gammaA hd (dividedPowers A d gammaA hd hpos) := sorry

/-- Any positive even-variable divided-power structure satisfying the canonical coordinate
specification is the explicit transported structure. -/
theorem IsCanonical.eq_dividedPowers (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d)
    {delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd)}
    (hdelta : IsCanonical A d gammaA hd delta) :
    delta = dividedPowers A d gammaA hd hpos := by
  apply NonnegGradedAlgebra.DividedPowers.ext
  intro n x
  apply (evenReindex A d hd).injective
  have h := hdelta.coefficients n (positiveToCoeffs A d hd x)
  dsimp only [gammaCoords] at h
  rw [positiveOfCoeffs_positiveToCoeffs A d hd hpos] at h
  exact h.trans (evenToCoeffs_extensionGamma A d gammaA hd n x).symm

/-- The uniqueness clause of Example 23.6.3 (Adjoining even variable) (Tag 09PI): the explicit
transported divided powers are the unique canonical structure on the bundled extension. -/
@[stacks 09PI "unique canonical even-variable divided powers"]
theorem existsUnique_dividedPowers
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Even d) (hpos : 0 < d) :
    ∃! delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd),
      IsCanonical A d gammaA hd delta := by
  refine ⟨dividedPowers A d gammaA hd hpos, dividedPowers_isCanonical A d gammaA hd hpos, ?_⟩
  intro delta hdelta
  exact hdelta.eq_dividedPowers A d gammaA hd hpos

/-- The positive even-variable extension bundled as a divided-power graded algebra. -/
@[stacks 09PI "bundled even-variable divided-power algebra"]
def dpAlgebra (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (hd : Even d) (hpos : 0 < d) : DividedPowerGradedAlgebra.{u, v} R :=
  DividedPowerGradedAlgebra.of (algebra A d hd) (dividedPowers A d gammaA hd hpos)

end Even

end NonnegGradedAlgebra.Adjoin
