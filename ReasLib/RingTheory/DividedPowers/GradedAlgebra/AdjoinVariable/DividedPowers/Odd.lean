module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Bundled

/-! # Divided powers and lifts for an odd-degree adjoined variable -/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace NonnegGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]

private theorem castPiece_add (A : NonnegGradedAlgebra.{u, v} R)
    {m n : ℕ} (h : m = n) (x y : A.piece m) :
    cast (congrArg A.piece h) (x + y) =
      cast (congrArg A.piece h) x + cast (congrArg A.piece h) y := by
  cases h
  rfl

private theorem castPiece_smul (A : NonnegGradedAlgebra.{u, v} R)
    {m n : ℕ} (h : m = n) (r : R) (x : A.piece m) :
    cast (congrArg A.piece h) (r • x) = r • cast (congrArg A.piece h) x := by
  cases h
  rfl

private theorem castPiece_zero (A : NonnegGradedAlgebra.{u, v} R)
    {m n : ℕ} (h : m = n) : cast (congrArg A.piece h) 0 = 0 := by
  cases h
  rfl

private theorem sum_add_of_add {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {M : Type*} [AddCommMonoid M]
    (f : ∀ i, β i → M) (hzero : ∀ i, f i 0 = 0)
    (hadd : ∀ i x y, f i (x + y) = f i x + f i y) (x y : Π₀ i, β i) :
    Implementation.sum (x + y) f = Implementation.sum x f + Implementation.sum y f := by
  letI : DecidableEq ι := Classical.decEq ι
  letI : ∀ i (x : β i), Decidable (x ≠ 0) := fun _ x ↦ Classical.propDecidable (x ≠ 0)
  exact DFinsupp.sum_add_index hzero hadd

private theorem sum_smul_of_linear {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)]
    {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ∀ i, β i → M) (hzero : ∀ i, f i 0 = 0)
    (hsmul : ∀ i (r : R) (x : β i), f i (r • x) = r • f i x) (r : R) (x : Π₀ i, β i) :
    Implementation.sum (r • x) f = r • Implementation.sum x f := by
  letI : DecidableEq ι := Classical.decEq ι
  letI : ∀ i (x : β i), Decidable (x ≠ 0) := fun _ x ↦ Classical.propDecidable (x ≠ 0)
  unfold Implementation.sum
  change (DFinsupp.mapRange (fun _ xi ↦ r • xi) (fun _ ↦ smul_zero r) x).sum f = _
  rw [DFinsupp.sum_mapRange_index hzero, DFinsupp.smul_sum]
  congr 1
  funext i xi
  exact hsmul i r xi

namespace Odd

variable (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ)

/-- Reindex one homogeneous coefficient of an even-degree odd-variable piece into the parity
coefficient model. -/
def evenCoeffTerm (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k})
    (x : A.piece (2 * k - (i : ℕ) * d)) : Coeffs A :=
  if hi : (i : ℕ) = 0 then
    (A.evenHom k <| cast (congrArg A.piece <|
      (congrArg (fun q : ℕ ↦ 2 * k - q * d) hi).trans <|
        (congrArg (fun q : ℕ ↦ 2 * k - q) (Nat.zero_mul d)).trans <|
          Nat.sub_zero (2 * k)) x, 0)
  else
    (0, A.oddHom ((2 * k - d) / 2) <| cast (congrArg A.piece <|
      ((congrArg (fun q : Fin 2 ↦ 2 * k - (q : ℕ) * d)
        (Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
          congrArg (fun q : ℕ ↦ 2 * k - q) (Nat.one_mul d)).trans <|
        (Nat.two_mul_div_two_add_one_of_odd <|
          Nat.Even.sub_odd
            (Eq.mp (congrArg (fun q : ℕ ↦ q ≤ 2 * k) <|
              (congrArg (fun q : ℕ ↦ q * d) (congrArg Fin.val <|
                Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
                  Nat.one_mul d) i.property)
            (even_two_mul k) hd).symm) x)

private theorem oddCoeffDegree (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) (hi : (i : ℕ) ≠ 0) :
    2 * k - (i : ℕ) * d = 2 * ((2 * k - d) / 2) + 1 := by
  have hiOne : (i : ℕ) = 1 := congrArg Fin.val <|
    Fin.eq_one_of_ne_zero i.1 (fun h ↦ hi (congrArg Fin.val h))
  have hdle : d ≤ 2 * k := by simpa only [hiOne, Nat.one_mul] using i.property
  simpa only [hiOne, Nat.one_mul] using
    (Nat.two_mul_div_two_add_one_of_odd (Nat.Even.sub_odd hdle (even_two_mul k) hd)).symm

private theorem evenCoeffTerm_zero (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) :
    evenCoeffTerm A d hd k i 0 = 0 := by
  unfold evenCoeffTerm
  split_ifs with hi
  · have hdeg : 2 * k - (i : ℕ) * d = 2 * k := by simp [hi]
    simp [castPiece_zero A hdeg, map_zero]
  · simp [castPiece_zero A (oddCoeffDegree d hd k i hi), map_zero]

private theorem evenCoeffTerm_add (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) (x y : A.piece (2 * k - (i : ℕ) * d)) :
    evenCoeffTerm A d hd k i (x + y) =
      evenCoeffTerm A d hd k i x + evenCoeffTerm A d hd k i y := by
  unfold evenCoeffTerm
  split_ifs with hi
  · have hdeg : 2 * k - (i : ℕ) * d = 2 * k := by simp [hi]
    simp [castPiece_add A hdeg, map_add]
  · simp [castPiece_add A (oddCoeffDegree d hd k i hi), map_add]

private theorem evenCoeffTerm_smul (hd : Odd d) (k : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * d ≤ 2 * k}) (r : R) (x : A.piece (2 * k - (i : ℕ) * d)) :
    evenCoeffTerm A d hd k i (r • x) = r • evenCoeffTerm A d hd k i x := by
  unfold evenCoeffTerm
  split_ifs with hi
  · have hdeg : 2 * k - (i : ℕ) * d = 2 * k := by simp [hi]
    simp [castPiece_smul A hdeg, map_smul]
  · simp [castPiece_smul A (oddCoeffDegree d hd k i hi), map_smul]

/-- Reindex an even element of the odd-variable extension into its two parity coefficients. -/
def evenToCoeffsFun (hd : Odd d) (z : (algebra A d hd).evenPart) : Coeffs A :=
  Implementation.sum z fun k x ↦
    Implementation.sum x fun i xi ↦ evenCoeffTerm A d hd k i xi

/-- Reindexing even odd-variable coefficients preserves addition. -/
theorem evenToCoeffsFun_add (hd : Odd d) (x y : (algebra A d hd).evenPart) :
    evenToCoeffsFun A d hd (x + y) = evenToCoeffsFun A d hd x + evenToCoeffsFun A d hd y := by
  unfold evenToCoeffsFun
  apply sum_add_of_add
  · intro k
    rfl
  · intro k x y
    exact sum_add_of_add (evenCoeffTerm A d hd k)
      (evenCoeffTerm_zero A d hd k) (evenCoeffTerm_add A d hd k) x y

/-- Reindexing even odd-variable coefficients preserves scalar multiplication. -/
theorem evenToCoeffsFun_smul (hd : Odd d) (r : R) (x : (algebra A d hd).evenPart) :
    evenToCoeffsFun A d hd (r • x) = r • evenToCoeffsFun A d hd x := by
  unfold evenToCoeffsFun
  apply sum_smul_of_linear
  · intro k
    rfl
  · intro k r x
    exact sum_smul_of_linear (evenCoeffTerm A d hd k)
      (evenCoeffTerm_zero A d hd k) (evenCoeffTerm_smul A d hd k) r x

/-- The linear parity reindexing from the even part of an odd-variable extension. -/
def evenToCoeffs (hd : Odd d) : (algebra A d hd).evenPart →ₗ[R] Coeffs A where
  toFun := evenToCoeffsFun A d hd
  map_add' := evenToCoeffsFun_add A d hd
  map_smul' := evenToCoeffsFun_smul A d hd

/-- Insert an odd homogeneous base coefficient as the coefficient of the adjoined variable. -/
def oddCoeffFun (j : ℕ) (x : A.piece (2 * j + 1)) : Piece A d (2 * j + 1 + d) :=
  DFinsupp.single
    ⟨(1 : Fin 2),
      Eq.mp (congrArg (fun q : ℕ ↦ q ≤ 2 * j + 1 + d) (Nat.one_mul d).symm) <|
        Nat.le_add_left d (2 * j + 1)⟩
    (cast (congrArg A.piece <|
      ((Nat.add_sub_cancel_right (2 * j + 1) d).symm.trans <|
        congrArg (fun q : ℕ ↦ 2 * j + 1 + d - q) (Nat.one_mul d).symm)) x)

/-- Insertion of odd coefficients into an odd-variable extension preserves addition. -/
theorem oddCoeffFun_add (j : ℕ)
    (x y : A.piece (2 * j + 1)) :
    oddCoeffFun A d j (x + y) = oddCoeffFun A d j x + oddCoeffFun A d j y := by
  unfold oddCoeffFun
  rw [castPiece_add A (by simp)]
  exact DFinsupp.single_add _ _ _

/-- Insertion of odd coefficients into an odd-variable extension preserves scalar multiplication. -/
theorem oddCoeffFun_smul (j : ℕ) (r : R)
    (x : A.piece (2 * j + 1)) :
    oddCoeffFun A d j (r • x) = r • oddCoeffFun A d j x := by
  unfold oddCoeffFun
  rw [castPiece_smul A (by simp)]
  exact DFinsupp.single_smul _ _

/-- The linear insertion of an odd base coefficient as the variable coefficient. -/
def oddCoeffMap (j : ℕ) : A.piece (2 * j + 1) →ₗ[R] Piece A d (2 * j + 1 + d) where
  toFun := oddCoeffFun A d j
  map_add' := oddCoeffFun_add A d j
  map_smul' := oddCoeffFun_smul A d j

/-- Insert an odd homogeneous base coefficient times the adjoined variable into the even part. -/
def oddCoeffHom (hd : Odd d) (j : ℕ) :
    A.piece (2 * j + 1) →ₗ[R] (algebra A d hd).evenPart :=
  ((algebra A d hd).evenHom ((2 * j + 1 + d) / 2)).comp <|
    ((algebra A d hd).pieceCast <|
      (Nat.two_mul_div_two_of_even ((odd_two_mul_add_one j).add_odd hd)).symm).comp <|
        oddCoeffMap A d j

/-- Insert parity coefficients into the even part of an odd-variable extension. -/
def evenOfCoeffs (hd : Odd d) : Coeffs A →ₗ[R] (algebra A d hd).evenPart :=
  (DirectSum.toModule R ℕ (algebra A d hd).evenPart fun k ↦
      ((algebra A d hd).evenHom k).comp (baseMap A d (2 * k))).comp
        (LinearMap.fst R A.evenPart A.oddPart) +
    (DirectSum.toModule R ℕ (algebra A d hd).evenPart fun j ↦ oddCoeffHom A d hd j).comp
      (LinearMap.snd R A.evenPart A.oddPart)

/-- The two explicit parity reindexings for the even part of an odd-variable extension are
mutually inverse. -/
theorem evenOfCoeffs_evenToCoeffs (hd : Odd d) (x : (algebra A d hd).evenPart) :
    evenOfCoeffs A d hd (evenToCoeffs A d hd x) = x := sorry

/-- Reindexing after inserting odd-variable parity coefficients is the identity. -/
theorem evenToCoeffs_evenOfCoeffs (hd : Odd d) (x : Coeffs A) :
    evenToCoeffs A d hd (evenOfCoeffs A d hd x) = x := sorry

/-- The even part of an odd-variable extension is linearly equivalent to an even base
coefficient together with an odd coefficient of the variable. -/
@[stacks 09PH "odd-variable even-part reindexing"]
def evenReindex (hd : Odd d) : (algebra A d hd).evenPart ≃ₗ[R] Coeffs A where
  toLinearMap := evenToCoeffs A d hd
  invFun := evenOfCoeffs A d hd
  left_inv := evenOfCoeffs_evenToCoeffs A d hd
  right_inv := evenToCoeffs_evenOfCoeffs A d hd

/-- Forget positivity in the odd-variable parity coefficient model. -/
def positiveCoeffsToCoeffs : PositiveCoeffs A →ₗ[R] Coeffs A :=
  (A.evenPositiveToEven.comp (LinearMap.fst R A.evenPositivePart A.oddPart)).prod
    (LinearMap.snd R A.evenPositivePart A.oddPart)

/-- Project an odd-variable parity coefficient family onto its positive-even coefficient model. -/
def coeffsToPositive : Coeffs A →ₗ[R] PositiveCoeffs A :=
  (A.evenToEvenPositive.comp (LinearMap.fst R A.evenPart A.oddPart)).prod
    (LinearMap.snd R A.evenPart A.oddPart)

/-- The explicit forward reindexing on the positive-even part of an odd-variable extension. -/
def positiveToCoeffs (hd : Odd d) :
    (algebra A d hd).evenPositivePart →ₗ[R] PositiveCoeffs A :=
  (coeffsToPositive A).comp <| (evenToCoeffs A d hd).comp (algebra A d hd).evenPositiveToEven

/-- The explicit inverse reindexing on positive odd-variable parity coefficients. -/
def positiveOfCoeffs (hd : Odd d) :
    PositiveCoeffs A →ₗ[R] (algebra A d hd).evenPositivePart :=
  (algebra A d hd).evenToEvenPositive.comp <|
    (evenOfCoeffs A d hd).comp (positiveCoeffsToCoeffs A)

/-- The positive-even odd-variable coefficient reindexings are mutually inverse. -/
theorem positiveOfCoeffs_positiveToCoeffs (hd : Odd d)
    (x : (algebra A d hd).evenPositivePart) :
    positiveOfCoeffs A d hd (positiveToCoeffs A d hd x) = x := sorry

/-- Reindexing after inserting positive odd-variable coefficients is the identity. -/
theorem positiveToCoeffs_positiveOfCoeffs (hd : Odd d) (x : PositiveCoeffs A) :
    positiveToCoeffs A d hd (positiveOfCoeffs A d hd x) = x := sorry

/-- The positive-even part of an odd-variable extension is the positive parity coefficient model. -/
@[stacks 09PH "odd-variable positive-even reindexing"]
def positiveReindex (hd : Odd d) :
    (algebra A d hd).evenPositivePart ≃ₗ[R] PositiveCoeffs A where
  toLinearMap := positiveToCoeffs A d hd
  invFun := positiveOfCoeffs A d hd
  left_inv := positiveOfCoeffs_positiveToCoeffs A d hd
  right_inv := positiveToCoeffs_positiveOfCoeffs A d hd

/-- Positive odd-variable coefficient divided powers, with the positive base coefficient retained
as explicit positive-even data. -/
def positiveGammaCoeffs (gammaA : NonnegGradedAlgebra.DividedPowers A)
    (n : ℕ+) (x : PositiveCoeffs A) : PositiveCoeffs A :=
  (gammaA.gammaPos n x.1, A.evenMulOdd (gammaA ((n : ℕ) - 1) x.1) x.2)

/-- The transported total divided-power family on the odd-variable extension. -/
def extensionGamma (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ) (x : (algebra A d hd).evenPositivePart) : (algebra A d hd).evenPart :=
  evenOfCoeffs A d hd <| gamma A gammaA n (positiveToCoeffs A d hd x)

/-- The transported positive-index divided powers on the odd-variable extension. -/
def extensionGammaPos (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ+) (x : (algebra A d hd).evenPositivePart) :
    (algebra A d hd).evenPositivePart :=
  positiveOfCoeffs A d hd <| positiveGammaCoeffs A gammaA n (positiveToCoeffs A d hd x)

/-- In coefficient coordinates, the transported odd-variable operation is the explicit
coefficient formula. -/
@[simp]
theorem evenToCoeffs_extensionGamma
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ) (x : (algebra A d hd).evenPositivePart) :
    evenToCoeffs A d hd (extensionGamma A d gammaA hd n x) =
      gamma A gammaA n (positiveToCoeffs A d hd x) := by
  exact evenToCoeffs_evenOfCoeffs A d hd _

/-- Positive coefficient coordinates expose the positive-index odd-variable formula. -/
@[simp]
theorem positiveToCoeffs_extensionGammaPos
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ+) (x : (algebra A d hd).evenPositivePart) :
    positiveToCoeffs A d hd (extensionGammaPos A d gammaA hd n x) =
      positiveGammaCoeffs A gammaA n (positiveToCoeffs A d hd x) := by
  exact positiveToCoeffs_positiveOfCoeffs A d hd _

/-- The transported total and positive-index odd-variable operations agree after inclusion. -/
theorem extensionGamma_eq_extensionGammaPos
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ+) (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n x =
      (algebra A d hd).evenPositiveToEven (extensionGammaPos A d gammaA hd n x) := sorry

/-- Transported odd-variable divided powers have the expected homogeneous degree. -/
theorem extensionGamma_degree (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n q : ℕ) (x : (algebra A d hd).piece (2 * (q + 1))) :
    ∃ y : (algebra A d hd).piece (2 * (n * (q + 1))),
      extensionGamma A d gammaA hd n ((algebra A d hd).evenPositiveHom q x) =
        (algebra A d hd).evenHom (n * (q + 1)) y := sorry

/-- The first transported odd-variable divided power is positive-even inclusion. -/
theorem extensionGamma_one (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd 1 x = (algebra A d hd).evenPositiveToEven x := sorry

/-- The zeroth transported odd-variable divided power is the graded unit. -/
theorem extensionGamma_zero (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd 0 x = (algebra A d hd).oneEven := by
  unfold extensionGamma gamma ofEven evenOfCoeffs
  simp [NonnegGradedAlgebra.oneEven, baseMap, baseCoeff, zeroIndex]
  rfl

/-- Transported odd-variable divided powers obey the binomial multiplication law. -/
theorem extensionGamma_mul (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n m : ℕ) (x : (algebra A d hd).evenPositivePart) :
    (algebra A d hd).evenMul (extensionGamma A d gammaA hd n x)
        (extensionGamma A d gammaA hd m x) =
      Nat.choose (n + m) n • extensionGamma A d gammaA hd (n + m) x := sorry

/-- Transported odd-variable divided powers are compatible with even multiplication. -/
theorem extensionGamma_evenMul (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ) (x : (algebra A d hd).evenPart)
    (y : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n ((algebra A d hd).evenMulPositive x y) =
      (algebra A d hd).evenMul ((algebra A d hd).evenPow x n)
        (extensionGamma A d gammaA hd n y) := sorry

/-- Higher transported odd-variable divided powers vanish on products of odd homogeneous terms. -/
theorem extensionGamma_oddMul (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {n : ℕ} (hn : 1 < n) (i j : ℕ)
    (x : (algebra A d hd).piece (2 * i + 1))
    (y : (algebra A d hd).piece (2 * j + 1)) :
    extensionGamma A d gammaA hd n ((algebra A d hd).oddMulTerm i j x y) = 0 := sorry

/-- Transported odd-variable divided powers send sums to antidiagonal convolution. -/
theorem extensionGamma_add (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ) (x y : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n (x + y) =
      (Finset.antidiagonal n).sum fun ij ↦
        (algebra A d hd).evenMul (extensionGamma A d gammaA hd ij.1 x)
          (extensionGamma A d gammaA hd ij.2 y) := sorry

/-- Iterated transported odd-variable divided powers use `Nat.uniformBell`. -/
theorem extensionGamma_comp (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ) (m : ℕ+) (x : (algebra A d hd).evenPositivePart) :
    extensionGamma A d gammaA hd n (extensionGammaPos A d gammaA hd m x) =
      Nat.uniformBell n m • extensionGamma A d gammaA hd (n * (m : ℕ)) x := sorry

/-- Example 23.6.2 (Adjoining odd variable) (Tag 09PH): the canonical divided powers on the
bundled algebra obtained by adjoining one variable of odd degree. -/
@[stacks 09PH "canonical odd-variable divided powers"]
def dividedPowers (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d) :
    NonnegGradedAlgebra.DividedPowers (algebra A d hd) where
  gamma := extensionGamma A d gammaA hd
  gammaPos := extensionGammaPos A d gammaA hd
  gamma_eq_gammaPos := extensionGamma_eq_extensionGammaPos A d gammaA hd
  gamma_degree := extensionGamma_degree A d gammaA hd
  gamma_one := extensionGamma_one A d gammaA hd
  gamma_zero := extensionGamma_zero A d gammaA hd
  gamma_mul := extensionGamma_mul A d gammaA hd
  gamma_evenMul := extensionGamma_evenMul A d gammaA hd
  gamma_oddMul := extensionGamma_oddMul A d gammaA hd
  gamma_add := extensionGamma_add A d gammaA hd
  gamma_comp := extensionGamma_comp A d gammaA hd

/-- Evaluation of the canonical odd-variable divided powers is the transported explicit formula. -/
@[simp]
theorem dividedPowers_apply (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ) (x : (algebra A d hd).evenPositivePart) :
    dividedPowers A d gammaA hd n x = extensionGamma A d gammaA hd n x := by
  rfl

/-- The positive component of the canonical odd-variable divided powers is explicit. -/
@[simp]
theorem dividedPowers_gammaPos (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ+) (x : (algebra A d hd).evenPositivePart) :
    (dividedPowers A d gammaA hd).gammaPos n x = extensionGammaPos A d gammaA hd n x := by
  rfl

/-- The coefficient coordinates of a candidate divided-power operation on the odd-variable
extension. -/
def gammaCoords (hd : Odd d) (delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd))
    (n : ℕ) (z : PositiveCoeffs A) : Coeffs A :=
  evenToCoeffs A d hd (delta n (positiveOfCoeffs A d hd z))

/-- A divided-power structure on the odd-variable extension is canonical when its coefficient
coordinates satisfy the textbook recursion and its restriction to the base is `gammaA`. -/
structure IsCanonical (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd)) : Prop where
  /-- The zeroth operation is the constant unit coefficient. -/
  zero (z : PositiveCoeffs A) : gammaCoords A d hd delta 0 z = ofEven A A.oneEven
  /-- Positive operations satisfy
  `gamma (n + 1) (x + yT) = gammaA (n + 1) x + gammaA n x * yT`. -/
  succ (n : ℕ) (x : A.evenPositivePart) (y : A.oddPart) :
    gammaCoords A d hd delta (n + 1) (x, y) =
      (gammaA (n + 1) x, A.evenMulOdd (gammaA n x) y)
  /-- The candidate divided powers restrict to the prescribed divided powers on the base. -/
  base (n : ℕ) (x : A.evenPositivePart) :
    delta n ((inclusion A d hd).evenPositiveMap x) =
      (inclusion A d hd).evenMap (gammaA n x)

/-- The explicit odd-variable divided powers satisfy the canonical coefficient recursion and
base restriction. -/
theorem dividedPowers_isCanonical (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d) :
    IsCanonical A d gammaA hd (dividedPowers A d gammaA hd) := sorry

/-- Any odd-variable divided-power structure satisfying the canonical coefficient recursion is
the explicit transported structure. -/
theorem IsCanonical.eq_dividedPowers (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd)}
    (hdelta : IsCanonical A d gammaA hd delta) :
    delta = dividedPowers A d gammaA hd := by
  have hcoords (n : ℕ) (z : PositiveCoeffs A) :
      gammaCoords A d hd delta n z = gamma A gammaA n z := by
    cases n with
    | zero => exact hdelta.zero z
    | succ n => exact hdelta.succ n z.1 z.2
  apply NonnegGradedAlgebra.DividedPowers.ext
  intro n x
  apply (evenReindex A d hd).injective
  have h := hcoords n (positiveToCoeffs A d hd x)
  dsimp only [gammaCoords] at h
  rw [positiveOfCoeffs_positiveToCoeffs] at h
  exact h.trans (evenToCoeffs_extensionGamma A d gammaA hd n x).symm

/-- The uniqueness clause of Example 23.6.2 (Adjoining odd variable) (Tag 09PH): the explicit
transported divided powers are the unique canonical structure on the bundled extension. -/
@[stacks 09PH "unique canonical odd-variable divided powers"]
theorem existsUnique_dividedPowers
    (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d) :
    ∃! delta : NonnegGradedAlgebra.DividedPowers (algebra A d hd),
      IsCanonical A d gammaA hd delta := by
  refine ⟨dividedPowers A d gammaA hd, dividedPowers_isCanonical A d gammaA hd, ?_⟩
  intro delta hdelta
  exact hdelta.eq_dividedPowers A d gammaA hd

/-- The odd-variable extension bundled as a divided-power graded algebra. -/
@[stacks 09PH "bundled odd-variable divided-power algebra"]
def dpAlgebra (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d) :
    DividedPowerGradedAlgebra.{u, v} R :=
  DividedPowerGradedAlgebra.of (algebra A d hd) (dividedPowers A d gammaA hd)

/-- The base inclusion into an odd-variable extension preserves the transported divided powers. -/
theorem inclusion_map_gamma (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    (n : ℕ) (x : A.evenPositivePart) :
    (inclusion A d hd).evenMap (gammaA n x) =
      dividedPowers A d gammaA hd n ((inclusion A d hd).evenPositiveMap x) := by
  exact (dividedPowers_isCanonical A d gammaA hd).base n x |>.symm

/-- The canonical inclusion into an odd-variable extension as a divided-power morphism. -/
def inclusionDP (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d) :
    NonnegGradedAlgebra.DividedPowers.Hom gammaA (dividedPowers A d gammaA hd) where
  toGradedHom := inclusion A d hd
  map_gamma := inclusion_map_gamma A d gammaA hd

/-- Forgetting divided powers from the canonical odd-variable inclusion recovers `inclusion`. -/
@[simp]
theorem inclusionDP_toGradedHom (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d) :
    (inclusionDP A d gammaA hd).toGradedHom = inclusion A d hd := by
  rfl

/-- An odd-variable lift from a divided-power base map preserves the canonical transported
divided powers. -/
theorem lift_map_gamma (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (z : B.piece d)
    (n : ℕ) (x : (algebra A d hd).evenPositivePart) :
    (lift A d hd g.toGradedHom z).evenMap (dividedPowers A d gammaA hd n x) =
      gammaB n ((lift A d hd g.toGradedHom z).evenPositiveMap x) := sorry

/-- The canonical divided-power lift out of an odd-variable extension. -/
def liftDP (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (z : B.piece d) :
    NonnegGradedAlgebra.DividedPowers.Hom (dividedPowers A d gammaA hd) gammaB where
  toGradedHom := lift A d hd g.toGradedHom z
  map_gamma := lift_map_gamma A d gammaA hd gammaB g z

/-- Forgetting divided powers from the canonical odd-variable lift recovers the graded lift. -/
@[simp]
theorem liftDP_toGradedHom (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (z : B.piece d) :
    (liftDP A d gammaA hd gammaB g z).toGradedHom = lift A d hd g.toGradedHom z := by
  rfl

/-- The odd-variable divided-power lift restricts to its prescribed base morphism. -/
@[simp]
theorem inclusionDP_comp_liftDP (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (z : B.piece d) :
    NonnegGradedAlgebra.DividedPowers.Hom.comp (liftDP A d gammaA hd gammaB g z)
      (inclusionDP A d gammaA hd) = g := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext_toGradedHom
  exact lift_base A d hd g.toGradedHom z

/-- The odd-variable divided-power lift sends the adjoined generator to the prescribed element. -/
@[simp]
theorem liftDP_generator (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (z : B.piece d) :
    (liftDP A d gammaA hd gammaB g z).toGradedHom.map d (generator A d) = z := by
  exact lift_generator A d hd g.toGradedHom z

/-- A divided-power morphism out of the odd-variable extension is determined by its base
restriction and generator value. -/
theorem liftDP_unique (gammaA : NonnegGradedAlgebra.DividedPowers A) (hd : Odd d)
    {B : NonnegGradedAlgebra.{u, v} R} (gammaB : NonnegGradedAlgebra.DividedPowers B)
    (g : NonnegGradedAlgebra.DividedPowers.Hom gammaA gammaB) (z : B.piece d)
    (f : NonnegGradedAlgebra.DividedPowers.Hom (dividedPowers A d gammaA hd) gammaB)
    (hbase : NonnegGradedAlgebra.DividedPowers.Hom.comp f (inclusionDP A d gammaA hd) = g)
    (hgenerator : f.toGradedHom.map d (generator A d) = z) :
    f = liftDP A d gammaA hd gammaB g z := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext_toGradedHom
  apply lift_unique A d hd g.toGradedHom z f.toGradedHom
  constructor
  · show inclusion A d hd ≫ f.toGradedHom = g.toGradedHom
    exact congrArg NonnegGradedAlgebra.DividedPowers.Hom.toGradedHom hbase
  · exact hgenerator

end Odd

end NonnegGradedAlgebra.Adjoin
