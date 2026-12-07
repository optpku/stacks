module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.OfPredifferential
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers

/-!
# The predifferential for adjoining an even divided-power variable

This file constructs the even adjoining-variable differential directly on homogeneous
divided-monomial coefficients.  For a positive even degree `d`, a family of base differentials
`D`, an attaching element `f` in degree `d - 1`, and a monomial `x T^[i]`, its two terms are

`D(x) T^[i]` and `(-1) ^ deg(x) (x * f) T^[i - 1]`.

In particular, the attaching term has no factor `i`: the basis consists of divided monomials,
not ordinary powers.  The finite-support sum, exponent lowering, degree casts, and Koszul sign
are explicit.  The second half assembles the divided-power-compatible chain algebra, its
canonical cell, and its universal lift in every positive even degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory ChainGradedAlgebra
open scoped DirectSum

universe u v

namespace NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential

variable {R : Type u} [CommRing R]

/-- Reuse an admissible exponent in the output coefficient piece. -/
def sameIndex (d m : ℕ) (i : {i : ℕ // i * d ≤ m + 1}) (h : (i : ℕ) * d ≤ m) :
    {i : ℕ // i * d ≤ m} :=
  ⟨i, h⟩

/-- Lowering a positive exponent makes its divided-monomial weight admissible one degree
below. -/
theorem previousWeightLe (d : ℕ+) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1}) (hi : (i : ℕ) ≠ 0) :
    ((i : ℕ) - 1) * (d : ℕ) ≤ m := by
  have hi' : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr hi
  have hmul : ((i : ℕ) - 1) * (d : ℕ) + (d : ℕ) = (i : ℕ) * (d : ℕ) := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      congrArg (fun k : ℕ ↦ k * (d : ℕ)) (Nat.sub_add_cancel hi')
  have hd : 0 < (d : ℕ) := d.property
  have hw := i.property
  omega

/-- The exponent immediately preceding a positive input exponent. -/
def previousIndex (d : ℕ+) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1}) (hi : (i : ℕ) ≠ 0) :
    {j : ℕ // j * (d : ℕ) ≤ m} :=
  ⟨(i : ℕ) - 1, previousWeightLe d m i hi⟩

/-- The `D(x) T^[i]` summand of the differential of one divided monomial. -/
def differentialTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (i : {i : ℕ // i * (d : ℕ) ≤ m + 1})
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ)))
    (h : (i : ℕ) * (d : ℕ) ≤ m) : Piece A d m :=
  DFinsupp.single (sameIndex (d : ℕ) m i h) <|
    A.pieceCast
      ((congrArg (fun q : ℕ ↦ q - 1) (Nat.succ_sub h)).trans <|
        Nat.add_one_sub_one (m - (i : ℕ) * (d : ℕ))) <|
      D ⟨(m + 1) - (i : ℕ) * (d : ℕ), tsub_pos_of_lt (Nat.lt_succ_of_le h)⟩ x

/-- The degree identity placing the attaching product at exponent `i - 1`. -/
theorem attachingDegree (d : ℕ+) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1}) (hi : (i : ℕ) ≠ 0) :
    ((m + 1) - (i : ℕ) * (d : ℕ)) + ((d : ℕ) - 1) =
      m - ((i : ℕ) - 1) * (d : ℕ) := by
  have hi' : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr hi
  have hmul : ((i : ℕ) - 1) * (d : ℕ) + (d : ℕ) = (i : ℕ) * (d : ℕ) := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      congrArg (fun k : ℕ ↦ k * (d : ℕ)) (Nat.sub_add_cancel hi')
  have hd : 0 < (d : ℕ) := d.property
  have hw := i.property
  omega

/-- The signed attaching product `(-1) ^ deg(x) (x * f)` in its output coefficient degree. -/
def attachingProduct (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1}) (hi : (i : ℕ) ≠ 0)
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) :
    A.piece (m - ((i : ℕ) - 1) * (d : ℕ)) :=
  (-1 : R) ^ ((m + 1) - (i : ℕ) * (d : ℕ)) •
    A.pieceCast (attachingDegree d m i hi) (GradedMonoid.GMul.mul x f)

/-- Insert the signed attaching product at the preceding divided-monomial exponent. -/
def attachingTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1}) (hi : (i : ℕ) ≠ 0)
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) : Piece A d m :=
  DFinsupp.single (previousIndex d m i hi) (attachingProduct A d f m i hi x)

/-- The differential of one even divided-monomial coefficient.  It is exactly
`D(x) T^[i] + (-1) ^ deg(x) (x * f) T^[i - 1]`, with a zero attaching term at exponent zero
and no coefficient `i`. -/
def monomial (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1})
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) : Piece A d m :=
  (if h : (i : ℕ) * (d : ℕ) ≤ m then differentialTerm A d D m i x h else 0) +
    if hi : (i : ℕ) = 0 then 0 else attachingTerm A d f m i hi x

/-- Each monomial formula is induced by an explicit linear map on its coefficient. -/
theorem monomial_exists_linearMap (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1}) :
    ∃ F : A.piece ((m + 1) - (i : ℕ) * (d : ℕ)) →ₗ[R] Piece A d m,
      ∀ x, monomial A d D f m i x = F x := by
  classical
  let F : A.piece ((m + 1) - (i : ℕ) * (d : ℕ)) →ₗ[R] Piece A d m :=
    if h : (i : ℕ) * (d : ℕ) ≤ m then
      (DFinsupp.lsingle (sameIndex (d : ℕ) m i h)).comp <|
        (A.pieceCast
          ((congrArg (fun q : ℕ ↦ q - 1) (Nat.succ_sub h)).trans <|
            Nat.add_one_sub_one (m - (i : ℕ) * (d : ℕ)))).comp <|
          D ⟨(m + 1) - (i : ℕ) * (d : ℕ), tsub_pos_of_lt (Nat.lt_succ_of_le h)⟩
    else 0
  let G : A.piece ((m + 1) - (i : ℕ) * (d : ℕ)) →ₗ[R] Piece A d m :=
    if hi : (i : ℕ) = 0 then 0 else
      (DFinsupp.lsingle (previousIndex d m i hi)).comp <|
        ((-1 : R) ^ ((m + 1) - (i : ℕ) * (d : ℕ))) •
          ((A.pieceCast (attachingDegree d m i hi)).comp
            ((DirectSum.gMulLHom R A.piece).flip f))
  refine ⟨F + G, fun x ↦ ?_⟩
  change monomial A d D f m i x = F x + G x
  unfold monomial
  dsimp only [F, G]
  split_ifs <;> rfl

/-- The monomial differential vanishes on a zero coefficient. -/
@[simp]
theorem monomial_zero (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1}) :
    monomial A d D f m i 0 = 0 := by
  obtain ⟨F, hF⟩ := monomial_exists_linearMap A d D f m i
  rw [hF]
  exact F.map_zero

/-- The monomial differential preserves addition of coefficients. -/
theorem monomial_add (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1})
    (x y : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) :
    monomial A d D f m i (x + y) =
      monomial A d D f m i x + monomial A d D f m i y := by
  obtain ⟨F, hF⟩ := monomial_exists_linearMap A d D f m i
  simp only [hF]
  exact F.map_add x y

/-- The monomial differential preserves scalar multiplication of coefficients. -/
theorem monomial_smul (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1})
    (r : R) (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) :
    monomial A d D f m i (r • x) = r • monomial A d D f m i x := by
  obtain ⟨F, hF⟩ := monomial_exists_linearMap A d D f m i
  simp only [hF]
  exact F.map_smul r x

/-- Apply the even coefficient differential by summing its monomial formula over the finite
support. -/
def apply (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (z : Piece A d (m + 1)) : Piece A d m :=
  NonnegGradedAlgebra.Adjoin.Implementation.sum z fun i x ↦ monomial A d D f m i x

/-- The explicit even coefficient differential preserves addition. -/
theorem apply_add (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (x y : Piece A d (m + 1)) :
    apply A d D f m (x + y) = apply A d D f m x + apply A d D f m y := by
  exact NonnegGradedAlgebra.Adjoin.Implementation.sum_add_index x y
    (monomial A d D f m) (monomial_zero A d D f m) (monomial_add A d D f m)

/-- The explicit even coefficient differential preserves scalar multiplication. -/
theorem apply_smul (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (r : R) (x : Piece A d (m + 1)) :
    apply A d D f m (r • x) = r • apply A d D f m x := by
  classical
  let F : Piece A d (m + 1) →ₗ[R] Piece A d m :=
    DFinsupp.lsum R fun i ↦
      { toFun := monomial A d D f m i
        map_add' := monomial_add A d D f m i
        map_smul' := monomial_smul A d D f m i }
  have hF (z : Piece A d (m + 1)) : F z = apply A d D f m z := by
    simp only [F, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
      apply, NonnegGradedAlgebra.Adjoin.Implementation.sum_eq]
    rfl
  rw [← hF, ← hF, map_smul]

/-- Tag 09PM: the degree-lowering linear map on even divided-monomial coefficient pieces. -/
@[stacks 09PM "explicit even coefficient differential"]
def map (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) : Piece A d (m + 1) →ₗ[R] Piece A d m where
  toFun := apply A d D f m
  map_add' := apply_add A d D f m
  map_smul' := apply_smul A d D f m

/-- The coefficient differential on a single divided monomial is its explicit two-term
formula. -/
@[simp]
theorem map_single (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : ℕ // i * (d : ℕ) ≤ m + 1})
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) :
    map A d D f m (DFinsupp.single i x) = monomial A d D f m i x := by
  classical
  change NonnegGradedAlgebra.Adjoin.Implementation.sum (DFinsupp.single i x)
    (monomial A d D f m) = _
  exact NonnegGradedAlgebra.Adjoin.Implementation.sum_single_index
    (β := fun j : {j : ℕ // j * (d : ℕ) ≤ m + 1} ↦
      A.piece ((m + 1) - (j : ℕ) * (d : ℕ)))
    i x (monomial A d D f m) (monomial_zero A d D f m i)

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient differential restricts to the given differential on constant
coefficients. -/
@[simp]
theorem map_baseMap (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (x : A.piece (m + 1)) :
    map A d D f m (NonnegGradedAlgebra.Adjoin.Even.baseMap A d (m + 1) x) =
      NonnegGradedAlgebra.Adjoin.Even.baseMap A d m
        (D ⟨m + 1, Nat.zero_lt_succ m⟩ x) := by
  have hD {k : ℕ} (hk : k = m + 1) (hpos : 0 < k)
      (y : A.piece k) (hy : HEq y x) :
      HEq (D ⟨k, hpos⟩ y) (D ⟨m + 1, Nat.zero_lt_succ m⟩ x) := by
    subst k
    cases eq_of_heq hy
    rfl
  rcases d with ⟨d, hd⟩
  unfold NonnegGradedAlgebra.Adjoin.Even.baseMap
    NonnegGradedAlgebra.Adjoin.Even.baseCoeff
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  unfold NonnegGradedAlgebra.Adjoin.Even.zeroIndex
  rw [map_single]
  simp only [monomial, Subtype.coe_mk,
    Nat.zero_mul, Nat.zero_le, ↓reduceDIte, add_zero]
  unfold differentialTerm sameIndex
  rw [NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]
  change DFinsupp.single
    (β := fun i : {i : ℕ // i * d ≤ m} ↦ A.piece (m - (i : ℕ) * d))
    ⟨0, by simp⟩ _ = DFinsupp.single ⟨0, by simp⟩ _
  apply congrArg (DFinsupp.single
    (β := fun i : {i : ℕ // i * d ≤ m} ↦ A.piece (m - (i : ℕ) * d))
    ⟨0, by simp⟩)
  apply eq_of_heq
  exact (cast_heq _ _).trans
    ((hD (by simp) _ _ (cast_heq _ x)).trans (cast_heq _ _).symm)

end NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential

namespace DividedPowerChainAlgebra.Adjoin.Even

variable {R : Type u} [CommRing R]

/-- The divided-power graded algebra obtained by adjoining a divided-power variable in positive
even degree `d`. -/
def gradedAlgebra (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ)) : DividedPowerGradedAlgebra.{u, v} R :=
  NonnegGradedAlgebra.Adjoin.Even.dpAlgebra
    A.toChainDGAlgebra.nonnegativePart d A.gamma hd d.2

/-- The even-variable graded algebra uses the uniform-Bell composition coefficient on every
positive divided monomial. -/
theorem gradedAlgebra_gamma_tPower (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ)) (n : ℕ) (i : ℕ+) :
    NonnegGradedAlgebra.Adjoin.Even.gammaCoords A.toChainDGAlgebra.nonnegativePart d hd
        (gradedAlgebra A d hd).gamma n
        (NonnegGradedAlgebra.Adjoin.Even.tPower A.toChainDGAlgebra.nonnegativePart i) =
      Nat.uniformBell n (i : ℕ) •
        NonnegGradedAlgebra.Adjoin.Even.monomial A.toChainDGAlgebra.nonnegativePart
          (n * (i : ℕ)) A.toChainDGAlgebra.nonnegativePart.oneEven :=
  (NonnegGradedAlgebra.Adjoin.Even.dividedPowers_isCanonical
    A.toChainDGAlgebra.nonnegativePart d A.gamma hd d.2).tPower n i

/-- The positive-degree differential family on the base nonnegative graded algebra. -/
def baseDifferential (A : DividedPowerChainAlgebra.{u, v} R) :
    ∀ n : ℕ+, A.toChainDGAlgebra.nonnegativePart.piece n →ₗ[R]
      A.toChainDGAlgebra.nonnegativePart.piece ((n : ℕ) - 1) :=
  fun n ↦ A.toChainDGAlgebra.nonnegativeDifferential n

/-- The explicit coefficient differential specialized to the differential and attaching element
of a divided-power chain algebra. -/
def coefficientDifferential (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (m : ℕ) :
    NonnegGradedAlgebra.Adjoin.Even.Piece A.toChainDGAlgebra.nonnegativePart d (m + 1) →ₗ[R]
      NonnegGradedAlgebra.Adjoin.Even.Piece A.toChainDGAlgebra.nonnegativePart d m :=
  NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential.map
    A.toChainDGAlgebra.nonnegativePart d (baseDifferential A) f m

/-- The positive natural-degree component of the even adjoining-variable predifferential. -/
def positivePredifferentialMap (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (m : ℕ) :
    (gradedAlgebra A d hd).toChainGradedAlgebra.X (m + 1 : ℕ) →ₗ[R]
      (gradedAlgebra A d hd).toChainGradedAlgebra.X (((m + 1 : ℕ) : ℤ) + (-1)) :=
  ((gradedAlgebra A d hd).toChainGradedAlgebra.reindex
    (Int.add_neg_cancel_right (m : ℤ) 1).symm).comp (coefficientDifferential A d f m)

/-- The explicit degree-`-1` homogeneous map on the even adjoining-variable algebra. -/
def predifferentialMap (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    HomogeneousMap (gradedAlgebra A d hd).toChainGradedAlgebra (-1)
  | .ofNat 0 => 0
  | .ofNat (m + 1) => positivePredifferentialMap A d hd f m
  | .negSucc _ => 0

/-- The explicit even coefficient map satisfies the graded Leibniz rule. -/
theorem predifferentialMap_mem (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    predifferentialMap A d hd f ∈
      derivationSubmodule (gradedAlgebra A d hd).toChainGradedAlgebra (-1) := sorry

/-- The even adjoining-variable coefficient map bundled as a graded predifferential. -/
def predifferential (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    ChainGradedAlgebra.Predifferential (gradedAlgebra A d hd).toChainGradedAlgebra :=
  ⟨predifferentialMap A d hd f, predifferentialMap_mem A d hd f⟩

/-- The even adjoining-variable predifferential preserves the transported divided powers. -/
theorem predifferential_preservesDP (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    (gradedAlgebra A d hd).PreservesDP (predifferential A d hd f) := sorry

/-- Tag 0GZ4: the divided-power-compatible predifferential for adjoining an even divided-power
variable with `dT = f`. -/
@[stacks 0GZ4 "even adjoining-variable predifferential"]
def toGradedPredifferential (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    (gradedAlgebra A d hd).Predifferential where
  toPredifferential := predifferential A d hd f
  preservesDP := predifferential_preservesDP A d hd f

/-- The even adjoining-variable predifferential squares to zero when the attaching element is a
cycle. -/
theorem toGradedPredifferential_isSquareZero
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (toGradedPredifferential A d hd f).IsSquareZero := sorry

/-- Lemma 23.6.8 (09PM) (2): the explicit even adjoining-variable predifferential assembled as a
divided-power chain algebra. -/
@[stacks 09PM "explicit even adjoining-variable chain algebra"]
def chainAlgebra (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    DividedPowerChainAlgebra.{u, v} R :=
  (toGradedPredifferential A d hd f).toChainAlgebra
    (toGradedPredifferential_isSquareZero A d hd f hf)

/-- The assembled chain algebra has the canonical even divided-power graded algebra
underneath. -/
@[simp]
theorem chainAlgebra_toGradedAlgebra
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toGradedAlgebra = gradedAlgebra A d hd := by
  rfl

/-- On positive coefficient degrees, the assembled chain differential is the explicit
coefficient differential. -/
@[simp]
theorem chainAlgebra_d_apply
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ)
    (x : NonnegGradedAlgebra.Adjoin.Even.Piece
      A.toChainDGAlgebra.nonnegativePart d (m + 1)) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativeDifferential
        ⟨m + 1, Nat.zero_lt_succ m⟩ x =
      coefficientDifferential A d f m x := by
  change ChainDGAlgebra.ModuleCat.castLinearMap
    (chainAlgebra A d hd f hf).toChainDGAlgebra
    (ChainDGAlgebra.positiveDifferential_index ⟨m + 1, Nat.zero_lt_succ m⟩)
    ((chainAlgebra A d hd f hf).toChainDGAlgebra.d (m + 1 : ℕ) x) = _
  refine (congrArg
    (ChainDGAlgebra.ModuleCat.castLinearMap (chainAlgebra A d hd f hf).toChainDGAlgebra
      (ChainDGAlgebra.positiveDifferential_index (⟨m + 1, Nat.zero_lt_succ m⟩ : ℕ+)))
    (DividedPowerGradedAlgebra.Predifferential.toChainAlgebra_d_apply
      (toGradedPredifferential A d hd f)
      (toGradedPredifferential_isSquareZero A d hd f hf) (m + 1 : ℕ) x)).trans ?_
  change cast _ (((gradedAlgebra A d hd).toChainGradedAlgebra.reindex
    (Int.add_neg_cancel_right (m : ℤ) 1).symm) (coefficientDifferential A d f m x)) = _
  rw [ChainGradedAlgebra.reindex_apply]
  exact NonnegGradedAlgebra.Adjoin.Implementation.cast_roundtrip _ _ _

/-- The degreewise linear family underlying the canonical base inclusion. -/
def inclusionLinearMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    ∀ n : ℤ, A.toChainDGAlgebra.X n →ₗ[R]
      (chainAlgebra A d hd f hf).toChainDGAlgebra.X n
  | .ofNat m => NonnegGradedAlgebra.Adjoin.Even.baseMap
      A.toChainDGAlgebra.nonnegativePart d m
  | .negSucc _ => 0

/-- The explicit base-inclusion maps commute with the chain differentials. -/
theorem inclusionLinearMap_comm
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    ModuleCat.ofHom (inclusionLinearMap A d hd f hf i) ≫
        (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex.d i j =
      A.toChainDGAlgebra.toChainComplex.d i j ≫
        ModuleCat.ofHom (inclusionLinearMap A d hd f hf j) := by
  have hij' : j + 1 = i := hij
  subst i
  by_cases hj : 0 ≤ j
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    ext x
    have hdcast (B : ChainDGAlgebra.{u, v} R) (z : B.X (m + 1 : ℕ)) :
        B.nonnegativeDifferential ⟨m + 1, Nat.zero_lt_succ m⟩ z =
          B.toChainComplex.d ((m : ℤ) + 1) (m : ℤ) z := by
      have transport {p q : ℤ} (hpq : p = q) (i : ℤ) (y : B.X i) :
          cast (congrArg (fun k : ℤ ↦ (B.X k : Type v)) hpq)
            (B.toChainComplex.d i p y) = B.toChainComplex.d i q y := by
        subst q
        rfl
      exact transport (ChainDGAlgebra.positiveDifferential_index
        ⟨m + 1, Nat.zero_lt_succ m⟩) _ z
    have h := chainAlgebra_d_apply A d hd f hf m
      (NonnegGradedAlgebra.Adjoin.Even.baseMap
        A.toChainDGAlgebra.nonnegativePart d (m + 1) x)
    rw [coefficientDifferential,
      NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential.map_baseMap] at h
    change (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativeDifferential
      ⟨m + 1, Nat.zero_lt_succ m⟩ _ =
        NonnegGradedAlgebra.Adjoin.Even.baseMap A.toChainDGAlgebra.nonnegativePart d m
          (A.toChainDGAlgebra.nonnegativeDifferential
            ⟨m + 1, Nat.zero_lt_succ m⟩ x) at h
    rw [hdcast, hdcast] at h
    exact h
  · haveI := ModuleCat.subsingleton_of_isZero
      ((chainAlgebra A d hd f hf).toChainDGAlgebra.isZero_X_of_neg j (by omega))
    ext x
    exact Subsingleton.elim _ _

/-- The chain map underlying the canonical inclusion of the base algebra. -/
def inclusionChainMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    A.toChainDGAlgebra.toChainComplex ⟶
      (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex where
  f n := ModuleCat.ofHom (inclusionLinearMap A d hd f hf n)
  comm' := inclusionLinearMap_comm A d hd f hf

/-- The canonical inclusion preserves the homogeneous unit. -/
theorem inclusionChainMap_one
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (inclusionChainMap A d hd f hf).f 0 A.toChainDGAlgebra.one =
      (chainAlgebra A d hd f hf).toChainDGAlgebra.one := by
  rfl

/-- The canonical inclusion preserves homogeneous multiplication. -/
theorem inclusionChainMap_mul
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (n m : ℤ) (x : A.toChainDGAlgebra.X n) (y : A.toChainDGAlgebra.X m) :
    (inclusionChainMap A d hd f hf).f (n + m) (A.toChainDGAlgebra.mul n m x y) =
      (chainAlgebra A d hd f hf).toChainDGAlgebra.mul n m
        ((inclusionChainMap A d hd f hf).f n x)
        ((inclusionChainMap A d hd f hf).f m y) := by
  change inclusionLinearMap A d hd f hf (n + m) (A.toChainDGAlgebra.mul n m x y) =
    (chainAlgebra A d hd f hf).toChainDGAlgebra.mul n m
      (inclusionLinearMap A d hd f hf n x) (inclusionLinearMap A d hd f hf m y)
  cases n with
  | ofNat n =>
    cases m with
    | ofNat m =>
      exact NonnegGradedAlgebra.Adjoin.Even.baseMap_mul
        A.toChainDGAlgebra.nonnegativePart d n m x y
    | negSucc m =>
      haveI := ModuleCat.subsingleton_of_isZero
        (A.toChainDGAlgebra.isZero_X_of_neg (Int.negSucc m) (by omega))
      have hy : y = 0 := Subsingleton.elim _ _
      subst y
      simp only [map_zero]
  | negSucc n =>
    haveI := ModuleCat.subsingleton_of_isZero
      (A.toChainDGAlgebra.isZero_X_of_neg (Int.negSucc n) (by omega))
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    simp only [map_zero, LinearMap.zero_apply]

/-- The canonical base inclusion as a chain-DGA homomorphism. -/
def inclusionChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    ChainDGAlgebra.Hom A.toChainDGAlgebra (chainAlgebra A d hd f hf).toChainDGAlgebra where
  toChainMap := inclusionChainMap A d hd f hf
  map_one := inclusionChainMap_one A d hd f hf
  map_mul := inclusionChainMap_mul A d hd f hf

/-- The canonical base inclusion preserves divided powers. -/
theorem inclusionChainHom_map_gamma
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (n : ℕ) (x : A.toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    (inclusionChainHom A d hd f hf).nonnegativePart.evenMap (A.gamma n x) =
      (chainAlgebra A d hd f hf).gamma n
        ((inclusionChainHom A d hd f hf).nonnegativePart.evenPositiveMap x) := by
  exact NonnegGradedAlgebra.Adjoin.Even.inclusion_map_gamma
    A.toChainDGAlgebra.nonnegativePart d A.gamma hd d.2 n x

/-- The canonical inclusion of the base divided-power chain algebra. -/
def inclusion
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    A ⟶ chainAlgebra A d hd f hf where
  toChainHom := inclusionChainHom A d hd f hf
  map_gamma := inclusionChainHom_map_gamma A d hd f hf

/-- Forgetting divided powers from the canonical inclusion recovers its explicit chain-DGA
map. -/
@[simp]
theorem inclusion_toChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (inclusion A d hd f hf).toChainHom = inclusionChainHom A d hd f hf := by
  rfl

/-- In every nonnegative degree, the canonical inclusion is the explicit constant-coefficient
map. -/
@[simp]
theorem inclusion_apply_ofNat
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ) (x : A.toChainDGAlgebra.nonnegativePiece m) :
    (inclusion A d hd f hf).toChainHom (m : ℤ) x =
      NonnegGradedAlgebra.Adjoin.Even.baseMap
        A.toChainDGAlgebra.nonnegativePart d m x := by
  rfl

/-- The canonical adjoined divided-power generator in degree `d`. -/
def generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePiece d :=
  NonnegGradedAlgebra.Adjoin.Even.generator A.toChainDGAlgebra.nonnegativePart d

/-- The canonical generator is the exponent-one coefficient vector. -/
theorem generator_eq_generatorCoeff
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    generator A d hd f hf =
      generatorCoeff A.toChainDGAlgebra.nonnegativePart d := by
  change NonnegGradedAlgebra.Adjoin.Even.generator
    A.toChainDGAlgebra.nonnegativePart d = _
  unfold NonnegGradedAlgebra.Adjoin.Even.generator
    NonnegGradedAlgebra.Adjoin.Even.dividedMonomial generatorCoeff
  rw [NonnegGradedAlgebra.Adjoin.Implementation.cast_single
    A.toChainDGAlgebra.nonnegativePart (fun i : ℕ ↦ i * (d : ℕ)) (Nat.one_mul (d : ℕ))]
  rw [NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]
  apply congrArg (DFinsupp.single
    (β := fun i : {i : ℕ // i * (d : ℕ) ≤ (d : ℕ)} ↦
      A.toChainDGAlgebra.nonnegativePart.piece ((d : ℕ) - i * (d : ℕ)))
    ⟨1, Implementation.oneWeightLe d⟩)
  exact NonnegGradedAlgebra.Adjoin.Implementation.cast_comp _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical generator satisfies `dT = f` after the base inclusion. -/
theorem differential_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativeDifferential d
        (generator A d hd f hf) =
      (inclusion A d hd f hf).toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f := by
  rcases d with ⟨_ | m, hpos⟩
  · omega
  · rw [chainAlgebra_d_apply]
    rw [inclusion_apply_ofNat]
    rw [generator_eq_generatorCoeff]
    change NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential.map
      A.toChainDGAlgebra.nonnegativePart ⟨m + 1, hpos⟩ (baseDifferential A) f m
      (generatorCoeff A.toChainDGAlgebra.nonnegativePart (m + 1)) = _
    unfold generatorCoeff
    erw [NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential.map_single]
    dsimp only [PNat.val] at f ⊢
    simp only [Nat.add_one_sub_one] at f ⊢
    simp only [NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential.monomial,
      show ¬ (1 : ℕ) * (m + 1) ≤ m by omega, ↓reduceDIte, one_ne_zero]
    unfold NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential.attachingTerm
      NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential.attachingProduct
    simp only [Nat.one_mul, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_smul,
      NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]
    simp only [zero_add, cast_eq, PNat.mk_coe]
    rw [dif_neg (show ¬ m + 1 ≤ m by omega)]
    simp only [zero_add, PNat.mk_coe, Nat.one_mul, Nat.sub_self, pow_zero, one_smul, cast_eq]
    change DFinsupp.single
      (β := fun i : {i : ℕ // i * (m + 1) ≤ m} ↦
        A.toChainDGAlgebra.nonnegativePart.piece (m - i * (m + 1)))
      ⟨0, by simp⟩ _ = DFinsupp.single ⟨0, by simp⟩ _
    apply congrArg (DFinsupp.single
      (β := fun i : {i : ℕ // i * (m + 1) ≤ m} ↦
        A.toChainDGAlgebra.nonnegativePart.piece (m - i * (m + 1))) ⟨0, by simp⟩)
    have hunit {q : ℕ} (h : 0 = q) :
        HEq (GradedMonoid.GMul.mul
          (cast (congrArg A.toChainDGAlgebra.nonnegativePart.piece h)
            (GradedMonoid.GOne.one : A.toChainDGAlgebra.nonnegativePart.piece 0)) f) f := by
      subst q
      exact (Sigma.mk.inj_iff.mp (one_mul
        (GradedMonoid.mk m f : GradedMonoid A.toChainDGAlgebra.nonnegativePart.piece))).2
    apply eq_of_heq
    exact (cast_heq _ _).trans
      ((hunit (Implementation.oneCoefficientDegree (m + 1))).trans (cast_heq _ _).symm)

/-- The underlying graded-algebra lift determined by a base map and a positive even homogeneous
generator image. -/
def gradedLiftMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) :
    (gradedAlgebra A d hd).toGradedAlgebra ⟶ C.toChainDGAlgebra.nonnegativePart :=
  NonnegGradedAlgebra.Adjoin.Even.liftPositiveMap A.toChainDGAlgebra.nonnegativePart
    A.gamma d hd C.gamma g.toGradedHom x

/-- The divided-power graded lift determined by a base map and the image of the even generator. -/
def gradedLift
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) : gradedAlgebra A d hd ⟶ C.toGradedAlgebra :=
  NonnegGradedAlgebra.Adjoin.Even.liftPositiveDP A.toChainDGAlgebra.nonnegativePart
    A.gamma d hd C.gamma g.toGradedHom x

/-- Forgetting divided powers from the arbitrary-positive-even-degree lift recovers its explicit
graded evaluation map. -/
@[simp]
theorem gradedLift_toGradedHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) :
    (gradedLift A d hd g x).toGradedHom = gradedLiftMap A d hd g x := by
  rfl

/-- The arbitrary-positive-even-degree graded lift restricts to the prescribed base map. -/
@[simp]
theorem gradedLiftMap_base
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) :
    NonnegGradedAlgebra.Adjoin.Even.inclusion
        A.toChainDGAlgebra.nonnegativePart d hd ≫ gradedLiftMap A d hd g x =
      g.toGradedHom.toGradedHom := by
  exact NonnegGradedAlgebra.Adjoin.Even.lift_base
    A.toChainDGAlgebra.nonnegativePart d hd g.toGradedHom.toGradedHom
    (NonnegGradedAlgebra.Adjoin.Even.DividedMonomials.ofEvenGamma
      C.toChainDGAlgebra.nonnegativePart C.gamma d hd x)

/-- The explicit graded lift sends every source divided monomial to its canonical target
coefficient. -/
@[simp]
theorem gradedLiftMap_dividedMonomial
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) (i : ℕ) :
    (gradedLiftMap A d hd g x).map (i * (d : ℕ))
      (NonnegGradedAlgebra.Adjoin.Even.dividedMonomial
          A.toChainDGAlgebra.nonnegativePart d i) =
      (NonnegGradedAlgebra.Adjoin.Even.DividedMonomials.ofEvenGamma
        C.toChainDGAlgebra.nonnegativePart C.gamma d hd x).coefficient i := by
  exact NonnegGradedAlgebra.Adjoin.Even.liftPositiveDP_dividedMonomial
    A.toChainDGAlgebra.nonnegativePart A.gamma d hd C.gamma g.toGradedHom x i

/-- The arbitrary-positive-even-degree graded lift sends the adjoined generator to the chosen
homogeneous element. -/
@[simp]
theorem gradedLift_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) :
    (gradedLift A d hd g x).toGradedHom.map d
        (NonnegGradedAlgebra.Adjoin.Even.generator
          A.toChainDGAlgebra.nonnegativePart d) = x := by
  exact NonnegGradedAlgebra.Adjoin.Even.liftPositiveDP_generator
    A.toChainDGAlgebra.nonnegativePart A.gamma d hd C.gamma g.toGradedHom x

/-- The degreewise linear family underlying the relative even-cell lift. -/
def liftLinearMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) :
    ∀ n : ℤ, (chainAlgebra A d hd f hf).toChainDGAlgebra.X n →ₗ[R]
      C.toChainDGAlgebra.X n
  | .ofNat m => (gradedLift A d hd g x).toGradedHom.map m
  | .negSucc _ => 0

/-- The relative lift maps commute with the differentials when the chosen generator image has
the prescribed differential. -/
theorem liftLinearMap_comm
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    ModuleCat.ofHom (liftLinearMap A d hd f hf g x i) ≫ C.toChainDGAlgebra.toChainComplex.d i j =
      (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex.d i j ≫
        ModuleCat.ofHom (liftLinearMap A d hd f hf g x j) := sorry

/-- The chain map underlying the relative even-cell lift. -/
def liftChainMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex ⟶
      C.toChainDGAlgebra.toChainComplex where
  f n := ModuleCat.ofHom (liftLinearMap A d hd f hf g x n)
  comm' := liftLinearMap_comm A d hd f hf g x hx

/-- The relative even-cell lift preserves the homogeneous unit. -/
theorem liftChainMap_one
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (liftChainMap A d hd f hf g x hx).f 0
        (chainAlgebra A d hd f hf).toChainDGAlgebra.one = C.toChainDGAlgebra.one := by
  exact (gradedLift A d hd g x).toGradedHom.map_one

/-- The relative even-cell lift preserves homogeneous multiplication. -/
theorem liftChainMap_mul
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f)
    (n m : ℤ) (a : (chainAlgebra A d hd f hf).toChainDGAlgebra.X n)
    (b : (chainAlgebra A d hd f hf).toChainDGAlgebra.X m) :
    (liftChainMap A d hd f hf g x hx).f (n + m)
        ((chainAlgebra A d hd f hf).toChainDGAlgebra.mul n m a b) =
      C.toChainDGAlgebra.mul n m
        ((liftChainMap A d hd f hf g x hx).f n a)
        ((liftChainMap A d hd f hf g x hx).f m b) := by
  change liftLinearMap A d hd f hf g x (n + m)
      ((chainAlgebra A d hd f hf).toChainDGAlgebra.mul n m a b) =
    C.toChainDGAlgebra.mul n m
      (liftLinearMap A d hd f hf g x n a) (liftLinearMap A d hd f hf g x m b)
  cases n with
  | ofNat n =>
    cases m with
    | ofNat m => exact (gradedLift A d hd g x).toGradedHom.map_mul n m a b
    | negSucc m =>
      haveI := ModuleCat.subsingleton_of_isZero
        ((chainAlgebra A d hd f hf).toChainDGAlgebra.isZero_X_of_neg
          (Int.negSucc m) (by omega))
      have hb : b = 0 := Subsingleton.elim _ _
      subst b
      simp only [map_zero]
  | negSucc n =>
    haveI := ModuleCat.subsingleton_of_isZero
      ((chainAlgebra A d hd f hf).toChainDGAlgebra.isZero_X_of_neg
        (Int.negSucc n) (by omega))
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    simp only [map_zero, LinearMap.zero_apply]

/-- The relative even-cell lift as a chain-DGA homomorphism. -/
def liftChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    ChainDGAlgebra.Hom (chainAlgebra A d hd f hf).toChainDGAlgebra C.toChainDGAlgebra where
  toChainMap := liftChainMap A d hd f hf g x hx
  map_one := liftChainMap_one A d hd f hf g x hx
  map_mul := liftChainMap_mul A d hd f hf g x hx

/-- The relative even-cell chain map preserves divided powers. -/
theorem liftChainHom_map_gamma
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f)
    (n : ℕ)
    (a : (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    (liftChainHom A d hd f hf g x hx).nonnegativePart.evenMap
        ((chainAlgebra A d hd f hf).gamma n a) =
      C.gamma n ((liftChainHom A d hd f hf g x hx).nonnegativePart.evenPositiveMap a) := by
  exact (gradedLift A d hd g x).map_gamma n a

/-- The explicit relative lift from the canonical even cell. -/
def lift
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    chainAlgebra A d hd f hf ⟶ C where
  toChainHom := liftChainHom A d hd f hf g x hx
  map_gamma := liftChainHom_map_gamma A d hd f hf g x hx

/-- Forgetting divided powers from the canonical even-cell lift recovers its explicit chain-DGA
map. -/
@[simp]
theorem lift_toChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (lift A d hd f hf g x hx).toChainHom =
      liftChainHom A d hd f hf g x hx := by
  rfl

/-- In every nonnegative degree, the canonical even-cell lift is the graded lift determined by
the prescribed base map and generator image. -/
@[simp]
theorem lift_apply_ofNat
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f)
    (m : ℕ)
    (a : (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePiece m) :
    (lift A d hd f hf g x hx).toChainHom (m : ℤ) a =
      (gradedLift A d hd g x).toGradedHom.map m a := by
  rfl

/-- The explicit relative lift restricts to the prescribed base map. -/
theorem inclusion_comp_lift
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    inclusion A d hd f hf ≫ lift A d hd f hf g x hx = g := by
  apply DividedPowerChainAlgebra.Hom.ext
  intro n y
  cases n with
  | ofNat m =>
    exact congrArg (fun k ↦ k.map m y) (gradedLiftMap_base A d hd g x)
  | negSucc m =>
    haveI := ModuleCat.subsingleton_of_isZero
      (A.toChainDGAlgebra.isZero_X_of_neg (Int.negSucc m) (by omega))
    have hy : y = 0 := Subsingleton.elim _ _
    subst y
    change (liftLinearMap A d hd f hf g x (Int.negSucc m))
      (inclusionLinearMap A d hd f hf (Int.negSucc m) 0) =
      (g.toChainHom.toChainMap.f (Int.negSucc m)).hom 0
    simp only [map_zero]

/-- The explicit relative lift sends the adjoined generator to the chosen element. -/
theorem lift_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (lift A d hd f hf g x hx).toChainHom d (generator A d hd f hf) = x := by
  exact gradedLift_generator A d hd g x

/-- Maps out of the canonical even cell are determined by the base and generator values. -/
theorem hom_ext
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R}
    (g h : chainAlgebra A d hd f hf ⟶ C)
    (hbase : inclusion A d hd f hf ≫ g = inclusion A d hd f hf ≫ h)
    (hgenerator : g.toChainHom d (generator A d hd f hf) =
      h.toChainHom d (generator A d hd f hf)) : g = h := by
  have hg := NonnegGradedAlgebra.Adjoin.Even.liftPositiveDP_unique
    A.toChainDGAlgebra.nonnegativePart A.gamma d hd C.gamma
    (inclusion A d hd f hf ≫ g).toGradedHom
    (g.toChainHom d (generator A d hd f hf)) g.toGradedHom rfl rfl
  have hh := NonnegGradedAlgebra.Adjoin.Even.liftPositiveDP_unique
    A.toChainDGAlgebra.nonnegativePart A.gamma d hd C.gamma
    (inclusion A d hd f hf ≫ g).toGradedHom
    (g.toChainHom d (generator A d hd f hf)) h.toGradedHom
    (congrArg (fun k ↦ k.toGradedHom) hbase.symm) hgenerator.symm
  have hgraded := hg.trans hh.symm
  apply DividedPowerChainAlgebra.Hom.ext
  intro n y
  cases n with
  | ofNat m =>
    exact congrArg (fun k ↦ k.toGradedHom.map m y) hgraded
  | negSucc m =>
    haveI := ModuleCat.subsingleton_of_isZero
      ((chainAlgebra A d hd f hf).toChainDGAlgebra.isZero_X_of_neg
        (Int.negSucc m) (by omega))
    have hy : y = 0 := Subsingleton.elim _ _
    subst y
    exact (map_zero (g.toChainHom.toChainMap.f _).hom).trans
      (map_zero (h.toChainHom.toChainMap.f _).hom).symm

/-- The canonical even adjoining-variable algebra with its relative cell mapping property. -/
@[stacks 09PM "canonical even one-cell universal property"]
def cell
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    Cell A d f where
  attaching_isCycle := hf
  algebra := chainAlgebra A d hd f hf
  ι := inclusion A d hd f hf
  generator := generator A d hd f hf
  map_generator := differential_generator A d hd f hf
  lift := lift A d hd f hf
  lift_base := inclusion_comp_lift A d hd f hf
  lift_generator := lift_generator A d hd f hf
  hom_ext := hom_ext A d hd f hf

/-- The algebra carried by the canonical even cell is the explicit adjoining-variable chain
algebra. -/
@[simp]
theorem cell_algebra
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (cell A d hd f hf).algebra = chainAlgebra A d hd f hf := by
  rfl

/-- The base map carried by the canonical even cell is the explicit inclusion. -/
@[simp]
theorem cell_ι
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (cell A d hd f hf).ι = inclusion A d hd f hf := by
  rfl

/-- The distinguished element carried by the canonical even cell is the explicit generator. -/
@[simp]
theorem cell_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (cell A d hd f hf).generator = generator A d hd f hf := by
  rfl

/-- The universal lift carried by the canonical even cell is the explicit coefficientwise lift. -/
@[simp]
theorem cell_lift
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (cell A d hd f hf).lift g x hx = lift A d hd f hf g x hx := by
  rfl

/-- The degreewise identity coefficient presentation of the canonical even cell. -/
def pieceEquiv
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePiece m ≃ₗ[R]
      NonnegGradedAlgebra.Adjoin.Even.Piece A.toChainDGAlgebra.nonnegativePart d m :=
  LinearEquiv.refl R _

/-- In coefficient coordinates, the canonical inclusion is the constant coefficient. -/
theorem pieceEquiv_base
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ) (x : A.toChainDGAlgebra.nonnegativePiece m) :
    pieceEquiv A d hd f hf m ((inclusion A d hd f hf).toChainHom m x) =
      DividedPowerChainAlgebra.Adjoin.Even.baseCoeff
        A.toChainDGAlgebra.nonnegativePart d m x := by
  change NonnegGradedAlgebra.Adjoin.Even.baseCoeff
    A.toChainDGAlgebra.nonnegativePart d m x = _
  unfold NonnegGradedAlgebra.Adjoin.Even.baseCoeff baseCoeff
  rw [NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]
  rfl

/-- In coefficient coordinates, the canonical generator is the exponent-one divided
monomial. -/
theorem pieceEquiv_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    pieceEquiv A d hd f hf d (generator A d hd f hf) =
      DividedPowerChainAlgebra.Adjoin.Even.generatorCoeff
        A.toChainDGAlgebra.nonnegativePart d := by
  change NonnegGradedAlgebra.Adjoin.Even.generator
    A.toChainDGAlgebra.nonnegativePart d = _
  unfold NonnegGradedAlgebra.Adjoin.Even.generator
    NonnegGradedAlgebra.Adjoin.Even.dividedMonomial generatorCoeff
  rw [NonnegGradedAlgebra.Adjoin.Implementation.cast_single
    A.toChainDGAlgebra.nonnegativePart (fun i : ℕ ↦ i * (d : ℕ)) (Nat.one_mul (d : ℕ))]
  rw [NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]
  apply congrArg (DFinsupp.single
    (β := fun i : {i : ℕ // i * (d : ℕ) ≤ (d : ℕ)} ↦
      A.toChainDGAlgebra.nonnegativePart.piece ((d : ℕ) - i * (d : ℕ)))
    ⟨1, Implementation.oneWeightLe d⟩)
  exact NonnegGradedAlgebra.Adjoin.Implementation.cast_comp _ _ _ _

/-- The even part of the canonical even cell in divided-monomial coefficient coordinates. -/
def evenEquiv
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePart.evenPart ≃ₗ[R]
      NonnegGradedAlgebra.Adjoin.Even.Coeffs A.toChainDGAlgebra.nonnegativePart :=
  NonnegGradedAlgebra.Adjoin.Even.evenReindex A.toChainDGAlgebra.nonnegativePart d hd

/-- The positive even part of the canonical even cell in divided-monomial coefficient
coordinates. -/
def positiveEvenEquiv
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePart.evenPositivePart ≃ₗ[R]
      NonnegGradedAlgebra.Adjoin.Even.PositiveCoeffs A.toChainDGAlgebra.nonnegativePart :=
  NonnegGradedAlgebra.Adjoin.Even.positiveReindex
    A.toChainDGAlgebra.nonnegativePart d hd d.2

/-- Divided powers on the canonical even cell are the explicit divided-monomial coefficient
formula. -/
theorem gamma_coeff
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (n : ℕ)
    (x : (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    evenEquiv A d hd f hf ((chainAlgebra A d hd f hf).gamma n x) =
      NonnegGradedAlgebra.Adjoin.Even.gamma A.toChainDGAlgebra.nonnegativePart A.gamma n
        (positiveEvenEquiv A d hd f hf x) := by
  exact NonnegGradedAlgebra.Adjoin.Even.evenToCoeffs_extensionGamma
    A.toChainDGAlgebra.nonnegativePart d A.gamma hd n x

/-- Lemma 23.6.8 (09PM) (2): the canonical explicit even one-cell extension. -/
@[stacks 09PM "canonical explicit even one-cell extension"]
def extension
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    Extension A d f where
  toCell := cell A d hd f hf
  degree_even := hd

/-- Forgetting the coefficient presentation from the canonical even extension recovers its
canonical cell. -/
@[simp]
theorem extension_toCell
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (extension A d hd f hf).toCell = cell A d hd f hf := by
  rfl

/-- The canonical explicit extension has the assembled coefficient chain algebra as its owner. -/
@[simp]
theorem extension_algebra
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Even (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (extension A d hd f hf).algebra = chainAlgebra A d hd f hf := by
  rfl

end DividedPowerChainAlgebra.Adjoin.Even
