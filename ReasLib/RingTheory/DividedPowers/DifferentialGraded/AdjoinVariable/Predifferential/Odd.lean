module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.OfPredifferential
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers

/-!
# The predifferential for adjoining an odd variable

This file constructs the odd adjoining-variable differential on homogeneous coefficient
families.  Its computational core is independent of divided powers: for a positive degree `d`,
a family of base differentials `D`, and `f` in degree `d - 1`, it sends

`x T` to `D(x) T + (-1) ^ deg(x) (x * f)`.

The finite-support sum, exponent reindexing, degree casts, and Koszul sign are all explicit.
The second half specializes the construction to a divided-power chain algebra, proves the
derivation, divided-power, and square-zero laws propositionally, and assembles the canonical
odd cell and its universal lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory ChainGradedAlgebra
open scoped DirectSum

universe u v

namespace NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential

variable {R : Type u} [CommRing R]

/-- The exponent-one index in an output coefficient piece whenever its weight is admissible. -/
def oneIndex (d : ℕ+) (m : ℕ) (h : (d : ℕ) ≤ m) :
    {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m} :=
  NonnegGradedAlgebra.Adjoin.Odd.oneIndexOfLE d h

/-- Extract the base coefficient from an exponent-zero monomial. -/
def constantCoefficient (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+) {m : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m})
    (x : A.piece (m - (i : ℕ) * (d : ℕ))) (hi : (i : ℕ) = 0) : A.piece m :=
  A.pieceCast
    ((congrArg (fun q : ℕ ↦ m - q * (d : ℕ)) hi).trans <|
      (congrArg (fun q : ℕ ↦ m - q) (Nat.zero_mul (d : ℕ))).trans <|
        Nat.sub_zero m) x

/-- Extract the base coefficient multiplying `T` from an exponent-one monomial. -/
def variableCoefficient (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+) {m : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m})
    (x : A.piece (m - (i : ℕ) * (d : ℕ))) (hi : (i : ℕ) ≠ 0) :
    A.piece (m - (d : ℕ)) :=
  A.pieceCast
    ((congrArg (fun q : Fin 2 ↦ m - (q : ℕ) * (d : ℕ))
      (Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
        congrArg (fun q : ℕ ↦ m - q) (Nat.one_mul (d : ℕ))) x

/-- The differential of a constant coefficient, inserted back at exponent zero. -/
def constantTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (x : A.piece (m + 1)) : Piece A d m :=
  baseCoeff A d m <|
    A.pieceCast (Nat.add_one_sub_one m)
      (D ⟨m + 1, Nat.zero_lt_succ m⟩ x)

/-- The `D(x) T` summand in the differential of an exponent-one monomial. -/
def variableTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (x : A.piece ((m + 1) - (d : ℕ))) : Piece A d m :=
  if h : (d : ℕ) ≤ m then
    DFinsupp.single (oneIndex d m h) <|
      A.pieceCast
        (((congrArg (fun q : ℕ ↦ q - 1) (Nat.succ_sub h)).trans <|
          Nat.add_one_sub_one (m - (d : ℕ))).trans <|
            congrArg (fun q : ℕ ↦ m - q) (Nat.one_mul (d : ℕ)).symm) <|
        D ⟨(m + 1) - (d : ℕ), tsub_pos_of_lt (Nat.lt_succ_of_le h)⟩ x
  else 0

/-- The signed attaching product `(-1) ^ deg(x) (x * f)`, reindexed to total degree `m`. -/
def attachingProduct (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (h : (d : ℕ) ≤ m + 1)
    (x : A.piece ((m + 1) - (d : ℕ))) : A.piece m :=
  (-1 : R) ^ ((m + 1) - (d : ℕ)) •
    A.pieceCast
      ((add_tsub_assoc_of_le (Nat.one_le_iff_ne_zero.mpr d.2.ne')
          ((m + 1) - (d : ℕ))).symm.trans <|
        (congrArg (fun q : ℕ ↦ q - 1) (Nat.sub_add_cancel h)).trans <|
          Nat.add_one_sub_one m) (GradedMonoid.GMul.mul x f)

/-- The signed attaching-product summand, inserted at exponent zero. -/
def attachingTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (h : (d : ℕ) ≤ m + 1)
    (x : A.piece ((m + 1) - (d : ℕ))) : Piece A d m :=
  baseCoeff A d m (attachingProduct A d f m h x)

/-- The differential of one odd-variable coefficient monomial.  Exponent zero uses the base
differential; exponent one is exactly `D(x) T + (-1) ^ deg(x) (x * f)`. -/
def monomial (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m + 1})
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) : Piece A d m :=
  if hi : (i : ℕ) = 0 then
    constantTerm A d D m (constantCoefficient A d i x hi)
  else
    variableTerm A d D m (variableCoefficient A d i x hi) +
      attachingTerm A d f m
        (Eq.mp
          (congrArg (fun q : ℕ ↦ q ≤ m + 1) <|
            (congrArg (fun q : Fin 2 ↦ (q : ℕ) * (d : ℕ))
              (Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
                Nat.one_mul (d : ℕ)) i.property)
        (variableCoefficient A d i x hi)

/-- Apply the odd coefficient differential by summing its explicit monomial formula over the
finite support. -/
def apply (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (z : Piece A d (m + 1)) : Piece A d m :=
  NonnegGradedAlgebra.Adjoin.Implementation.sum z fun i x ↦ monomial A d D f m i x

set_option backward.isDefEq.respectTransparency false in
private theorem monomial_zero (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m + 1}) :
    monomial A d D f m i 0 = 0 := by
  have hD : ∀ n : ℕ+, D n 0 = 0 := fun n ↦ (D n).map_zero
  have hz : ∀ n, baseCoeff A d n 0 = 0 := fun n ↦ (baseMap A d n).map_zero
  unfold monomial
  split_ifs with hi
  · simp only [constantTerm, constantCoefficient, hD, map_zero, hz]
  · simp only [variableCoefficient, map_zero, variableTerm, attachingTerm, attachingProduct,
      DirectSum.GNonUnitalNonAssocSemiring.zero_mul, smul_zero, hz, add_zero, hD]
    split_ifs <;> simp only [hD, map_zero, DFinsupp.single_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem monomial_add (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m + 1})
    (x y : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) :
    monomial A d D f m i (x + y) =
      monomial A d D f m i x + monomial A d D f m i y := by
  have hD : ∀ (n : ℕ+) (a b : A.piece n), D n (a + b) = D n a + D n b :=
    fun n a b ↦ (D n).map_add a b
  unfold monomial
  split_ifs with hi
  · simp only [constantTerm, constantCoefficient, hD, map_add, baseCoeff_add]
  · unfold variableTerm
    split_ifs <;>
      simp only [variableCoefficient, constantCoefficient, constantTerm, attachingTerm,
        attachingProduct, hD, map_add, baseCoeff_add, DFinsupp.single_add,
        DirectSum.GNonUnitalNonAssocSemiring.add_mul, smul_add, zero_add]
    all_goals ac_rfl

set_option backward.isDefEq.respectTransparency false in
private theorem monomial_smul (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m + 1})
    (r : R) (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) :
    monomial A d D f m i (r • x) = r • monomial A d D f m i x := by
  have hD : ∀ (n : ℕ+) (a : A.piece n), D n (r • a) = r • D n a :=
    fun n a ↦ (D n).map_smul r a
  have hm (n : ℕ) (a : A.piece n) :
      GradedMonoid.GMul.mul (r • a) f = r • GradedMonoid.GMul.mul a f :=
    congrArg (fun l : A.piece ((d : ℕ) - 1) →ₗ[R] A.piece (n + ((d : ℕ) - 1)) ↦ l f)
      ((DirectSum.gMulLHom R A.piece).map_smul r a)
  unfold monomial
  split_ifs with hi
  · simp only [constantTerm, constantCoefficient, hD, map_smul, baseCoeff_smul]
  · unfold variableTerm
    split_ifs <;>
      simp only [variableCoefficient, attachingTerm, attachingProduct, hD, map_smul,
        baseCoeff_smul, DFinsupp.single_smul, hm ((m + 1) - (d : ℕ)), smul_add, smul_zero, zero_add,
        smul_comm ((-1 : R) ^ ((m + 1) - (d : ℕ))) r]

/-- The explicit coefficient differential preserves addition. -/
theorem apply_add (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (x y : Piece A d (m + 1)) :
    apply A d D f m (x + y) = apply A d D f m x + apply A d D f m y := by
  unfold apply
  exact NonnegGradedAlgebra.Adjoin.Implementation.sum_add_index x y (monomial A d D f m)
    (monomial_zero A d D f m) (monomial_add A d D f m)

/-- The explicit coefficient differential preserves scalar multiplication. -/
theorem apply_smul (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (r : R) (x : Piece A d (m + 1)) :
    apply A d D f m (r • x) = r • apply A d D f m x := by
  classical
  unfold apply
  simp only [NonnegGradedAlgebra.Adjoin.Implementation.sum_eq]
  change (DFinsupp.mapRange (fun _ xi ↦ r • xi) (fun _ ↦ smul_zero r) x).sum
    (monomial A d D f m) = r • x.sum (monomial A d D f m)
  rw [DFinsupp.sum_mapRange_index (monomial_zero A d D f m), DFinsupp.smul_sum]
  congr 1
  funext i xi
  exact monomial_smul A d D f m i r xi

/-- Tag 09PM: the degree-lowering linear map on odd-variable coefficient pieces. -/
@[stacks 09PM "explicit odd coefficient differential"]
def map (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) : Piece A d (m + 1) →ₗ[R] Piece A d m where
  toFun := apply A d D f m
  map_add' := apply_add A d D f m
  map_smul' := apply_smul A d D f m

/-- The coefficient differential on a single monomial is the explicit monomial formula. -/
@[simp]
theorem map_single (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m + 1})
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) :
    map A d D f m (DFinsupp.single i x) = monomial A d D f m i x := by
  classical
  change apply A d D f m (DFinsupp.single i x) = _
  unfold apply
  exact NonnegGradedAlgebra.Adjoin.Implementation.sum_single_index
    (β := fun i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m + 1} ↦
      A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) (M := Piece A d m) i x (monomial A d D f m)
    (monomial_zero A d D f m i)

set_option backward.isDefEq.respectTransparency false in
/-- On constants the coefficient differential is the base differential. -/
theorem map_baseMap (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (x : A.piece (m + 1)) :
    map A d D f m (baseMap A d (m + 1) x) = constantTerm A d D m x := by
  change map A d D f m (baseCoeff A d (m + 1) x) = _
  unfold baseCoeff
  rw [map_single]
  simp [monomial, zeroIndex, constantCoefficient,
    NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]

set_option backward.isDefEq.respectTransparency false in
/-- On variable coefficients the two terms are the base differential and attaching product. -/
theorem map_variableMap (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (h : (d : ℕ) ≤ m + 1)
    (x : A.piece ((m + 1) - (d : ℕ))) :
    map A d D f m (variableMap A d h x) =
      variableTerm A d D m x + attachingTerm A d f m h x := by
  unfold variableMap
  rw [LinearMap.comp_apply, DFinsupp.lsingle_apply, map_single]
  simp [monomial, oneIndexOfLE, variableCoefficient,
    NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The variable part of the base differential contributes no constant coefficient. -/
theorem baseProjection_variableTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (x : A.piece ((m + 1) - (d : ℕ))) :
    baseProjection A d m (variableTerm A d D m x) = 0 := by
  unfold variableTerm
  split_ifs with h
  · unfold baseProjection
    erw [LinearMap.comp_apply, DFinsupp.lapply_apply,
      DFinsupp.single_eq_of_ne (zeroIndex_ne_oneIndexOfLE d h), map_zero]
  · exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- In degree one, projecting the variable term recovers the preceding base differential. -/
theorem variableProjection_variableTerm_one (A : NonnegGradedAlgebra.{u, v} R)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (hm : 1 ≤ m) (x : A.piece ((m + 1) - 1)) :
    variableProjection A 1 hm (variableTerm A 1 D m x) =
      D ⟨m, lt_of_lt_of_le Nat.zero_lt_one hm⟩ x := by
  unfold variableProjection variableTerm
  erw [dif_pos hm]
  erw [LinearMap.comp_apply, DFinsupp.lapply_apply, DFinsupp.single_eq_same]
  simp [NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]

end NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential

namespace DividedPowerChainAlgebra.Adjoin.Odd

variable {R : Type u} [CommRing R]

/-- The divided-power graded algebra obtained by adjoining an exterior variable in degree `d`. -/
def gradedAlgebra (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ)) : DividedPowerGradedAlgebra.{u, v} R :=
  NonnegGradedAlgebra.Adjoin.Odd.dpAlgebra A.toChainDGAlgebra.nonnegativePart d A.gamma hd

/-- The positive-degree differential family on the base nonnegative graded algebra. -/
def baseDifferential (A : DividedPowerChainAlgebra.{u, v} R) :
    ∀ n : ℕ+, A.toChainDGAlgebra.nonnegativePart.piece n →ₗ[R]
      A.toChainDGAlgebra.nonnegativePart.piece ((n : ℕ) - 1) :=
  fun n ↦ A.toChainDGAlgebra.nonnegativeDifferential n

/-- The explicit coefficient differential specialized to the differential and attaching element
of a divided-power chain algebra. -/
def coefficientDifferential (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (m : ℕ) :
    NonnegGradedAlgebra.Adjoin.Odd.Piece A.toChainDGAlgebra.nonnegativePart d (m + 1) →ₗ[R]
      NonnegGradedAlgebra.Adjoin.Odd.Piece A.toChainDGAlgebra.nonnegativePart d m :=
  NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.map
    A.toChainDGAlgebra.nonnegativePart d (baseDifferential A) f m

namespace CoefficientDifferential

set_option backward.isDefEq.respectTransparency false in
/-- For a degree-one odd variable, the constant coefficient of the differential is the base
differential plus the signed attaching product of the variable coefficient. -/
@[stacks 0GZ6 "constant coefficient of the degree-one odd differential"]
theorem baseProjection_one (A : DividedPowerChainAlgebra.{u, v} R)
    (f : A.toChainDGAlgebra.nonnegativePiece 0) (m : ℕ)
    (x : NonnegGradedAlgebra.Adjoin.Odd.Piece
      A.toChainDGAlgebra.nonnegativePart 1 (m + 1)) :
    NonnegGradedAlgebra.Adjoin.Odd.baseProjection
        A.toChainDGAlgebra.nonnegativePart 1 m
        (coefficientDifferential A (1 : ℕ+) f m x) =
      A.toChainDGAlgebra.nonnegativePart.pieceCast (Nat.add_one_sub_one m)
          (A.toChainDGAlgebra.nonnegativeDifferential
            ⟨m + 1, Nat.zero_lt_succ m⟩
            (NonnegGradedAlgebra.Adjoin.Odd.baseProjection
              A.toChainDGAlgebra.nonnegativePart 1 (m + 1) x)) +
        NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.attachingProduct
          A.toChainDGAlgebra.nonnegativePart (1 : ℕ+) f m
            (Nat.succ_le_succ (Nat.zero_le m))
            (NonnegGradedAlgebra.Adjoin.Odd.variableProjection
              A.toChainDGAlgebra.nonnegativePart 1
                (Nat.succ_le_succ (Nat.zero_le m)) x) := by
  let B := A.toChainDGAlgebra.nonnegativePart
  let h : (1 : ℕ) ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hx := NonnegGradedAlgebra.Adjoin.Odd.combine_split B 1 h x
  change NonnegGradedAlgebra.Adjoin.Odd.baseMap B 1 (m + 1)
      (NonnegGradedAlgebra.Adjoin.Odd.baseProjection B 1 (m + 1) x) +
    NonnegGradedAlgebra.Adjoin.Odd.variableMap B 1 h
      (NonnegGradedAlgebra.Adjoin.Odd.variableProjection B 1 h x) = x at hx
  conv_lhs => rw [← hx]
  unfold coefficientDifferential
  erw [map_add, NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.map_baseMap B 1 (baseDifferential A) f m,
    NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.map_variableMap B 1 (baseDifferential A) f m h,
    map_add, map_add,
    NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.baseProjection_variableTerm B 1 (baseDifferential A) m,
    zero_add]
  change NonnegGradedAlgebra.Adjoin.Odd.baseProjection B 1 m
      (NonnegGradedAlgebra.Adjoin.Odd.baseMap B 1 m _) +
    NonnegGradedAlgebra.Adjoin.Odd.baseProjection B 1 m
      (NonnegGradedAlgebra.Adjoin.Odd.baseMap B 1 m _) = _
  rw [NonnegGradedAlgebra.Adjoin.Odd.baseProjection_baseMap,
    NonnegGradedAlgebra.Adjoin.Odd.baseProjection_baseMap]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- For a degree-one odd variable, the variable coefficient of the differential is the base
differential of the preceding variable coefficient. -/
@[stacks 0GZ6 "variable coefficient of the degree-one odd differential"]
theorem variableProjection_one (A : DividedPowerChainAlgebra.{u, v} R)
    (f : A.toChainDGAlgebra.nonnegativePiece 0) (m : ℕ) (hm : 1 ≤ m)
    (x : NonnegGradedAlgebra.Adjoin.Odd.Piece
      A.toChainDGAlgebra.nonnegativePart 1 (m + 1)) :
    NonnegGradedAlgebra.Adjoin.Odd.variableProjection
        A.toChainDGAlgebra.nonnegativePart 1 hm
        (coefficientDifferential A (1 : ℕ+) f m x) =
      A.toChainDGAlgebra.nonnegativeDifferential
          ⟨m, lt_of_lt_of_le Nat.zero_lt_one hm⟩
          (NonnegGradedAlgebra.Adjoin.Odd.variableProjection
            A.toChainDGAlgebra.nonnegativePart 1
              (Nat.succ_le_succ (Nat.zero_le m)) x) := by
  let B := A.toChainDGAlgebra.nonnegativePart
  let h : (1 : ℕ) ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hx := NonnegGradedAlgebra.Adjoin.Odd.combine_split B 1 h x
  change NonnegGradedAlgebra.Adjoin.Odd.baseMap B 1 (m + 1)
      (NonnegGradedAlgebra.Adjoin.Odd.baseProjection B 1 (m + 1) x) +
    NonnegGradedAlgebra.Adjoin.Odd.variableMap B 1 h
      (NonnegGradedAlgebra.Adjoin.Odd.variableProjection B 1 h x) = x at hx
  conv_lhs => rw [← hx]
  unfold coefficientDifferential
  erw [map_add, NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.map_baseMap B 1 (baseDifferential A) f m,
    NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.map_variableMap B 1 (baseDifferential A) f m h,
    map_add, map_add]
  change NonnegGradedAlgebra.Adjoin.Odd.variableProjection B 1 hm
      (NonnegGradedAlgebra.Adjoin.Odd.baseMap B 1 m _) +
    (NonnegGradedAlgebra.Adjoin.Odd.variableProjection B 1 hm
      (NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.variableTerm B 1 _ m _) +
    NonnegGradedAlgebra.Adjoin.Odd.variableProjection B 1 hm
      (NonnegGradedAlgebra.Adjoin.Odd.baseMap B 1 m _)) = _
  rw [NonnegGradedAlgebra.Adjoin.Odd.variableProjection_baseMap,
    NonnegGradedAlgebra.Adjoin.Odd.variableProjection_baseMap,
    zero_add, add_zero,
    NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential.variableProjection_variableTerm_one]
  rfl


end CoefficientDifferential

/-- The positive natural-degree component of the odd adjoining-variable predifferential. -/
def positivePredifferentialMap (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (m : ℕ) :
    (gradedAlgebra A d hd).toChainGradedAlgebra.X (m + 1 : ℕ) →ₗ[R]
      (gradedAlgebra A d hd).toChainGradedAlgebra.X (((m + 1 : ℕ) : ℤ) + (-1)) :=
  ((gradedAlgebra A d hd).toChainGradedAlgebra.reindex
    (Int.add_neg_cancel_right (m : ℤ) 1).symm).comp (coefficientDifferential A d f m)

/-- The explicit degree-`-1` homogeneous map on the odd adjoining-variable algebra. -/
def predifferentialMap (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    HomogeneousMap (gradedAlgebra A d hd).toChainGradedAlgebra (-1)
  | .ofNat 0 => 0
  | .ofNat (m + 1) => positivePredifferentialMap A d hd f m
  | .negSucc _ => 0

/-- The explicit odd coefficient map satisfies the graded Leibniz rule. -/
theorem predifferentialMap_mem (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    predifferentialMap A d hd f ∈
      derivationSubmodule (gradedAlgebra A d hd).toChainGradedAlgebra (-1) := sorry

/-- The odd adjoining-variable coefficient map bundled as a graded predifferential. -/
def predifferential (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    ChainGradedAlgebra.Predifferential (gradedAlgebra A d hd).toChainGradedAlgebra :=
  ⟨predifferentialMap A d hd f, predifferentialMap_mem A d hd f⟩

/-- The odd adjoining-variable predifferential preserves the transported divided powers. -/
theorem predifferential_preservesDP (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    (gradedAlgebra A d hd).PreservesDP (predifferential A d hd f) := sorry

/-- Tag 0GZ4: the divided-power-compatible predifferential for adjoining an odd variable with
`dT = f`. -/
@[stacks 0GZ4 "odd adjoining-variable predifferential"]
def toGradedPredifferential (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) :
    (gradedAlgebra A d hd).Predifferential where
  toPredifferential := predifferential A d hd f
  preservesDP := predifferential_preservesDP A d hd f

/-- The odd adjoining-variable predifferential squares to zero when the attaching element is a
cycle. -/
theorem toGradedPredifferential_isSquareZero
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (toGradedPredifferential A d hd f).IsSquareZero := sorry

/-- Lemma 23.6.8 (09PM) (1): the explicit odd adjoining-variable predifferential assembled as a
divided-power chain algebra. -/
@[stacks 09PM "explicit odd adjoining-variable chain algebra"]
def chainAlgebra (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+)
    (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    DividedPowerChainAlgebra.{u, v} R :=
  (toGradedPredifferential A d hd f).toChainAlgebra
    (toGradedPredifferential_isSquareZero A d hd f hf)

/-- The assembled chain algebra has the canonical odd divided-power graded algebra underneath. -/
@[simp]
theorem chainAlgebra_toGradedAlgebra
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toGradedAlgebra = gradedAlgebra A d hd := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On positive coefficient degrees, the assembled chain differential is the explicit
coefficient differential. -/
@[simp]
theorem chainAlgebra_d_apply
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ)
    (x : NonnegGradedAlgebra.Adjoin.Odd.Piece
      A.toChainDGAlgebra.nonnegativePart d (m + 1)) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativeDifferential
        ⟨m + 1, Nat.zero_lt_succ m⟩ x =
      coefficientDifferential A d f m x := by
  let x' : (gradedAlgebra A d hd).toChainGradedAlgebra.X ((m : ℤ) + 1) := x
  have hidx : ((m : ℤ) + 1) - 1 = (m : ℤ) := by omega
  change cast (congrArg (fun j : ℤ ↦
      ((gradedAlgebra A d hd).toChainGradedAlgebra.X j : Type v)) hidx)
    ((ChainComplex.of.d (gradedAlgebra A d hd).toChainGradedAlgebra.X
      (ChainGradedAlgebra.Predifferential.differentialComponent (predifferential A d hd f))
      ((m : ℤ) + 1) (((m : ℤ) + 1) - 1)) x') = _
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  rw [hidx, ChainComplex.of_d]
  change HEq
    ((gradedAlgebra A d hd).toChainGradedAlgebra.reindex
      (Int.add_neg_cancel_right (m : ℤ) 1)
      ((gradedAlgebra A d hd).toChainGradedAlgebra.reindex
        (Int.add_neg_cancel_right (m : ℤ) 1).symm (coefficientDifferential A d f m x)))
    (coefficientDifferential A d f m x)
  have hcancel {i j : ℤ} (h : i = j)
      (y : (gradedAlgebra A d hd).toChainGradedAlgebra.X j) :
      (gradedAlgebra A d hd).toChainGradedAlgebra.reindex h
        ((gradedAlgebra A d hd).toChainGradedAlgebra.reindex h.symm y) = y := by
    cases h
    rfl
  exact heq_of_eq (hcancel _ _)

/-- The degreewise linear family underlying the canonical base inclusion. -/
def inclusionLinearMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    ∀ n : ℤ, A.toChainDGAlgebra.X n →ₗ[R]
      (chainAlgebra A d hd f hf).toChainDGAlgebra.X n
  | .ofNat m => NonnegGradedAlgebra.Adjoin.Odd.baseMap
      A.toChainDGAlgebra.nonnegativePart d m
  | .negSucc _ => 0

/-- The explicit base-inclusion maps commute with the chain differentials. -/
theorem inclusionLinearMap_comm
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    ModuleCat.ofHom (inclusionLinearMap A d hd f hf i) ≫
        (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex.d i j =
      A.toChainDGAlgebra.toChainComplex.d i j ≫
        ModuleCat.ofHom (inclusionLinearMap A d hd f hf j) := sorry

/-- The chain map underlying the canonical inclusion of the base algebra. -/
def inclusionChainMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    A.toChainDGAlgebra.toChainComplex ⟶
      (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex where
  f n := ModuleCat.ofHom (inclusionLinearMap A d hd f hf n)
  comm' := inclusionLinearMap_comm A d hd f hf

/-- The canonical inclusion preserves the homogeneous unit. -/
theorem inclusionChainMap_one
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (inclusionChainMap A d hd f hf).f 0 A.toChainDGAlgebra.one =
      (chainAlgebra A d hd f hf).toChainDGAlgebra.one := by
  exact NonnegGradedAlgebra.Adjoin.Odd.baseMap_one
    A.toChainDGAlgebra.nonnegativePart d

/-- The canonical inclusion preserves homogeneous multiplication. -/
theorem inclusionChainMap_mul
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (n m : ℤ) (x : A.toChainDGAlgebra.X n) (y : A.toChainDGAlgebra.X m) :
    (inclusionChainMap A d hd f hf).f (n + m) (A.toChainDGAlgebra.mul n m x y) =
      (chainAlgebra A d hd f hf).toChainDGAlgebra.mul n m
        ((inclusionChainMap A d hd f hf).f n x)
        ((inclusionChainMap A d hd f hf).f m y) := by
  cases n with
  | ofNat n =>
    cases m with
    | ofNat m =>
      exact NonnegGradedAlgebra.Adjoin.Odd.baseMap_mul
        A.toChainDGAlgebra.nonnegativePart d n m x y
    | negSucc m =>
      haveI := ModuleCat.subsingleton_of_isZero
        (A.toChainDGAlgebra.isZero_X_of_neg (.negSucc m) (by omega))
      have hy : y = 0 := Subsingleton.elim _ _
      subst y
      simp only [map_zero]
  | negSucc n =>
    haveI := ModuleCat.subsingleton_of_isZero
      (A.toChainDGAlgebra.isZero_X_of_neg (.negSucc n) (by omega))
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    simp only [map_zero, LinearMap.zero_apply]

/-- The canonical base inclusion as a chain-DGA homomorphism. -/
def inclusionChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    ChainDGAlgebra.Hom A.toChainDGAlgebra (chainAlgebra A d hd f hf).toChainDGAlgebra where
  toChainMap := inclusionChainMap A d hd f hf
  map_one := inclusionChainMap_one A d hd f hf
  map_mul := inclusionChainMap_mul A d hd f hf

/-- The canonical base inclusion preserves divided powers. -/
theorem inclusionChainHom_map_gamma
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (n : ℕ) (x : A.toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    (inclusionChainHom A d hd f hf).nonnegativePart.evenMap (A.gamma n x) =
      (chainAlgebra A d hd f hf).gamma n
        ((inclusionChainHom A d hd f hf).nonnegativePart.evenPositiveMap x) := by
  exact (NonnegGradedAlgebra.Adjoin.Odd.inclusionDP
    A.toChainDGAlgebra.nonnegativePart d A.gamma hd).map_gamma n x

/-- The canonical inclusion of the base divided-power chain algebra. -/
def inclusion
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    A ⟶ chainAlgebra A d hd f hf where
  toChainHom := inclusionChainHom A d hd f hf
  map_gamma := inclusionChainHom_map_gamma A d hd f hf

/-- Forgetting divided powers from the canonical inclusion recovers its explicit chain-DGA
map. -/
@[simp]
theorem inclusion_toChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (inclusion A d hd f hf).toChainHom = inclusionChainHom A d hd f hf := by
  rfl

/-- In every nonnegative degree, the canonical inclusion is the explicit constant-coefficient
map. -/
@[simp]
theorem inclusion_apply_ofNat
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ) (x : A.toChainDGAlgebra.nonnegativePiece m) :
    (inclusion A d hd f hf).toChainHom (m : ℤ) x =
      NonnegGradedAlgebra.Adjoin.Odd.baseMap
        A.toChainDGAlgebra.nonnegativePart d m x := by
  rfl

/-- The canonical adjoined generator in degree `d`. -/
def generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePiece d :=
  NonnegGradedAlgebra.Adjoin.Odd.generator A.toChainDGAlgebra.nonnegativePart d

/-- The canonical generator satisfies `dT = f` after the base inclusion. -/
theorem differential_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativeDifferential d
        (generator A d hd f hf) =
      (inclusion A d hd f hf).toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f := sorry

/-- The divided-power graded lift determined by a base map and the image of the odd generator. -/
def gradedLift
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d) : gradedAlgebra A d hd ⟶ C.toGradedAlgebra :=
  NonnegGradedAlgebra.Adjoin.Odd.liftDP A.toChainDGAlgebra.nonnegativePart d A.gamma hd
    C.gamma g.toGradedHom x

/-- The degreewise linear family underlying the relative odd-cell lift. -/
def liftLinearMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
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
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    ModuleCat.ofHom (liftLinearMap A d hd f hf g x i) ≫ C.toChainDGAlgebra.toChainComplex.d i j =
      (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex.d i j ≫
        ModuleCat.ofHom (liftLinearMap A d hd f hf g x j) := sorry

/-- The chain map underlying the relative odd-cell lift. -/
def liftChainMap
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.toChainComplex ⟶
      C.toChainDGAlgebra.toChainComplex where
  f n := ModuleCat.ofHom (liftLinearMap A d hd f hf g x n)
  comm' := liftLinearMap_comm A d hd f hf g x hx

/-- The relative odd-cell lift preserves the homogeneous unit. -/
theorem liftChainMap_one
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (liftChainMap A d hd f hf g x hx).f 0
        (chainAlgebra A d hd f hf).toChainDGAlgebra.one = C.toChainDGAlgebra.one := by
  exact (gradedLift A d hd g x).toGradedHom.map_one

/-- The relative odd-cell lift preserves homogeneous multiplication. -/
theorem liftChainMap_mul
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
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
  cases n with
  | ofNat n =>
    cases m with
    | ofNat m => exact (gradedLift A d hd g x).toGradedHom.map_mul n m a b
    | negSucc m =>
      have hb : b = 0 := Subsingleton.elim (α := PUnit) _ _
      subst b
      simp only [map_zero]
  | negSucc n =>
    have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
    subst a
    simp only [map_zero, LinearMap.zero_apply]

/-- The relative odd-cell lift as a chain-DGA homomorphism. -/
def liftChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    ChainDGAlgebra.Hom (chainAlgebra A d hd f hf).toChainDGAlgebra C.toChainDGAlgebra where
  toChainMap := liftChainMap A d hd f hf g x hx
  map_one := liftChainMap_one A d hd f hf g x hx
  map_mul := liftChainMap_mul A d hd f hf g x hx

/-- The relative odd-cell chain map preserves divided powers. -/
theorem liftChainHom_map_gamma
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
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

/-- The explicit relative lift from the canonical odd cell. -/
def lift
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    chainAlgebra A d hd f hf ⟶ C where
  toChainHom := liftChainHom A d hd f hf g x hx
  map_gamma := liftChainHom_map_gamma A d hd f hf g x hx

/-- Forgetting divided powers from the canonical odd-cell lift recovers its explicit chain-DGA
map. -/
@[simp]
theorem lift_toChainHom
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (lift A d hd f hf g x hx).toChainHom =
      liftChainHom A d hd f hf g x hx := by
  rfl

/-- In every nonnegative degree, the canonical odd-cell lift is the graded lift determined by
the prescribed base map and generator image. -/
@[simp]
theorem lift_apply_ofNat
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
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
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    inclusion A d hd f hf ≫ lift A d hd f hf g x hx = g := by
  apply DividedPowerChainAlgebra.Hom.ext
  intro n a
  cases n with
  | ofNat m =>
    exact congrArg (fun k ↦ k.toGradedHom.map m a)
      (NonnegGradedAlgebra.Adjoin.Odd.inclusionDP_comp_liftDP
        A.toChainDGAlgebra.nonnegativePart d A.gamma hd C.gamma g.toGradedHom x)
  | negSucc n =>
    haveI := ModuleCat.subsingleton_of_isZero
      (A.toChainDGAlgebra.isZero_X_of_neg (.negSucc n) (by omega))
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact (map_zero _).trans (map_zero _).symm

/-- The explicit relative lift sends the adjoined generator to the chosen element. -/
theorem lift_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (lift A d hd f hf g x hx).toChainHom d (generator A d hd f hf) = x := by
  exact NonnegGradedAlgebra.Adjoin.Odd.liftDP_generator
    A.toChainDGAlgebra.nonnegativePart d A.gamma hd C.gamma g.toGradedHom x

/-- Maps out of the canonical odd cell are determined by the base and generator values. -/
theorem hom_ext
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R}
    (g h : chainAlgebra A d hd f hf ⟶ C)
    (hbase : inclusion A d hd f hf ≫ g = inclusion A d hd f hf ≫ h)
    (hgenerator : g.toChainHom d (generator A d hd f hf) =
      h.toChainHom d (generator A d hd f hf)) : g = h := by
  have hgraded : g.toGradedHom.toGradedHom = h.toGradedHom.toGradedHom := by
    apply NonnegGradedAlgebra.Adjoin.Odd.hom_ext
      A.toChainDGAlgebra.nonnegativePart d hd
    · exact congrArg (fun k ↦ k.toGradedHom.toGradedHom) hbase
    · exact hgenerator
  apply DividedPowerChainAlgebra.Hom.ext
  intro n a
  cases n with
  | ofNat m => exact congrArg (fun k ↦ k.map m a) hgraded
  | negSucc n =>
    have ha : a = 0 := Subsingleton.elim (α := PUnit) _ _
    subst a
    exact (map_zero _).trans (map_zero _).symm

/-- The canonical odd adjoining-variable algebra with its relative cell mapping property. -/
@[stacks 09PM "canonical odd one-cell universal property"]
def cell
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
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

/-- The algebra carried by the canonical odd cell is the explicit adjoining-variable chain
algebra. -/
@[simp]
theorem cell_algebra
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (cell A d hd f hf).algebra = chainAlgebra A d hd f hf := by
  rfl

/-- The base map carried by the canonical odd cell is the explicit inclusion. -/
@[simp]
theorem cell_ι
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (cell A d hd f hf).ι = inclusion A d hd f hf := by
  rfl

/-- The distinguished element carried by the canonical odd cell is the explicit generator. -/
@[simp]
theorem cell_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (cell A d hd f hf).generator = generator A d hd f hf := by
  rfl

/-- The universal lift carried by the canonical odd cell is the explicit coefficientwise lift. -/
@[simp]
theorem cell_lift
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    {C : DividedPowerChainAlgebra.{u, v} R} (g : A ⟶ C)
    (x : C.toChainDGAlgebra.nonnegativePiece d)
    (hx : C.toChainDGAlgebra.nonnegativeDifferential d x =
      g.toChainHom (((d : ℕ) - 1 : ℕ) : ℤ) f) :
    (cell A d hd f hf).lift g x hx = lift A d hd f hf g x hx := by
  rfl

/-- The degreewise identity coefficient presentation of the canonical odd cell. -/
def pieceEquiv
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePiece m ≃ₗ[R]
      NonnegGradedAlgebra.Adjoin.Odd.Piece A.toChainDGAlgebra.nonnegativePart d m :=
  LinearEquiv.refl R _

/-- In coefficient coordinates, the canonical inclusion is the constant coefficient. -/
theorem pieceEquiv_base
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (m : ℕ) (x : A.toChainDGAlgebra.nonnegativePiece m) :
    pieceEquiv A d hd f hf m ((inclusion A d hd f hf).toChainHom m x) =
      DividedPowerChainAlgebra.Adjoin.Odd.baseCoeff
        A.toChainDGAlgebra.nonnegativePart d m x := by
  change NonnegGradedAlgebra.Adjoin.Odd.baseMap
    A.toChainDGAlgebra.nonnegativePart d m x = _
  unfold NonnegGradedAlgebra.Adjoin.Odd.baseMap
    NonnegGradedAlgebra.Adjoin.Odd.baseCoeff baseCoeff
  rw [NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]
  rfl

/-- In coefficient coordinates, the canonical generator is the exponent-one vector. -/
theorem pieceEquiv_generator
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    pieceEquiv A d hd f hf d (generator A d hd f hf) =
      DividedPowerChainAlgebra.Adjoin.Odd.generatorCoeff
        A.toChainDGAlgebra.nonnegativePart d := by
  change NonnegGradedAlgebra.Adjoin.Odd.generator _ _ = _
  unfold NonnegGradedAlgebra.Adjoin.Odd.generator generatorCoeff
  rw [NonnegGradedAlgebra.Adjoin.Implementation.pieceCast_apply]
  rfl

/-- The even part of the canonical odd cell in parity coefficient coordinates. -/
def evenEquiv
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePart.evenPart ≃ₗ[R]
      NonnegGradedAlgebra.Adjoin.Odd.Coeffs A.toChainDGAlgebra.nonnegativePart :=
  NonnegGradedAlgebra.Adjoin.Odd.evenReindex A.toChainDGAlgebra.nonnegativePart d hd

/-- The positive even part of the canonical odd cell in parity coefficient coordinates. -/
def positiveEvenEquiv
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePart.evenPositivePart ≃ₗ[R]
      NonnegGradedAlgebra.Adjoin.Odd.PositiveCoeffs A.toChainDGAlgebra.nonnegativePart :=
  NonnegGradedAlgebra.Adjoin.Odd.positiveReindex A.toChainDGAlgebra.nonnegativePart d hd

/-- Divided powers on the canonical odd cell are the explicit parity coefficient formula. -/
theorem gamma_coeff
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f)
    (n : ℕ)
    (x : (chainAlgebra A d hd f hf).toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    evenEquiv A d hd f hf ((chainAlgebra A d hd f hf).gamma n x) =
      NonnegGradedAlgebra.Adjoin.Odd.gamma A.toChainDGAlgebra.nonnegativePart A.gamma n
        (positiveEvenEquiv A d hd f hf x) := by
  exact (NonnegGradedAlgebra.Adjoin.Odd.evenReindex
    A.toChainDGAlgebra.nonnegativePart d hd).apply_symm_apply _

/-- Lemma 23.6.8 (09PM) (1): the canonical explicit odd one-cell extension. -/
@[stacks 09PM "canonical explicit odd one-cell extension"]
def extension
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    Extension A d f where
  toCell := cell A d hd f hf
  degree_odd := hd

/-- Forgetting the coefficient presentation from the canonical odd extension recovers its
canonical cell. -/
@[simp]
theorem extension_toCell
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (extension A d hd f hf).toCell = cell A d hd f hf := by
  rfl

/-- The canonical explicit extension has the assembled coefficient chain algebra as its owner. -/
@[simp]
theorem extension_algebra
    (A : DividedPowerChainAlgebra.{u, v} R) (d : ℕ+) (hd : Odd (d : ℕ))
    (f : A.toChainDGAlgebra.nonnegativePiece ((d : ℕ) - 1)) (hf : IsCycle A d f) :
    (extension A d hd f hf).algebra = chainAlgebra A d hd f hf := by
  rfl

end DividedPowerChainAlgebra.Adjoin.Odd
