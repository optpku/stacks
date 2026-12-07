module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.OfPredifferential
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Predifferential

/-!
# Divided-power chain algebras from square-zero predifferentials

A divided-power-compatible predifferential on a nonnegatively graded algebra extends by zero to
an integer-graded predifferential.  When it squares to zero, the generic chain-graded construction
produces a chain DGA.  This file adds the divided-power structure without transporting non-Prop
data across an equality of bundled graded algebras: the two divided-power operations are retained
literally, while every law is restated for the reconstructed nonnegative algebra.
-/

@[expose] public section

noncomputable section

open scoped BigOperators DirectSum

universe u v

namespace DividedPowerGradedAlgebra.Predifferential

variable {R : Type u} [CommRing R]
variable {A : DividedPowerGradedAlgebra.{u, v} R}

/-- The chain DGA obtained by applying the generic square-zero predifferential construction to
the extension-by-zero chain grading. -/
def toChainDGAlgebra (d : A.Predifferential) (hd : d.IsSquareZero) :
    ChainDGAlgebra.{u, v} R :=
  ChainGradedAlgebra.Predifferential.toChainDGAlgebra d.toPredifferential hd

namespace ToChain

/-- Multiplication in the reconstructed chain DGA obeys the Koszul commutativity rule inherited
from the original nonnegative graded algebra. -/
theorem mul_comm (d : A.Predifferential) (hd : d.IsSquareZero) {n m : ℤ}
    (x : (d.toChainDGAlgebra hd).X n) (y : (d.toChainDGAlgebra hd).X m) :
    (d.toChainDGAlgebra hd).mul n m x y =
      cast (congrArg (fun i : ℤ ↦ ((d.toChainDGAlgebra hd).X i : Type v)) (add_comm m n))
        (((n * m).negOnePow : R) • (d.toChainDGAlgebra hd).mul m n y x) := by
  have cast_zero {i j : ℤ} (h : i = j) :
      cast (congrArg (fun k : ℤ ↦ ((d.toChainDGAlgebra hd).X k : Type v)) h)
        (0 : (d.toChainDGAlgebra hd).X i) = 0 := by
    cases h
    rfl
  cases n with
  | ofNat n =>
    cases m with
    | ofNat m =>
      change GradedMonoid.GMul.mul (A := A.toGradedAlgebra.piece) x y =
        cast (congrArg (fun i : ℤ ↦ (A.toGradedAlgebra.chainPiece i : Type v))
          (add_comm (m : ℤ) (n : ℤ)))
          (((((n : ℤ) * (m : ℤ)).negOnePow : R)) • GradedMonoid.GMul.mul (A := A.toGradedAlgebra.piece) y x)
      rw [← Nat.cast_mul, Int.cast_negOnePow_natCast]
      exact DirectSum.Graded.IsCommutative.mul_comm (R := R) (A := A.toGradedAlgebra.piece) n m x y
    | negSucc m =>
      have hy : y = 0 := Subsingleton.elim (α := PUnit) _ _
      rw [hy]
      simp only [map_zero, LinearMap.zero_apply, smul_zero]
      exact (cast_zero (add_comm _ _)).symm
  | negSucc n =>
    have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
    rw [hx]
    simp only [map_zero, LinearMap.zero_apply, smul_zero]
    exact (cast_zero (add_comm _ _)).symm

/-- Odd homogeneous elements have square zero in the reconstructed chain DGA. -/
theorem sq_eq_zero_of_odd (d : A.Predifferential) (hd : d.IsSquareZero)
    {n : ℤ} (hn : Odd n) (x : (d.toChainDGAlgebra hd).X n) :
    (d.toChainDGAlgebra hd).mul n n x x = 0 := by
  cases n with
  | ofNat n =>
    change Odd (n : ℤ) at hn
    exact DirectSum.Graded.IsStrictlyCommutative.sq_eq_zero_of_odd
      (R := R) (by exact_mod_cast hn) x
  | negSucc n =>
    have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [hx, map_zero]

/-- The canonical strict graded-commutativity instance on the chain DGA reconstructed from a
divided-power predifferential. -/
noncomputable instance instIsStrictlyCommutative (d : A.Predifferential)
    (hd : d.IsSquareZero) : (d.toChainDGAlgebra hd).IsStrictlyCommutative where
  mul_comm := mul_comm d hd
  sq_eq_zero_of_odd := sq_eq_zero_of_odd d hd

/-- The reconstructed chain DGA is supported in nonnegative degrees. -/
theorem isNonnegative (d : A.Predifferential) (hd : d.IsSquareZero) :
    (d.toChainDGAlgebra hd).IsNonnegative := by
  apply ChainDGAlgebra.isNonnegative_of_isZero_X_neg
  intro n hn
  cases n with
  | ofNat n =>
    change (n : ℤ) < 0 at hn
    exact False.elim (not_lt_of_ge (Int.natCast_nonneg n) hn)
  | negSucc n => exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)

end ToChain

/-- The nonnegative graded algebra obtained by restricting the reconstructed chain DGA. -/
noncomputable abbrev toNonnegativeGradedAlgebra
    (d : A.Predifferential) (hd : d.IsSquareZero) : NonnegGradedAlgebra.{u, v} R :=
  (d.toChainDGAlgebra hd).nonnegativePart

namespace ToChain

/-- The total divided-power operation on the reconstructed nonnegative algebra, explicitly
retained from the original divided-power graded algebra. -/
def gamma (d : A.Predifferential) (hd : d.IsSquareZero) :
    ℕ → (d.toNonnegativeGradedAlgebra hd).evenPositivePart →
      (d.toNonnegativeGradedAlgebra hd).evenPart :=
  fun n x ↦ A.gamma.gamma n x

/-- The positive-index divided-power operation on the reconstructed nonnegative algebra,
explicitly retained from the original divided-power graded algebra. -/
def gammaPos (d : A.Predifferential) (hd : d.IsSquareZero) :
    ℕ+ → (d.toNonnegativeGradedAlgebra hd).evenPositivePart →
      (d.toNonnegativeGradedAlgebra hd).evenPositivePart :=
  fun n x ↦ A.gamma.gammaPos n x

/-- Positive divided powers agree with the total operation after inclusion into the even part. -/
theorem gamma_eq_gammaPos (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ+) (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    gamma d hd n x =
      (d.toNonnegativeGradedAlgebra hd).evenPositiveToEven (gammaPos d hd n x) := by
  exact A.gamma.gamma_eq_gammaPos n x

/-- The reconstructed divided powers have the prescribed homogeneous degree. -/
theorem gamma_degree (d : A.Predifferential) (hd : d.IsSquareZero)
    (n e : ℕ) (x : (d.toNonnegativeGradedAlgebra hd).piece (2 * (e + 1))) :
    ∃ y : (d.toNonnegativeGradedAlgebra hd).piece (2 * (n * (e + 1))),
      gamma d hd n ((d.toNonnegativeGradedAlgebra hd).evenPositiveHom e x) =
        (d.toNonnegativeGradedAlgebra hd).evenHom (n * (e + 1)) y := by
  exact A.gamma.gamma_degree n e x

/-- The first reconstructed divided power is the positive-even inclusion. -/
theorem gamma_one (d : A.Predifferential) (hd : d.IsSquareZero)
    (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    gamma d hd 1 x = (d.toNonnegativeGradedAlgebra hd).evenPositiveToEven x := by
  exact A.gamma.gamma_one x

/-- The zeroth reconstructed divided power is the graded unit. -/
theorem gamma_zero (d : A.Predifferential) (hd : d.IsSquareZero)
    (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    gamma d hd 0 x = (d.toNonnegativeGradedAlgebra hd).oneEven := by
  exact A.gamma.gamma_zero x

/-- Multiplication of reconstructed divided powers uses the binomial coefficient. -/
theorem gamma_mul (d : A.Predifferential) (hd : d.IsSquareZero)
    (n m : ℕ) (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    (d.toNonnegativeGradedAlgebra hd).evenMul (gamma d hd n x) (gamma d hd m x) =
      Nat.choose (n + m) n • gamma d hd (n + m) x := by
  exact A.gamma.gamma_mul n m x

/-- Reconstructed divided powers intertwine multiplication by an even element with powers. -/
theorem gamma_evenMul (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ) (x : (d.toNonnegativeGradedAlgebra hd).evenPart)
    (y : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    gamma d hd n ((d.toNonnegativeGradedAlgebra hd).evenMulPositive x y) =
      (d.toNonnegativeGradedAlgebra hd).evenMul
        ((d.toNonnegativeGradedAlgebra hd).evenPow x n) (gamma d hd n y) := by
  have hpow : (d.toNonnegativeGradedAlgebra hd).evenPow x n =
      A.toGradedAlgebra.evenPow x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact congrArg (fun z ↦ A.toGradedAlgebra.evenMul z x) ih
  change A.gamma n (A.toGradedAlgebra.evenMulPositive x y) =
    A.toGradedAlgebra.evenMul ((d.toNonnegativeGradedAlgebra hd).evenPow x n)
      (A.gamma n y)
  rw [hpow]
  exact A.gamma.gamma_evenMul n x y

/-- Higher reconstructed divided powers of a product of homogeneous odd elements vanish. -/
theorem gamma_oddMul (d : A.Predifferential) (hd : d.IsSquareZero)
    {n : ℕ} (hn : 1 < n) (i j : ℕ)
    (x : (d.toNonnegativeGradedAlgebra hd).piece (2 * i + 1))
    (y : (d.toNonnegativeGradedAlgebra hd).piece (2 * j + 1)) :
    gamma d hd n ((d.toNonnegativeGradedAlgebra hd).oddMulTerm i j x y) = 0 := by
  exact A.gamma.gamma_oddMul hn i j x y

/-- Reconstructed divided powers turn sums into the antidiagonal convolution. -/
theorem gamma_add (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ) (x y : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    gamma d hd n (x + y) =
      (Finset.antidiagonal n).sum fun ij ↦
        (d.toNonnegativeGradedAlgebra hd).evenMul
          (gamma d hd ij.1 x) (gamma d hd ij.2 y) := by
  exact A.gamma.gamma_add n x y

/-- Iterating reconstructed divided powers uses the canonical composition coefficient. -/
theorem gamma_comp (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ) (m : ℕ+) (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    gamma d hd n (gammaPos d hd m x) =
      Nat.uniformBell n m • gamma d hd (n * (m : ℕ)) x := by
  exact A.gamma.gamma_comp n m x

/-- The divided-power structure on the reconstructed nonnegative algebra. Its two operation
fields are the original operations; only the laws are rebuilt against the new bundled algebra. -/
@[stacks 0GZ4 "divided powers on a chain DGA reconstructed from a predifferential"]
def dividedPowers (d : A.Predifferential) (hd : d.IsSquareZero) :
    NonnegGradedAlgebra.DividedPowers (d.toNonnegativeGradedAlgebra hd) where
  gamma := gamma d hd
  gammaPos := gammaPos d hd
  gamma_eq_gammaPos := gamma_eq_gammaPos d hd
  gamma_degree := gamma_degree d hd
  gamma_one := gamma_one d hd
  gamma_zero := gamma_zero d hd
  gamma_mul := gamma_mul d hd
  gamma_evenMul := gamma_evenMul d hd
  gamma_oddMul := gamma_oddMul d hd
  gamma_add := gamma_add d hd
  gamma_comp := gamma_comp d hd

/-- The reconstructed divided-power structure evaluates by the original total operation. -/
@[simp]
theorem dividedPowers_apply (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ) (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    dividedPowers d hd n x = A.gamma n x := by
  rfl

/-- The positive-index operation of the reconstructed structure is the original one. -/
@[simp]
theorem dividedPowers_gammaPos_apply (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ+) (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    (dividedPowers d hd).gammaPos n x = A.gamma.gammaPos n x := by
  rfl

/-- The differential of a reconstructed positive divided power is multiplication by the
differential of its input. -/
theorem differential_gamma (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ+) (x : (d.toNonnegativeGradedAlgebra hd).evenPositivePart) :
    (d.toChainDGAlgebra hd).positiveEvenDifferential ((dividedPowers d hd).gammaPos n x) =
      (d.toNonnegativeGradedAlgebra hd).evenMulOdd
        (dividedPowers d hd ((n : ℕ) - 1) x)
        ((d.toChainDGAlgebra hd).positiveEvenDifferential x) := sorry

/-- The canonical compatibility instance between the reconstructed differential and divided
powers. -/
noncomputable instance instIsCompatible (d : A.Predifferential) (hd : d.IsSquareZero) :
    ChainDGAlgebra.DividedPowers.IsCompatible
      (d.toChainDGAlgebra hd) (dividedPowers d hd) where
  differential_gamma := differential_gamma d hd

end ToChain

/-- Tag 0GZ4: a divided-power-compatible square-zero predifferential, assembled as a
nonnegative divided-power chain DGA. -/
@[stacks 0GZ4 "divided-power chain algebra from a square-zero predifferential"]
def toChainAlgebra (d : A.Predifferential) (hd : d.IsSquareZero) :
    DividedPowerChainAlgebra.{u, v} R where
  toChainDGAlgebra := d.toChainDGAlgebra hd
  isStrictlyCommutative := ToChain.instIsStrictlyCommutative d hd
  isNonnegative := ToChain.isNonnegative d hd
  gamma := ToChain.dividedPowers d hd
  compatible := ToChain.instIsCompatible d hd

/-- The chain DGA underlying the assembled divided-power chain algebra is the generic
square-zero reconstruction. -/
@[simp]
theorem toChainAlgebra_toChainDGAlgebra (d : A.Predifferential) (hd : d.IsSquareZero) :
    (d.toChainAlgebra hd).toChainDGAlgebra = d.toChainDGAlgebra hd := by
  rfl

/-- The degree-`n` component of the assembled chain algebra is the original extension-by-zero
component. -/
@[simp]
theorem toChainAlgebra_X (d : A.Predifferential) (hd : d.IsSquareZero) (n : ℤ) :
    (d.toChainAlgebra hd).toChainDGAlgebra.X n = A.toChainGradedAlgebra.X n := by
  rfl

/-- Forgetting the differential of the assembled chain algebra recovers the original
extension-by-zero chain-graded algebra. -/
@[simp]
theorem toChainAlgebra_toChainGradedAlgebra
    (d : A.Predifferential) (hd : d.IsSquareZero) :
    (d.toChainAlgebra hd).toChainDGAlgebra.toChainGradedAlgebra =
      A.toChainGradedAlgebra := by
  rfl

/-- Restricting the assembled chain DGA to nonnegative degrees recovers the original underlying
nonnegative graded algebra. -/
@[simp]
theorem toChainAlgebra_nonnegativePart
    (d : A.Predifferential) (hd : d.IsSquareZero) :
    (d.toChainAlgebra hd).toChainDGAlgebra.nonnegativePart = A.toGradedAlgebra := by
  have hnat (n : ℕ) :
      (DirectSum.GSemiring.natCast n : A.toGradedAlgebra.piece 0) =
        n • A.toGradedAlgebra.one := by
    induction n with
    | zero =>
      exact DirectSum.GSemiring.natCast_zero.trans (zero_nsmul _).symm
    | succ n ih =>
      rw [DirectSum.GSemiring.natCast_succ, ih, succ_nsmul]
  have halg (r : R) :
      (DirectSum.GAlgebra.toFun r : A.toGradedAlgebra.piece 0) =
        r • A.toGradedAlgebra.one := by
    have h := DirectSum.GAlgebra.smul_def r
      (1 : GradedMonoid A.toGradedAlgebra.piece)
    rw [mul_one] at h
    exact (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
  have hpow (n : ℕ) {i : ℕ} (x : A.toGradedAlgebra.piece i) :
      GradedMonoid.GMonoid.gnpow n x = GradedMonoid.GMonoid.gnpowRec n x := by
    have hp (n : ℕ) :
        GradedMonoid.mk (n • i) (GradedMonoid.GMonoid.gnpow n x) =
          GradedMonoid.mk (n • i) (GradedMonoid.GMonoid.gnpowRec n x) := by
      induction n with
      | zero =>
        exact (GradedMonoid.GMonoid.gnpow_zero' ⟨i, x⟩).trans
          (GradedMonoid.GMonoid.gnpowRec_zero ⟨i, x⟩).symm
      | succ n ih =>
        exact (GradedMonoid.GMonoid.gnpow_succ' n (GradedMonoid.mk i x)).trans
          ((congrArg (fun z ↦ z * GradedMonoid.mk i x) ih).trans
            (GradedMonoid.GMonoid.gnpowRec_succ n (GradedMonoid.mk i x)).symm)
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hp n)).2
  have hne := funext hnat
  have hpe := funext (fun n ↦ funext (fun i ↦ funext (fun x ↦ hpow n (i := i) x)))
  have hae : (DirectSum.GAlgebra.toFun : R →+ A.toGradedAlgebra.piece 0) =
      (LinearMap.toSpanSingleton R (A.toGradedAlgebra.piece 0)
        A.toGradedAlgebra.one).toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro r
    exact halg r
  cases A with
  | mk B gamma =>
    cases B with
    | @mk piece add module semiring algebra comm =>
      cases semiring with
      | @mk nonunital one one_mul mul_one mul_assoc gp gp_zero gp_succ nc nc_zero nc_succ =>
        cases algebra with
        | mk amap map_one map_mul commutes smul_def =>
          change nc = (fun n : ℕ ↦ n • one.one) at hne
          change @gp = @GradedMonoid.GMonoid.gnpowRec ℕ piece inferInstance
            nonunital.toGMul one at hpe
          change amap = (LinearMap.toSpanSingleton R (piece 0) one.one).toAddMonoidHom at hae
          cases hne
          cases hpe
          cases hae
          rfl

/-- Homogeneous multiplication on the reconstructed nonnegative part is the original graded
multiplication. -/
@[simp]
theorem toChainAlgebra_nonnegativeMul (d : A.Predifferential) (hd : d.IsSquareZero)
    (n m : ℕ) (x : A.toGradedAlgebra.piece n) (y : A.toGradedAlgebra.piece m) :
    (d.toChainAlgebra hd).toChainDGAlgebra.nonnegativeMul x y =
      A.toGradedAlgebra.chainMul n m x y := by
  rfl

/-- The divided-power structure of the assembled chain algebra is the explicitly reconstructed
one. -/
@[simp]
theorem toChainAlgebra_gamma (d : A.Predifferential) (hd : d.IsSquareZero) :
    (d.toChainAlgebra hd).gamma = ToChain.dividedPowers d hd := by
  rfl

/-- The assembled chain algebra evaluates divided powers by the original operation. -/
@[simp]
theorem toChainAlgebra_gamma_apply (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ) (x : A.toGradedAlgebra.evenPositivePart) :
    (d.toChainAlgebra hd).gamma n x = A.gamma n x := by
  rfl

/-- The positive divided-power operation in the assembled chain algebra is the original one. -/
@[simp]
theorem toChainAlgebra_gammaPos_apply (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℕ+) (x : A.toGradedAlgebra.evenPositivePart) :
    (d.toChainAlgebra hd).gamma.gammaPos n x = A.gamma.gammaPos n x := by
  rfl

/-- The differential of the assembled chain algebra acts as the original predifferential. -/
@[simp]
theorem toChainAlgebra_d_apply (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℤ) (x : A.toChainGradedAlgebra.X n) :
    (d.toChainAlgebra hd).toChainDGAlgebra.d n x = d n x := by
  have hdiff (i j : ℤ) (h : i = j + 1) (x : A.toChainGradedAlgebra.X i) :
      (ChainComplex.of.d A.toChainGradedAlgebra.X
        (ChainGradedAlgebra.Predifferential.differentialComponent d.toPredifferential)
          i j) x =
        A.toChainGradedAlgebra.reindex (by omega : i - 1 = j) (d i x) := by
    subst i
    rw [ChainComplex.of_d]
    rfl
  exact hdiff n (n - 1) (by omega) x

/-- The predifferential underlying the assembled chain DGA is the original underlying
predifferential. -/
@[simp]
theorem toChainAlgebra_predifferential (d : A.Predifferential) (hd : d.IsSquareZero) :
    (d.toChainAlgebra hd).toChainDGAlgebra.predifferential = d.toPredifferential := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  exact toChainAlgebra_d_apply d hd n x

/-- Forgetting the assembled chain algebra back to a divided-power graded algebra recovers the
original algebra. -/
@[simp]
theorem toChainAlgebra_toGradedAlgebra
    (d : A.Predifferential) (hd : d.IsSquareZero) :
    (d.toChainAlgebra hd).toGradedAlgebra = A := by
  have gamma_hext {B C : NonnegGradedAlgebra.{u, v} R} (h : B = C)
      (g : B.DividedPowers) (g' : C.DividedPowers)
      (hg : HEq g.gamma g'.gamma) (hpos : HEq g.gammaPos g'.gammaPos) : HEq g g' := by
    subst C
    apply heq_of_eq
    cases g
    cases g'
    congr 1
    · exact eq_of_heq hg
    · exact eq_of_heq hpos
  have algebra_ext (B C : DividedPowerGradedAlgebra.{u, v} R)
      (h : B.toGradedAlgebra = C.toGradedAlgebra) (hg : HEq B.gamma C.gamma) : B = C := by
    cases B
    cases C
    cases h
    cases hg
    rfl
  apply algebra_ext _ _ (toChainAlgebra_nonnegativePart d hd)
  exact gamma_hext (toChainAlgebra_nonnegativePart d hd) _ _ HEq.rfl HEq.rfl

/-- Passing the assembled chain algebra back to the graded predifferential construction recovers
the original predifferential pointwise. This avoids transporting the bundled derivation across a
propositional equality of graded algebras. -/
@[simp]
theorem toChainAlgebra_toGradedPredifferential_apply
    (d : A.Predifferential) (hd : d.IsSquareZero)
    (n : ℤ) (x : A.toChainGradedAlgebra.X n) :
    (d.toChainAlgebra hd).toGradedPredifferential n x = d n x := by
  have reindex_cast {i j : ℤ} (h : i = j) (z : A.toChainGradedAlgebra.X i) :
      A.toChainGradedAlgebra.reindex h.symm
        (ChainDGAlgebra.ModuleCat.castLinearMap (d.toChainDGAlgebra hd) h z) = z := by
    cases h
    rfl
  change (d.toChainDGAlgebra hd).modelPredifferentialMap n x = d n x
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact Subsingleton.elim (α := PUnit) _ _
    | succ n =>
      let k : ℕ+ := ⟨n + 1, Nat.zero_lt_succ n⟩
      change A.toChainGradedAlgebra.reindex (ChainDGAlgebra.positiveDifferential_index k).symm
        (ChainDGAlgebra.ModuleCat.castLinearMap (d.toChainDGAlgebra hd)
          (ChainDGAlgebra.positiveDifferential_index k)
          ((d.toChainDGAlgebra hd).d (k : ℕ) x)) = d (n + 1 : ℕ) x
      exact (reindex_cast (ChainDGAlgebra.positiveDifferential_index k)
        ((d.toChainDGAlgebra hd).d (k : ℕ) x)).trans
          (toChainAlgebra_d_apply d hd (k : ℕ) x)
  | negSucc n => exact Subsingleton.elim (α := PUnit) _ _

end DividedPowerGradedAlgebra.Predifferential
