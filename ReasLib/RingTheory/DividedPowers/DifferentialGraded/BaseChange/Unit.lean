module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Semilinear

/-!
# The canonical unit into a divided-power chain-DGA base change

An explicit base-change model determines a canonical semilinear map from the source: in a
nonnegative degree it sends `x` to the image of `1 ⊗ₜ x` under the recorded homogeneous
identification, and in a negative degree it is the zero map between the supported-zero pieces.
The construction depends on the supplied model and never chooses one from an existence theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uS uA uB

namespace DividedPowerChainAlgebra

variable {R : Type uR} {S : Type uS}
variable [CommRing R] [CommRing S] [Algebra R S]

namespace BaseChange

variable {A : DividedPowerChainAlgebra.{uR, uA} R}

/-- The pure-tensor formula defining the scalar-extension unit preserves addition. -/
theorem unitPiece_add (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x y : A.toChainDGAlgebra.nonnegativePiece n) :
    X.pieceIso n (1 ⊗ₜ[R] (x + y)) =
      X.pieceIso n (1 ⊗ₜ[R] x) + X.pieceIso n (1 ⊗ₜ[R] y) := by
  simp only [TensorProduct.tmul_add, map_add]

/-- The pure-tensor formula defining the scalar-extension unit is semilinear along
`algebraMap R S`. -/
theorem unitPiece_smul (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ) (r : R)
    (x : A.toChainDGAlgebra.nonnegativePiece n) :
    X.pieceIso n (1 ⊗ₜ[R] (r • x)) =
      algebraMap R S r • X.pieceIso n (1 ⊗ₜ[R] x) := by
  rw [← (X.pieceIso n).map_smul, TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul]
  simp [Algebra.smul_def]

/-- The canonical semilinear map from a natural-degree source piece into an explicit
scalar-extension model. -/
@[stacks 09PL "homogeneous scalar-extension unit"]
def unitPiece (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ) :
    A.toChainDGAlgebra.nonnegativePiece n →ₛₗ[algebraMap R S]
      X.algebra.toChainDGAlgebra.nonnegativePiece n where
  toFun := fun x ↦ X.pieceIso n (1 ⊗ₜ[R] x)
  map_add' := X.unitPiece_add n
  map_smul' := X.unitPiece_smul n

/-- Evaluation of the homogeneous scalar-extension unit is the recorded image of the pure
tensor `1 ⊗ₜ x`. -/
@[simp]
theorem unitPiece_apply (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePiece n) :
    X.unitPiece n x = X.pieceIso n (1 ⊗ₜ[R] x) := rfl

/-- The homogeneous scalar-extension unit sends the source unit to the target unit. -/
@[simp]
theorem unitPiece_one (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) :
    X.unitPiece 0 A.toChainDGAlgebra.one =
      X.algebra.toChainDGAlgebra.one := by
  change X.pieceIso 0 (1 ⊗ₜ[R] A.toChainDGAlgebra.one) = _
  exact X.map_one

/-- The homogeneous scalar-extension unit preserves multiplication in natural degrees. -/
@[simp]
theorem unitPiece_mul (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n m : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePiece n)
    (y : A.toChainDGAlgebra.nonnegativePiece m) :
    X.unitPiece (n + m) (A.toChainDGAlgebra.nonnegativeMul x y) =
      X.algebra.toChainDGAlgebra.nonnegativeMul
        (X.unitPiece n x) (X.unitPiece m y) := by
  change X.pieceIso (n + m) (1 ⊗ₜ[R] A.toChainDGAlgebra.nonnegativeMul x y) =
    X.algebra.toChainDGAlgebra.nonnegativeMul
      (X.pieceIso n (1 ⊗ₜ[R] x)) (X.pieceIso m (1 ⊗ₜ[R] y))
  simpa only [one_mul] using X.map_mul n m (1 : S) (1 : S) x y

/-- The homogeneous scalar-extension unit commutes with the differential from a positive
natural degree. -/
@[simp]
theorem unitPiece_d (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ+)
    (x : A.toChainDGAlgebra.nonnegativePiece n) :
    X.algebra.toChainDGAlgebra.nonnegativeDifferential n (X.unitPiece n x) =
      X.unitPiece ((n : ℕ) - 1)
        (A.toChainDGAlgebra.nonnegativeDifferential n x) := by
  change X.algebra.toChainDGAlgebra.nonnegativeDifferential n
      (X.pieceIso n (1 ⊗ₜ[R] x)) =
    X.pieceIso ((n : ℕ) - 1)
      (1 ⊗ₜ[R] A.toChainDGAlgebra.nonnegativeDifferential n x)
  exact X.map_d n (1 : S) x

/-- The homogeneous scalar-extension unit preserves divided powers on every positive-even
piece. -/
@[simp]
theorem unitPiece_gammaPiece (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n d : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePiece (2 * (d + 1))) :
    X.algebra.gamma.gammaPiece n d (X.unitPiece (2 * (d + 1)) x) =
      X.unitPiece (2 * (n * (d + 1))) (A.gamma.gammaPiece n d x) := by
  change X.algebra.gamma.gammaPiece n d
      (X.pieceIso (2 * (d + 1)) (1 ⊗ₜ[R] x)) =
    X.pieceIso (2 * (n * (d + 1)))
      (1 ⊗ₜ[R] A.gamma.gammaPiece n d x)
  simpa only [one_pow] using X.map_gamma n d (1 : S) x

/-- A negative homogeneous source piece is a zero object by the source's nonnegative
support. -/
theorem source_isZero_negSucc (A : DividedPowerChainAlgebra.{uR, uA} R) (n : ℕ) :
    IsZero (A.toChainDGAlgebra.X (.negSucc n)) := by
  exact A.toChainDGAlgebra.isZero_X_of_neg _ (by omega)

/-- A negative homogeneous target piece is a zero object by the base-change model's
nonnegative support. -/
theorem target_isZero_negSucc (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ) :
    IsZero (X.algebra.toChainDGAlgebra.X (.negSucc n)) := by
  exact X.algebra.toChainDGAlgebra.isZero_X_of_neg _ (by omega)

/-- Every semilinear map out of a negative source piece is the zero map. -/
theorem negSuccMap_eq_zero (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (f : A.toChainDGAlgebra.X (.negSucc n) →ₛₗ[algebraMap R S]
      X.algebra.toChainDGAlgebra.X (.negSucc n)) :
    f = 0 := by
  ext x
  letI : Subsingleton (A.toChainDGAlgebra.X (.negSucc n)) :=
    ModuleCat.subsingleton_of_isZero (source_isZero_negSucc A n)
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  simp

/-- The degreewise scalar-extension unit on all integer degrees.  Natural degrees use
`unitPiece`; negative degrees use the explicit zero semilinear map between supported-zero
pieces. -/
def unitMap (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) : ∀ i : ℤ,
    A.toChainDGAlgebra.X i →ₛₗ[algebraMap R S] X.algebra.toChainDGAlgebra.X i
  | .ofNat n => X.unitPiece n
  | .negSucc _ => 0

/-- In a natural degree, the integer-graded scalar-extension unit is `unitPiece`. -/
@[simp]
theorem unitMap_ofNat (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ) :
    X.unitMap n = X.unitPiece n := rfl

/-- In a negative degree, the integer-graded scalar-extension unit is the zero semilinear map. -/
@[simp]
theorem unitMap_negSucc (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ) :
    X.unitMap (.negSucc n) = 0 := rfl

/-- The integer-graded scalar-extension unit has the pure-tensor formula in every natural
degree. -/
@[simp]
theorem unitMap_apply_ofNat (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePiece n) :
    X.unitMap n x = X.pieceIso n (1 ⊗ₜ[R] x) := rfl

/-- The integer-graded scalar-extension unit vanishes pointwise in every negative degree. -/
@[simp]
theorem unitMap_apply_negSucc (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x : A.toChainDGAlgebra.X (.negSucc n)) :
    X.unitMap (.negSucc n) x = 0 := rfl

/-- The integer-graded scalar-extension unit commutes with the chain differential. -/
theorem unitMap_d (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℤ)
    (x : A.toChainDGAlgebra.X n) :
    X.unitMap (n - 1) (A.toChainDGAlgebra.d n x) =
      X.algebra.toChainDGAlgebra.d n (X.unitMap n x) := by
  cases n with
  | ofNat n =>
      cases n with
      | zero =>
          letI : Subsingleton (X.algebra.toChainDGAlgebra.X (0 - 1)) :=
            ModuleCat.subsingleton_of_isZero
              (X.algebra.toChainDGAlgebra.isZero_X_of_neg _ (by omega))
          exact Subsingleton.elim _ _
      | succ n =>
          change X.unitMap (((n + 1 : ℕ) : ℤ) - 1)
              (A.toChainDGAlgebra.d (n + 1 : ℕ) x) =
            X.algebra.toChainDGAlgebra.d (n + 1 : ℕ) (X.unitMap (n + 1 : ℕ) x)
          have hidx : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
          have hcast {i j : ℤ} (h : i = j) (z : A.toChainDGAlgebra.X i) :
              X.unitMap j (ChainDGAlgebra.ModuleCat.castLinearMap A.toChainDGAlgebra h z) =
                ChainDGAlgebra.ModuleCat.castLinearMap X.algebra.toChainDGAlgebra h
                  (X.unitMap i z) := by
            subst j
            rfl
          have h := (X.unitPiece_d ⟨n + 1, Nat.succ_pos n⟩ x).symm
          change X.unitMap n
              (ChainDGAlgebra.ModuleCat.castLinearMap A.toChainDGAlgebra hidx
                (A.toChainDGAlgebra.d (n + 1 : ℕ) x)) =
            ChainDGAlgebra.ModuleCat.castLinearMap X.algebra.toChainDGAlgebra hidx
              (X.algebra.toChainDGAlgebra.d (n + 1 : ℕ) (X.unitMap (n + 1 : ℕ) x)) at h
          rw [hcast] at h
          have h' := congrArg
            (ChainDGAlgebra.ModuleCat.castLinearMap X.algebra.toChainDGAlgebra hidx.symm) h
          simpa only [ChainDGAlgebra.ModuleCat.castLinearMap, LinearMap.coe_mk,
            AddHom.coe_mk, cast_cast, cast_eq] using h'
  | negSucc n =>
      letI : Subsingleton (X.algebra.toChainDGAlgebra.X (Int.negSucc n - 1)) :=
        ModuleCat.subsingleton_of_isZero
          (X.algebra.toChainDGAlgebra.isZero_X_of_neg _ (by omega))
      exact Subsingleton.elim _ _

/-- The integer-graded scalar-extension unit preserves the homogeneous unit. -/
theorem unitMap_one (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) :
    X.unitMap 0 A.toChainDGAlgebra.one =
      X.algebra.toChainDGAlgebra.one := by
  change X.unitPiece 0 A.toChainDGAlgebra.one = _
  exact X.unitPiece_one

/-- The integer-graded scalar-extension unit preserves homogeneous multiplication. -/
theorem unitMap_mul (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n m : ℤ)
    (x : A.toChainDGAlgebra.X n) (y : A.toChainDGAlgebra.X m) :
    X.unitMap (n + m) (A.toChainDGAlgebra.mul n m x y) =
      X.algebra.toChainDGAlgebra.mul n m (X.unitMap n x) (X.unitMap m y) := by
  cases n with
  | ofNat n =>
      cases m with
      | ofNat m =>
          let hsum : (n : ℤ) + (m : ℤ) = ((n + m : ℕ) : ℤ) :=
            ChainDGAlgebra.ofNat_add n m
          have hmap (z : A.toChainDGAlgebra.X ((n : ℤ) + (m : ℤ))) :
              X.unitMap ((n : ℤ) + (m : ℤ)) z =
                ChainDGAlgebra.ModuleCat.castLinearMap
                  X.algebra.toChainDGAlgebra hsum.symm
                  (X.unitPiece (n + m)
                    (ChainDGAlgebra.ModuleCat.castLinearMap A.toChainDGAlgebra hsum z)) := by
            cases hsum
            rfl
          calc
            X.unitMap ((n : ℤ) + (m : ℤ))
                (A.toChainDGAlgebra.mul (n : ℤ) (m : ℤ) x y) =
                ChainDGAlgebra.ModuleCat.castLinearMap
                  X.algebra.toChainDGAlgebra hsum.symm
                  (X.unitPiece (n + m)
                    (ChainDGAlgebra.ModuleCat.castLinearMap A.toChainDGAlgebra hsum
                      (A.toChainDGAlgebra.mul (n : ℤ) (m : ℤ) x y))) := hmap _
            _ = ChainDGAlgebra.ModuleCat.castLinearMap
                  X.algebra.toChainDGAlgebra hsum.symm
                  (X.algebra.toChainDGAlgebra.nonnegativeMul
                    (X.unitPiece n x) (X.unitPiece m y)) := by
              have hmul :
                  ChainDGAlgebra.ModuleCat.castLinearMap A.toChainDGAlgebra hsum
                      (A.toChainDGAlgebra.mul (n : ℤ) (m : ℤ) x y) =
                    A.toChainDGAlgebra.nonnegativeMul x y := rfl
              rw [hmul, X.unitPiece_mul]
            _ = X.algebra.toChainDGAlgebra.mul (n : ℤ) (m : ℤ)
                  (X.unitPiece n x) (X.unitPiece m y) := by
              simp [ChainDGAlgebra.nonnegativeMul,
                ChainDGAlgebra.ModuleCat.castLinearMap, LinearMap.coe_mk,
                AddHom.coe_mk, cast_cast, cast_eq]
              rfl
      | negSucc m =>
          letI : Subsingleton (A.toChainDGAlgebra.X (.negSucc m)) :=
            ModuleCat.subsingleton_of_isZero (source_isZero_negSucc A m)
          have hy : y = 0 := Subsingleton.elim _ _
          subst y
          simp [unitMap]
  | negSucc n =>
      letI : Subsingleton (A.toChainDGAlgebra.X (.negSucc n)) :=
        ModuleCat.subsingleton_of_isZero (source_isZero_negSucc A n)
      have hx : x = 0 := Subsingleton.elim _ _
      subst x
      simp [unitMap]

/-- The underlying semilinear chain-DGA homomorphism of the scalar-extension unit. -/
def unitChainHom (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) :
    ChainDGAlgebra.SemilinearHom (algebraMap R S) A.toChainDGAlgebra
      X.algebra.toChainDGAlgebra where
  map := X.unitMap
  map_d := X.unitMap_d
  map_one := X.unitMap_one
  map_mul := X.unitMap_mul

/-- The semilinear chain-DGA unit acts degreewise by `unitMap`. -/
@[simp]
theorem unitChainHom_apply (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℤ)
    (x : A.toChainDGAlgebra.X n) :
    X.unitChainHom n x = X.unitMap n x := rfl

/-- The semilinear chain-DGA unit preserves the total divided-power operations. -/
theorem unitChainHom_map_gamma (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePart.evenPositivePart) :
    Semilinear.evenMap X.unitChainHom (A.gamma n x) =
      X.algebra.gamma n (Semilinear.evenPositiveMap X.unitChainHom x) := by
  let E := Semilinear.evenMap X.unitChainHom
  let P := Semilinear.evenPositiveMap X.unitChainHom
  have he (d : ℕ) (y : A.toChainDGAlgebra.nonnegativePart.piece (2 * d)) :
      E (A.toChainDGAlgebra.nonnegativePart.evenHom d y) =
        X.algebra.toChainDGAlgebra.nonnegativePart.evenHom d (X.unitPiece (2 * d) y) := by
    change DirectSum.map
        (fun e ↦ (X.unitPiece (2 * e)).toAddMonoidHom) (DirectSum.of _ d y) =
      DirectSum.of _ d (X.unitPiece (2 * d) y)
    exact DirectSum.map_of (fun e ↦ (X.unitPiece (2 * e)).toAddMonoidHom) d y
  have hp (d : ℕ) (y : A.toChainDGAlgebra.nonnegativePart.piece (2 * (d + 1))) :
      P (A.toChainDGAlgebra.nonnegativePart.evenPositiveHom d y) =
        X.algebra.toChainDGAlgebra.nonnegativePart.evenPositiveHom d
          (X.unitPiece (2 * (d + 1)) y) := by
    change DirectSum.map
        (fun e ↦ (X.unitPiece (2 * (e + 1))).toAddMonoidHom) (DirectSum.of _ d y) =
      DirectSum.of _ d (X.unitPiece (2 * (d + 1)) y)
    exact DirectSum.map_of (fun e ↦ (X.unitPiece (2 * (e + 1))).toAddMonoidHom) d y
  have hcast {i j : ℕ} (h : i = j) (y : A.toChainDGAlgebra.nonnegativePart.piece i) :
      X.unitPiece j (A.toChainDGAlgebra.nonnegativePart.pieceCast h y) =
        X.algebra.toChainDGAlgebra.nonnegativePart.pieceCast h (X.unitPiece i y) := by
    subst j
    rfl
  have hm (y z : A.toChainDGAlgebra.nonnegativePart.evenPart) :
      E (A.toChainDGAlgebra.nonnegativePart.evenMul y z) =
        X.algebra.toChainDGAlgebra.nonnegativePart.evenMul (E y) (E z) := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      induction z using DirectSum.induction_on with
      | zero => simp
      | of j z =>
        change E (A.toChainDGAlgebra.nonnegativePart.evenMul
            (A.toChainDGAlgebra.nonnegativePart.evenHom i y)
            (A.toChainDGAlgebra.nonnegativePart.evenHom j z)) =
          X.algebra.toChainDGAlgebra.nonnegativePart.evenMul
            (E (A.toChainDGAlgebra.nonnegativePart.evenHom i y))
            (E (A.toChainDGAlgebra.nonnegativePart.evenHom j z))
        rw [he, he]
        simp only [NonnegGradedAlgebra.evenMul, NonnegGradedAlgebra.evenHom,
          DirectSum.toModule_lof, LinearMap.flip_apply, NonnegGradedAlgebra.evenMulTermMap,
          LinearMap.compr₂_apply, LinearMap.comp_apply]
        change E (A.toChainDGAlgebra.nonnegativePart.evenHom (i + j)
            (A.toChainDGAlgebra.nonnegativePart.pieceCast _
              (A.toChainDGAlgebra.nonnegativeMul y z))) =
          X.algebra.toChainDGAlgebra.nonnegativePart.evenHom (i + j)
            (X.algebra.toChainDGAlgebra.nonnegativePart.pieceCast _
              (X.algebra.toChainDGAlgebra.nonnegativeMul
                (X.unitPiece (2 * i) y) (X.unitPiece (2 * j) z)))
        rw [he, hcast, X.unitPiece_mul]
      | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw
    | add y z hy hz =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hy hz
  have hgA (k d : ℕ)
      (y : A.toChainDGAlgebra.nonnegativePart.piece (2 * (d + 1))) :
      A.gamma k (A.toChainDGAlgebra.nonnegativePart.evenPositiveHom d y) =
        A.toChainDGAlgebra.nonnegativePart.evenHom (k * (d + 1))
          (A.gamma.gammaPiece k d y) := by
    obtain ⟨z, hz⟩ := A.gamma.gamma_degree k d y
    have hpiece : A.gamma.gammaPiece k d y = z := by
      unfold NonnegGradedAlgebra.DividedPowers.gammaPiece
      rw [hz]
      simp [NonnegGradedAlgebra.evenHom]
    rw [hpiece]
    exact hz
  have hgB (k d : ℕ)
      (y : X.algebra.toChainDGAlgebra.nonnegativePart.piece (2 * (d + 1))) :
      X.algebra.gamma k (X.algebra.toChainDGAlgebra.nonnegativePart.evenPositiveHom d y) =
        X.algebra.toChainDGAlgebra.nonnegativePart.evenHom (k * (d + 1))
          (X.algebra.gamma.gammaPiece k d y) := by
    obtain ⟨z, hz⟩ := X.algebra.gamma.gamma_degree k d y
    have hpiece : X.algebra.gamma.gammaPiece k d y = z := by
      unfold NonnegGradedAlgebra.DividedPowers.gammaPiece
      rw [hz]
      simp [NonnegGradedAlgebra.evenHom]
    rw [hpiece]
    exact hz
  have hhom (d : ℕ) (y : A.toChainDGAlgebra.nonnegativePart.piece (2 * (d + 1))) (k : ℕ) :
      E (A.gamma k (A.toChainDGAlgebra.nonnegativePart.evenPositiveHom d y)) =
        X.algebra.gamma k (P (A.toChainDGAlgebra.nonnegativePart.evenPositiveHom d y)) := by
    rw [hp, hgA, hgB, he, X.unitPiece_gammaPiece]
  change E (A.gamma n x) = X.algebra.gamma n (P x)
  suffices h : ∀ k, E (A.gamma k x) = X.algebra.gamma k (P x) from h n
  induction x using DirectSum.induction_on with
  | zero =>
      intro k
      simpa only [map_zero] using hhom 0 0 k
  | of d y => exact hhom d y
  | add y z hy hz =>
      intro k
      rw [map_add, A.gamma.gamma_add, X.algebra.gamma.gamma_add, map_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [hm, hy, hz]

/-- Tag 09PL and Tag 09PQ: the canonical semilinear scalar-extension unit associated to an
explicit divided-power chain-DGA base-change model. -/
@[stacks 09PL "canonical scalar-extension unit",
  stacks 09PQ "semilinear scalar-extension unit"]
def unit (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) :
    SemilinearHom (algebraMap R S) A X.algebra where
  toChainHom := X.unitChainHom
  map_gamma := X.unitChainHom_map_gamma

/-- The chain-DGA map underlying the scalar-extension unit is `unitChainHom`. -/
@[simp]
theorem unit_toChainHom (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) :
    X.unit.toChainHom = X.unitChainHom := rfl

/-- The homogeneous semilinear map underlying the scalar-extension unit is `unitMap`. -/
@[simp]
theorem unit_map (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ) :
    X.unit.toChainHom.map i = X.unitMap i := rfl

/-- The scalar-extension unit acts degreewise by the explicit integer-graded map. -/
@[simp]
theorem unit_apply (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℤ)
    (x : A.toChainDGAlgebra.X n) :
    X.unit n x = X.unitMap n x := rfl

/-- The scalar-extension unit has the pure-tensor formula in every natural degree. -/
@[simp, stacks 09PL "scalar-extension unit pure-tensor formula"]
theorem unit_apply_ofNat (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePiece n) :
    X.unit n x = X.pieceIso n (1 ⊗ₜ[R] x) := rfl

/-- The scalar-extension unit vanishes in every negative degree. -/
@[simp]
theorem unit_apply_negSucc (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x : A.toChainDGAlgebra.X (.negSucc n)) :
    X.unit (.negSucc n) x = 0 := rfl

/-- The even homogeneous-piece map of the scalar-extension unit is the corresponding
`unitPiece`. -/
@[simp]
theorem unit_evenPieceMap (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (d : ℕ) :
    X.unit.evenPieceMap d = X.unitPiece (2 * d) := rfl

/-- The positive-even homogeneous-piece map of the scalar-extension unit is the corresponding
`unitPiece`. -/
@[simp]
theorem unit_evenPositivePieceMap (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (d : ℕ) :
    X.unit.evenPositivePieceMap d = X.unitPiece (2 * (d + 1)) := rfl

/-- The scalar-extension unit commutes with the differential. -/
@[simp]
theorem unit_d (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℤ)
    (x : A.toChainDGAlgebra.X n) :
    X.unit (n - 1) (A.toChainDGAlgebra.d n x) =
      X.algebra.toChainDGAlgebra.d n (X.unit n x) := by
  simpa only [unit_apply] using X.unitMap_d n x

/-- The scalar-extension unit preserves the homogeneous unit. -/
@[simp]
theorem unit_one (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) :
    X.unit 0 A.toChainDGAlgebra.one =
      X.algebra.toChainDGAlgebra.one := by
  simpa only [unit_apply] using X.unitMap_one

/-- The scalar-extension unit preserves homogeneous multiplication. -/
@[simp]
theorem unit_mul (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n m : ℤ)
    (x : A.toChainDGAlgebra.X n) (y : A.toChainDGAlgebra.X m) :
    X.unit (n + m) (A.toChainDGAlgebra.mul n m x y) =
      X.algebra.toChainDGAlgebra.mul n m (X.unit n x) (X.unit m y) := by
  simpa only [unit_apply] using X.unitMap_mul n m x y

/-- The scalar-extension unit preserves divided powers in the explicit homogeneous-piece
form. -/
@[simp, stacks 09PL "scalar-extension unit divided powers"]
theorem unit_gammaPiece (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n d : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePiece (2 * (d + 1))) :
    X.algebra.gamma.gammaPiece n d
        (X.unit.evenPositivePieceMap d x) =
      X.unit.evenPieceMap (n * (d + 1)) (A.gamma.gammaPiece n d x) := by
  exact (SemilinearHom.map_gammaPiece X.unit n d x).symm

/-!
`chainComparison` is currently an ordinary divided-power chain-DGA homomorphism over `S`, not a
semilinear homomorphism bundled along `RingHom.id S`.  Naturality is therefore stated below as
an equality of degreewise semilinear maps along `algebraMap R S`; this is the strongest bundled
statement available without introducing an artificial cast between scalar-map indices.
-/

/-- Postcomposing a unit component with a canonical comparison preserves addition. -/
theorem postUnitMap_add (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ)
    (x y : A.toChainDGAlgebra.X i) :
    (X.chainComparison Y).toChainHom i (X.unit i (x + y)) =
      (X.chainComparison Y).toChainHom i (X.unit i x) +
        (X.chainComparison Y).toChainHom i (X.unit i y) := by
  simp only [SemilinearHom.map_add, map_add]

/-- Postcomposing a unit component with a canonical comparison remains semilinear along
`algebraMap R S`. -/
theorem postUnitMap_smul (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ) (r : R)
    (x : A.toChainDGAlgebra.X i) :
    (X.chainComparison Y).toChainHom i (X.unit i (r • x)) =
      algebraMap R S r • (X.chainComparison Y).toChainHom i (X.unit i x) := by
  simp only [SemilinearHom.map_smul, map_smul]

/-- The degreewise semilinear map obtained by postcomposing the unit of one model with the
canonical comparison to another model. -/
def postUnitMap (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ) :
    A.toChainDGAlgebra.X i →ₛₗ[algebraMap R S]
      Y.algebra.toChainDGAlgebra.X i where
  toFun := fun x ↦ (X.chainComparison Y).toChainHom i (X.unit i x)
  map_add' := X.postUnitMap_add Y i
  map_smul' := X.postUnitMap_smul Y i

/-- Evaluation of the postcomposed unit is pointwise composition with the canonical
comparison. -/
@[simp, stacks 09PL "base-change post-unit evaluation"]
theorem postUnitMap_apply (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ)
    (x : A.toChainDGAlgebra.X i) :
    X.postUnitMap Y i x = (X.chainComparison Y).toChainHom i (X.unit i x) := rfl

private theorem chainComparison_unit_apply_aux
    (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ)
    (x : A.toChainDGAlgebra.X i) :
    (X.chainComparison Y).toChainHom i (X.unit i x) = Y.unit i x := by
  cases i with
  | ofNat n =>
      rw [X.chainComparison_apply_int]
      change X.comparisonLinearMap Y n (X.unitPiece n x) = Y.unitPiece n x
      rw [X.comparisonLinearMap_ofNat]
      simp [unitPiece, comparisonPiece]
  | negSucc n =>
      rw [X.chainComparison_apply_int]
      simp only [unit_apply]
      simp [unitMap, comparisonLinearMap]

/-- Degreewise bundled naturality of the scalar-extension unit under canonical comparison. -/
@[simp, stacks 09PL "base-change post-unit naturality"]
theorem postUnitMap_eq_unitMap (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ) :
    X.postUnitMap Y i = Y.unitMap i := by
  ext x
  rw [postUnitMap_apply, chainComparison_unit_apply_aux, unit_apply]

/-- The canonical comparison carries the unit of one base-change model to the unit of another
in every integer degree. -/
@[simp, stacks 09PL "base-change comparison carries units"]
theorem chainComparison_unit_apply (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ)
    (x : A.toChainDGAlgebra.X i) :
    (X.chainComparison Y).toChainHom i (X.unit i x) = Y.unit i x := by
  exact chainComparison_unit_apply_aux X Y i x

/-- On a pure tensor in a natural-degree piece, the canonical comparison changes only the
chosen base-change model. -/
@[simp, stacks 09PL "base-change comparison on pure tensors"]
theorem chainComparison_pieceIso_tmul (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (r : S) (x : A.toChainDGAlgebra.nonnegativePiece n) :
    (X.chainComparison Y).toChainHom n (X.pieceIso n (r ⊗ₜ[R] x)) =
      Y.pieceIso n (r ⊗ₜ[R] x) := by
  rw [X.chainComparison_apply_int, X.comparisonLinearMap_ofNat]
  simp [comparisonPiece]

/-- On a natural-degree piece, comparison carries the pure-tensor unit map to the corresponding
unit map of the target model. -/
@[simp, stacks 09PL "base-change comparison on unit pieces"]
theorem chainComparison_unitPiece (X Y : BaseChange.{uR, uS, uA, uB} (R' := S) A) (n : ℕ)
    (x : A.toChainDGAlgebra.nonnegativePiece n) :
    (X.chainComparison Y).toChainHom n (X.unitPiece n x) = Y.unitPiece n x := by
  simpa only [unitPiece_apply] using X.chainComparison_pieceIso_tmul Y n (1 : S) x

/-- The self-comparison fixes the scalar-extension unit pointwise. -/
@[simp, stacks 09PL "base-change self-comparison unit"]
theorem chainComparison_self_unit_apply (X : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ)
    (x : A.toChainDGAlgebra.X i) :
    (X.chainComparison X).toChainHom i (X.unit i x) = X.unit i x := by
  exact X.chainComparison_unit_apply X i x

/-- Successive canonical comparisons carry the source unit to the unit of the final
base-change model. -/
@[stacks 09PL "base-change comparison composition on units"]
theorem chainComparison_comp_unit_apply
    (X Y Z : BaseChange.{uR, uS, uA, uB} (R' := S) A) (i : ℤ)
    (x : A.toChainDGAlgebra.X i) :
    (Y.chainComparison Z).toChainHom i
        ((X.chainComparison Y).toChainHom i (X.unit i x)) =
      Z.unit i x := by
  rw [X.chainComparison_unit_apply Y i x, Y.chainComparison_unit_apply Z i]

end BaseChange

end DividedPowerChainAlgebra
