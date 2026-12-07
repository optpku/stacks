module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.Iso
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Chain
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category

/-!
# Base change of divided-power graded algebras

This file owns scalar extension before any differential is chosen.  A model records explicit
homogeneous tensor-product identifications and their compatibility with the unit, multiplication,
and divided powers.  Canonical comparisons make downstream constructions independent of the
chosen model.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w z

namespace DividedPowerGradedAlgebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A scalar-extension model of a divided-power graded algebra. -/
@[stacks 09PL "graded base-change model"]
structure BaseChange (A : DividedPowerGradedAlgebra.{u, w} R) where
  /-- The scalar-extended divided-power graded algebra. -/
  algebra : DividedPowerGradedAlgebra.{v, z} S
  /-- The scalar-extension identification on each homogeneous piece. -/
  pieceIso (n : ℕ) :
    (S ⊗[R] A.toGradedAlgebra.piece n) ≃ₗ[S] algebra.toGradedAlgebra.piece n
  /-- The tensor of the original unit is the unit after base change. -/
  map_one : pieceIso 0 (1 ⊗ₜ[R] (GradedMonoid.GOne.one : A.toGradedAlgebra.piece 0)) =
    (GradedMonoid.GOne.one : algebra.toGradedAlgebra.piece 0)
  /-- Homogeneous multiplication is the scalar extension of the original multiplication. -/
  map_mul (n m : ℕ) (r s : S) (x : A.toGradedAlgebra.piece n)
      (y : A.toGradedAlgebra.piece m) :
    pieceIso (n + m) ((r * s) ⊗ₜ[R] GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (pieceIso n (r ⊗ₜ[R] x)) (pieceIso m (s ⊗ₜ[R] y))
  /-- Divided powers satisfy `γ_n(r ⊗ x) = r^n ⊗ γ_n(x)` on positive-even inputs. -/
  map_gamma (n d : ℕ) (r : S) (x : A.toGradedAlgebra.piece (2 * (d + 1))) :
    algebra.gamma.gammaPiece n d (pieceIso (2 * (d + 1)) (r ⊗ₜ[R] x)) =
      pieceIso (2 * (n * (d + 1))) ((r ^ n) ⊗ₜ[R] A.gamma.gammaPiece n d x)

namespace BaseChange

variable {A : DividedPowerGradedAlgebra.{u, w} R}

/-- The canonical semilinear map from a homogeneous source piece into a scalar-extension
model. -/
@[stacks 09PL "homogeneous map into a graded base-change model"]
def mapPiece (X : BaseChange.{u, v, w, z} (S := S) A) (n : ℕ) :
    A.toGradedAlgebra.piece n → X.algebra.toGradedAlgebra.piece n :=
  fun x ↦ X.pieceIso n (1 ⊗ₜ[R] x)

end BaseChange

/-- Scalar extension along an explicit ring homomorphism.  This bridge fixes the algebra structure
induced by the given map once, so downstream APIs need not install local instances. -/
@[stacks 09PL "graded base change along a ring homomorphism"]
abbrev BaseChangeAlong (A : DividedPowerGradedAlgebra.{u, w} R) (f : R →+* S) :=
  @BaseChange.{u, v, w, z} R S _ _ f.toAlgebra A

namespace BaseChangeAlong

variable {A : DividedPowerGradedAlgebra.{u, w} R} {f : R →+* S}

/-- The target divided-power graded algebra of base change along an explicit ring map. -/
abbrev target (X : BaseChangeAlong.{u, v, w, z} A f) : DividedPowerGradedAlgebra.{v, z} S :=
  @BaseChange.algebra R S _ _ f.toAlgebra A X

/-- The canonical semilinear map from a homogeneous source piece into a base-change model. -/
@[stacks 09PL "homogeneous map into a graded base-change model"]
def mapPiece (X : BaseChangeAlong.{u, v, w, z} A f) (n : ℕ) :
    A.toGradedAlgebra.piece n → X.target.toGradedAlgebra.piece n :=
  @BaseChange.mapPiece R S _ _ f.toAlgebra A X n

/-- Map a natural-degree source piece into any divided-power graded algebra receiving a morphism
from the chosen base-change model. -/
def mapPieceTo (X : BaseChangeAlong.{u, v, w, z} A f)
    {B : DividedPowerGradedAlgebra.{v, z} S} (e : X.target ⟶ B) (n : ℕ) :
    A.toGradedAlgebra.piece n → B.toGradedAlgebra.piece n :=
  fun x ↦ e.toGradedHom.map n (X.mapPiece n x)

/-- Mapping a natural-degree piece through a target morphism is pointwise composition. -/
@[simp]
theorem mapPieceTo_apply (X : BaseChangeAlong.{u, v, w, z} A f)
    {B : DividedPowerGradedAlgebra.{v, z} S} (e : X.target ⟶ B) (n : ℕ)
    (x : A.toGradedAlgebra.piece n) :
    X.mapPieceTo e n x = e.toGradedHom.map n (X.mapPiece n x) := rfl

/-- The homogeneous base-change map extended by zero on the zero pieces in negative
degrees. -/
def mapChainPiece (X : BaseChangeAlong.{u, v, w, z} A f) : ∀ i : ℤ,
    A.toGradedAlgebra.toChainGradedAlgebra.X i →
      X.target.toGradedAlgebra.toChainGradedAlgebra.X i
  | .ofNat n => X.mapPiece n
  | .negSucc _ => fun _ ↦ 0

/-- Map an integer-graded source piece into any divided-power graded algebra receiving a
morphism from the chosen base-change model. -/
def mapChainPieceTo (X : BaseChangeAlong.{u, v, w, z} A f)
    {B : DividedPowerGradedAlgebra.{v, z} S} (e : X.target ⟶ B) (i : ℤ) :
    A.toGradedAlgebra.toChainGradedAlgebra.X i →
      B.toGradedAlgebra.toChainGradedAlgebra.X i :=
  fun x ↦ e.toGradedHom.toChainGradedHom.map i (X.mapChainPiece i x)

/-- Mapping through a target morphism is pointwise composition with the chain-graded extension
of that morphism. -/
@[simp]
theorem mapChainPieceTo_apply (X : BaseChangeAlong.{u, v, w, z} A f)
    {B : DividedPowerGradedAlgebra.{v, z} S} (e : X.target ⟶ B) (i : ℤ)
    (x : A.toGradedAlgebra.toChainGradedAlgebra.X i) :
    X.mapChainPieceTo e i x =
      e.toGradedHom.toChainGradedHom.map i (X.mapChainPiece i x) := rfl

/-- On a natural degree, the chain-graded base-change map is `mapPiece`. -/
@[simp]
theorem mapChainPiece_ofNat (X : BaseChangeAlong.{u, v, w, z} A f) (n : ℕ)
    (x : A.toGradedAlgebra.piece n) :
    X.mapChainPiece n x = X.mapPiece n x := rfl

/-- On a negative degree, the chain-graded base-change map is zero on the zero piece. -/
@[simp]
theorem mapChainPiece_negSucc (X : BaseChangeAlong.{u, v, w, z} A f) (n : ℕ) (x : PUnit) :
    X.mapChainPiece (.negSucc n) x = 0 := rfl

/-- The homogeneous base-change map sends the source unit to the target unit. -/
@[simp]
theorem mapPiece_one (X : BaseChangeAlong.{u, v, w, z} A f) :
    X.mapPiece 0 (GradedMonoid.GOne.one : A.toGradedAlgebra.piece 0) =
      (GradedMonoid.GOne.one : X.target.toGradedAlgebra.piece 0) := by
  exact @BaseChange.map_one R S _ _ f.toAlgebra A X

/-- The homogeneous base-change map preserves multiplication. -/
@[simp]
theorem mapPiece_mul (X : BaseChangeAlong.{u, v, w, z} A f) (n m : ℕ)
    (x : A.toGradedAlgebra.piece n) (y : A.toGradedAlgebra.piece m) :
    X.mapPiece (n + m) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (X.mapPiece n x) (X.mapPiece m y) := by
  simpa [BaseChangeAlong.mapPiece, BaseChange.mapPiece, one_mul] using
    (@BaseChange.map_mul R S _ _ f.toAlgebra A X n m 1 1 x y)

/-- The homogeneous base-change map preserves divided powers. -/
@[simp]
theorem mapPiece_gamma (X : BaseChangeAlong.{u, v, w, z} A f) (n d : ℕ)
    (x : A.toGradedAlgebra.piece (2 * (d + 1))) :
    X.target.gamma.gammaPiece n d (X.mapPiece (2 * (d + 1)) x) =
      X.mapPiece (2 * (n * (d + 1))) (A.gamma.gammaPiece n d x) := by
  simpa [BaseChangeAlong.mapPiece, BaseChange.mapPiece, one_pow] using
    (@BaseChange.map_gamma R S _ _ f.toAlgebra A X n d 1 x)

end BaseChangeAlong

namespace BaseChange

variable {A : DividedPowerGradedAlgebra.{u, w} R}

/-- The canonical comparison on a homogeneous piece of two base-change models. -/
@[stacks 09PL "homogeneous comparison of graded base-change models"]
def comparisonPiece (X Y : BaseChange.{u, v, w, z} (S := S) A) (n : ℕ) :
    X.algebra.toGradedAlgebra.piece n ≃ₗ[S] Y.algebra.toGradedAlgebra.piece n :=
  (X.pieceIso n).symm.trans (Y.pieceIso n)

/-- Homogeneous comparisons preserve the graded unit. -/
theorem comparisonPiece_one (X Y : BaseChange.{u, v, w, z} (S := S) A) :
    X.comparisonPiece Y 0
        (GradedMonoid.GOne.one : X.algebra.toGradedAlgebra.piece 0) =
      (GradedMonoid.GOne.one : Y.algebra.toGradedAlgebra.piece 0) := by
  rw [comparisonPiece, LinearEquiv.trans_apply]
  rw [← X.map_one, LinearEquiv.symm_apply_apply, Y.map_one]

/-- Homogeneous comparisons preserve multiplication. -/
theorem comparisonPiece_mul (X Y : BaseChange.{u, v, w, z} (S := S) A) (n m : ℕ)
    (x : X.algebra.toGradedAlgebra.piece n)
    (y : X.algebra.toGradedAlgebra.piece m) :
    X.comparisonPiece Y (n + m) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (X.comparisonPiece Y n x) (X.comparisonPiece Y m y) := by
  obtain ⟨x, rfl⟩ := (X.pieceIso n).surjective x
  obtain ⟨y, rfl⟩ := (X.pieceIso m).surjective y
  induction x using TensorProduct.induction_on with
  | zero =>
    simp [comparisonPiece, DirectSum.GNonUnitalNonAssocSemiring.zero_mul]
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero =>
      simp [comparisonPiece, DirectSum.GNonUnitalNonAssocSemiring.mul_zero]
    | tmul s b =>
      rw [← X.map_mul]
      simp only [comparisonPiece, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]
      exact Y.map_mul n m r s a b
    | add y z hy hz =>
      simpa only [map_add, DirectSum.GNonUnitalNonAssocSemiring.mul_add] using
        congrArg₂ (· + ·) hy hz
  | add x z hx hz =>
    simpa only [map_add, DirectSum.GNonUnitalNonAssocSemiring.add_mul] using
      congrArg₂ (· + ·) hx hz

/-- The degreewise comparison of two base-change models as a graded-algebra homomorphism. -/
def gradedComparison (X Y : BaseChange.{u, v, w, z} (S := S) A) :
    X.algebra.toGradedAlgebra ⟶ Y.algebra.toGradedAlgebra where
  map n := (X.comparisonPiece Y n).toLinearMap
  map_one := X.comparisonPiece_one Y
  map_mul := X.comparisonPiece_mul Y

/-- The graded comparison also preserves multiplication on the full even direct sum. -/
private theorem gradedComparison_evenMap_mul
    (X Y : BaseChange.{u, v, w, z} (S := S) A)
    (x y : X.algebra.toGradedAlgebra.evenPart) :
    (X.gradedComparison Y).evenMap (X.algebra.toGradedAlgebra.evenMul x y) =
      Y.algebra.toGradedAlgebra.evenMul
        ((X.gradedComparison Y).evenMap x) ((X.gradedComparison Y).evenMap y) := by
  let f := X.gradedComparison Y
  have he (i : ℕ) (a : X.algebra.toGradedAlgebra.piece (2 * i)) :
      f.evenMap (X.algebra.toGradedAlgebra.evenHom i a) =
        Y.algebra.toGradedAlgebra.evenHom i (f.map (2 * i) a) := by
    simp only [NonnegGradedAlgebra.Hom.evenMap, NonnegGradedAlgebra.evenHom,
      DirectSum.toModule_lof, LinearMap.comp_apply]
  have hcast {i j : ℕ} (h : i = j) (a : X.algebra.toGradedAlgebra.piece i) :
      f.map j (X.algebra.toGradedAlgebra.pieceCast h a) =
        Y.algebra.toGradedAlgebra.pieceCast h (f.map i a) := by
    cases h
    rfl
  change f.evenMap _ = Y.algebra.toGradedAlgebra.evenMul (f.evenMap x) (f.evenMap y)
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of j b =>
      change f.evenMap
          (X.algebra.toGradedAlgebra.evenMul
            (X.algebra.toGradedAlgebra.evenHom i a)
            (X.algebra.toGradedAlgebra.evenHom j b)) =
        Y.algebra.toGradedAlgebra.evenMul
          (f.evenMap (X.algebra.toGradedAlgebra.evenHom i a))
          (f.evenMap (X.algebra.toGradedAlgebra.evenHom j b))
      simp only [NonnegGradedAlgebra.evenMul, DirectSum.toModule_lof,
        LinearMap.flip_apply, NonnegGradedAlgebra.evenMulTermMap,
        LinearMap.compr₂_apply, LinearMap.comp_apply, he]
      change Y.algebra.toGradedAlgebra.evenHom (i + j)
          (f.map (2 * (i + j))
            (X.algebra.toGradedAlgebra.pieceCast (NonnegGradedAlgebra.evenMulDegree i j)
              (GradedMonoid.GMul.mul a b))) =
        Y.algebra.toGradedAlgebra.evenHom (i + j)
          (Y.algebra.toGradedAlgebra.pieceCast (NonnegGradedAlgebra.evenMulDegree i j)
            (GradedMonoid.GMul.mul (f.map (2 * i) a) (f.map (2 * j) b)))
      rw [hcast, f.map_mul]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

/-- The graded comparison preserves the base-changed divided powers. -/
theorem gradedComparison_map_gamma (X Y : BaseChange.{u, v, w, z} (S := S) A) (n : ℕ)
    (x : X.algebra.toGradedAlgebra.evenPositivePart) :
    (X.gradedComparison Y).evenMap (X.algebra.gamma n x) =
      Y.algebra.gamma n ((X.gradedComparison Y).evenPositiveMap x) := by
  let f := X.gradedComparison Y
  -- The sum formula involves all smaller indices, so induct simultaneously in the index.
  let P (x : X.algebra.toGradedAlgebra.evenPositivePart) : Prop :=
    ∀ n, f.evenMap (X.algebra.gamma n x) = Y.algebra.gamma n (f.evenPositiveMap x)
  have he (i : ℕ) (a : X.algebra.toGradedAlgebra.piece (2 * i)) :
      f.evenMap (X.algebra.toGradedAlgebra.evenHom i a) =
        Y.algebra.toGradedAlgebra.evenHom i (f.map (2 * i) a) := by
    simp only [NonnegGradedAlgebra.Hom.evenMap, NonnegGradedAlgebra.evenHom,
      DirectSum.toModule_lof, LinearMap.comp_apply]
  have hp (d : ℕ) (a : X.algebra.toGradedAlgebra.piece (2 * (d + 1))) :
      f.evenPositiveMap (X.algebra.toGradedAlgebra.evenPositiveHom d a) =
        Y.algebra.toGradedAlgebra.evenPositiveHom d (f.map (2 * (d + 1)) a) := by
    simp only [NonnegGradedAlgebra.Hom.evenPositiveMap,
      NonnegGradedAlgebra.evenPositiveHom, DirectSum.toModule_lof, LinearMap.comp_apply]
  have hg (Z : BaseChange.{u, v, w, z} (S := S) A) (k d : ℕ)
      (a : Z.algebra.toGradedAlgebra.piece (2 * (d + 1))) :
      Z.algebra.gamma k (Z.algebra.toGradedAlgebra.evenPositiveHom d a) =
        Z.algebra.toGradedAlgebra.evenHom (k * (d + 1))
          (Z.algebra.gamma.gammaPiece k d a) := by
    obtain ⟨b, hb⟩ := Z.algebra.gamma.gamma_degree k d a
    rw [NonnegGradedAlgebra.DividedPowers.gammaPiece, hb]
    simpa only [NonnegGradedAlgebra.evenHom, DirectSum.component.lof_self] using hb
  have hadd (a b : X.algebra.toGradedAlgebra.evenPositivePart)
      (ha : P a) (hb : P b) : P (a + b) := by
    intro k
    rw [X.algebra.gamma.gamma_add, map_sum, map_add, Y.algebra.gamma.gamma_add]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [gradedComparison_evenMap_mul, ha, hb]
  have hpure (d : ℕ) (r : S) (a : A.toGradedAlgebra.piece (2 * (d + 1))) :
      P (X.algebra.toGradedAlgebra.evenPositiveHom d
        (X.pieceIso (2 * (d + 1)) (r ⊗ₜ[R] a))) := by
    intro k
    rw [hg, he, hp]
    change Y.algebra.toGradedAlgebra.evenHom (k * (d + 1))
        (X.comparisonPiece Y (2 * (k * (d + 1)))
          (X.algebra.gamma.gammaPiece k d
            (X.pieceIso (2 * (d + 1)) (r ⊗ₜ[R] a)))) =
      Y.algebra.gamma k (Y.algebra.toGradedAlgebra.evenPositiveHom d
        (X.comparisonPiece Y (2 * (d + 1))
          (X.pieceIso (2 * (d + 1)) (r ⊗ₜ[R] a))))
    rw [X.map_gamma]
    simp only [comparisonPiece, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [hg, Y.map_gamma]
  have hhom (d : ℕ) (a : S ⊗[R] A.toGradedAlgebra.piece (2 * (d + 1))) :
      P (X.algebra.toGradedAlgebra.evenPositiveHom d (X.pieceIso (2 * (d + 1)) a)) := by
    induction a using TensorProduct.induction_on with
    | zero =>
      -- A zero pure tensor also handles the zeroth divided power, whose value is the unit.
      simpa only [TensorProduct.zero_tmul, map_zero] using
        hpure d 0 (0 : A.toGradedAlgebra.piece (2 * (d + 1)))
    | tmul r a => exact hpure d r a
    | add a b ha hb =>
      simpa only [map_add] using hadd _ _ ha hb
  have hall (a : X.algebra.toGradedAlgebra.evenPositivePart) : P a := by
    induction a using DirectSum.induction_on with
    | zero =>
      simpa only [map_zero] using hhom 0 0
    | of d a =>
      obtain ⟨a, rfl⟩ := (X.pieceIso (2 * (d + 1))).surjective a
      exact hhom d a
    | add a b ha hb => exact hadd a b ha hb
  exact hall x n

/-- The canonical divided-power graded comparison between two base-change models. -/
@[stacks 09PL "divided-power comparison of graded base-change models"]
def comparison (X Y : BaseChange.{u, v, w, z} (S := S) A) : X.algebra ⟶ Y.algebra where
  toGradedHom := X.gradedComparison Y
  map_gamma := X.gradedComparison_map_gamma Y

/-- The comparison from a base-change model to itself is the identity. -/
@[simp]
theorem comparison_self (X : BaseChange.{u, v, w, z} (S := S) A) :
    X.comparison X = 𝟙 X.algebra := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext
  intro n
  apply LinearMap.ext
  intro x
  change X.comparisonPiece X n x = x
  simp [comparisonPiece]

/-- Comparisons of base-change models compose transitively. -/
@[simp]
theorem comparison_comp (X Y Z : BaseChange.{u, v, w, z} (S := S) A) :
    X.comparison Y ≫ Y.comparison Z = X.comparison Z := by
  apply NonnegGradedAlgebra.DividedPowers.Hom.ext
  intro n
  apply LinearMap.ext
  intro x
  change Y.comparisonPiece Z n (X.comparisonPiece Y n x) =
    X.comparisonPiece Z n x
  simp [comparisonPiece, LinearEquiv.trans_apply]

/-- The forward and backward comparisons compose to the identity on the source model. -/
theorem comparison_hom_inv_id (X Y : BaseChange.{u, v, w, z} (S := S) A) :
    X.comparison Y ≫ Y.comparison X = 𝟙 X.algebra := by
  rw [comparison_comp, comparison_self]

/-- The backward and forward comparisons compose to the identity on the target model. -/
theorem comparison_inv_hom_id (X Y : BaseChange.{u, v, w, z} (S := S) A) :
    Y.comparison X ≫ X.comparison Y = 𝟙 Y.algebra := by
  rw [comparison_comp, comparison_self]

/-- The canonical isomorphism between two divided-power graded base-change models. -/
@[stacks 09PL "canonical graded scalar-extension comparison"]
def comparisonIso (X Y : BaseChange.{u, v, w, z} (S := S) A) :
    CategoryTheory.Iso X.algebra Y.algebra where
  hom := X.comparison Y
  inv := Y.comparison X
  hom_inv_id := X.comparison_hom_inv_id Y
  inv_hom_id := X.comparison_inv_hom_id Y

/-- A divided-power graded algebra admits a scalar-extension model. -/
theorem nonempty (A : DividedPowerGradedAlgebra.{u, w} R) :
    Nonempty (BaseChange.{u, v, w, max v w} (S := S) A) := sorry

end BaseChange

end DividedPowerGradedAlgebra
