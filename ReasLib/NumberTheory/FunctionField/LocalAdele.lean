module

public import ReasLib.NumberTheory.FunctionField.Adele

/-! # Single-place adelic embeddings -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme Matrix
open scoped RestrictedProduct

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom] [Projective X.hom] [GeometricallyIrreducible X.hom]

/-- A local element is a uniformizer when its valuation is `exp (-1)`. -/
def IsUniformizer (place : closedPoints X.left) (parameter : completion X place) : Prop :=
  Valued.v parameter = WithZero.exp (-1 : ℤ)

/-- The uniformizer condition is the valuation equality `v(parameter) = exp (-1)`. -/
theorem isUniformizer_iff (place : closedPoints X.left) (parameter : completion X place) :
    IsUniformizer X place parameter ↔ Valued.v parameter = WithZero.exp (-1 : ℤ) := Iff.rfl

/-- Closed points have classical decidable equality. -/
instance instDecidableEq_closedPoints : DecidableEq (closedPoints X.left) :=
  Classical.decEq _

/-- The adele with a prescribed component at one place and `1` elsewhere. -/
def localAdele (place : closedPoints X.left) (element : completion X place) : adeleRing X :=
  RestrictedProduct.mulSingle (fun other ↦ completionIntegers X other) place element

/-- The selected component of the multiplicative single-place embedding is the input. -/
theorem localAdele_apply_self (place : closedPoints X.left) (element : completion X place) :
    localAdele X place element place = element :=
  RestrictedProduct.mulSingle_eq_same _ _ _

/-- Every other component of the multiplicative single-place embedding is `1`. -/
theorem localAdele_apply_of_ne (place : closedPoints X.left) (element : completion X place)
    (other : closedPoints X.left) (h_ne : other ≠ place) :
    localAdele X place element other = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne _ _ h_ne

/-- The adele with a prescribed component at one place and `0` elsewhere. -/
def localAdeleZero (place : closedPoints X.left) (element : completion X place) : adeleRing X :=
  RestrictedProduct.single (fun other ↦ completionIntegers X other) place element

/-- The selected component of the additive single-place embedding is the input. -/
theorem localAdeleZero_apply_self (place : closedPoints X.left) (element : completion X place) :
    localAdeleZero X place element place = element :=
  RestrictedProduct.single_eq_same _ _ _

/-- Every other component of the additive single-place embedding is `0`. -/
theorem localAdeleZero_apply_of_ne (place : closedPoints X.left) (element : completion X place)
    (other : closedPoints X.left) (h_ne : other ≠ place) :
    localAdeleZero X place element other = 0 :=
  RestrictedProduct.single_eq_of_ne _ _ h_ne

/-- The multiplicative single-place embedding is integral at all but finitely many places. -/
theorem localAdele_eventually (place : closedPoints X.left) (element : completion X place) :
    ∀ᶠ other : closedPoints X.left in Filter.cofinite,
      localAdele X place element other ∈ completionIntegers X other :=
  (localAdele X place element).2

/-- The additive single-place embedding is integral at all but finitely many places. -/
theorem localAdeleZero_eventually (place : closedPoints X.left) (element : completion X place) :
    ∀ᶠ other : closedPoints X.left in Filter.cofinite,
      localAdeleZero X place element other ∈ completionIntegers X other :=
  (localAdeleZero X place element).2

/-- The single-place embeddings of a local unit and its inverse are mutual inverses. -/
theorem localAdeleUnit_inverse (place : closedPoints X.left) (unit : (completion X place)ˣ) :
    localAdele X place unit.val * localAdele X place unit.inv = 1 ∧
      localAdele X place unit.inv * localAdele X place unit.val = 1 := by
  constructor
  · rw [localAdele, localAdele, ← RestrictedProduct.mulSingle_mul, unit.val_inv,
      RestrictedProduct.mulSingle_one]
  · rw [localAdele, localAdele, ← RestrictedProduct.mulSingle_mul, unit.inv_val,
      RestrictedProduct.mulSingle_one]

/-- The idèle with a prescribed local unit at one place and `1` elsewhere. -/
def localAdeleUnit (place : closedPoints X.left) (unit : (completion X place)ˣ) :
    (adeleRing X)ˣ where
  val := localAdele X place unit.val
  inv := localAdele X place unit.inv
  val_inv := (localAdeleUnit_inverse X place unit).1
  inv_val := (localAdeleUnit_inverse X place unit).2

/-- The underlying adele of the local unit embedding is its multiplicative embedding. -/
theorem localAdeleUnit_val (place : closedPoints X.left) (unit : (completion X place)ˣ) :
    (localAdeleUnit X place unit).val = localAdele X place unit.val := rfl

/-- Embed a local matrix as the identity matrix at every other place. -/
def localMatrix (place : closedPoints X.left)
    (matrix : Matrix (Fin 2) (Fin 2) (completion X place)) :
    Matrix (Fin 2) (Fin 2) (adeleRing X) :=
  fun row column ↦ if row = column then localAdele X place (matrix row column)
    else localAdeleZero X place (matrix row column)

/-- Diagonal entries use the multiplicative embedding and off-diagonal entries the additive one. -/
theorem localMatrix_apply (place : closedPoints X.left)
    (matrix : Matrix (Fin 2) (Fin 2) (completion X place)) (row column : Fin 2) :
    localMatrix X place matrix row column =
      if row = column then localAdele X place (matrix row column)
      else localAdeleZero X place (matrix row column) := rfl

private theorem localMatrix_eval_self (place : closedPoints X.left)
    (matrix : Matrix (Fin 2) (Fin 2) (completion X place)) :
    (RingHom.mapMatrix (RestrictedProduct.evalRingHom (fun v ↦ completion X v) place))
      (localMatrix X place matrix) = matrix := by
  ext row column
  by_cases h : row = column <;>
    simp [RingHom.mapMatrix, localMatrix, h, localAdele_apply_self,
      localAdeleZero_apply_self]

private theorem localMatrix_eval_of_ne (place other : closedPoints X.left)
    (matrix : Matrix (Fin 2) (Fin 2) (completion X place)) (h_ne : other ≠ place) :
    (RingHom.mapMatrix (RestrictedProduct.evalRingHom (fun v ↦ completion X v) other))
      (localMatrix X place matrix) = 1 := by
  ext row column
  by_cases h : row = column <;>
    simp [RingHom.mapMatrix, localMatrix, h, localAdele_apply_of_ne,
      localAdeleZero_apply_of_ne, h_ne, Matrix.one_apply]

/-- The embeddings of an invertible local matrix and its inverse are mutual inverses. -/
theorem localMatrix_inverse (place : closedPoints X.left)
    (matrix : GL (Fin 2) (completion X place)) :
    localMatrix X place matrix.val * localMatrix X place matrix.inv = 1 ∧
      localMatrix X place matrix.inv * localMatrix X place matrix.val = 1 := by
  have hmul (a b : Matrix (Fin 2) (Fin 2) (completion X place)) (hab : a * b = 1) :
      localMatrix X place a * localMatrix X place b = 1 := by
    apply Matrix.ext
    intro row column
    apply RestrictedProduct.ext
    intro other
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) (completion X other) ↦
      m row column) (show
        (RingHom.mapMatrix
          (RestrictedProduct.evalRingHom (fun v ↦ completion X v) other))
          (localMatrix X place a * localMatrix X place b) = 1 from by
      rw [map_mul]
      by_cases hplace : other = place
      · subst other
        rw [localMatrix_eval_self, localMatrix_eval_self, hab]
      · rw [localMatrix_eval_of_ne X place other a hplace,
          localMatrix_eval_of_ne X place other b hplace, one_mul])
    by_cases hij : row = column <;> simpa [Matrix.one_apply, hij] using h
  exact ⟨hmul matrix.val matrix.inv matrix.val_inv, hmul matrix.inv matrix.val matrix.inv_val⟩

/-- Embed an invertible local matrix as the identity at every other place. -/
def localGL (place : closedPoints X.left) (matrix : GL (Fin 2) (completion X place)) :
    GL (Fin 2) (adeleRing X) where
  val := localMatrix X place matrix.val
  inv := localMatrix X place matrix.inv
  val_inv := (localMatrix_inverse X place matrix).1
  inv_val := (localMatrix_inverse X place matrix).2

/-- The underlying matrix of the local general linear group embedding is the local matrix embedding. -/
theorem localGL_val (place : closedPoints X.left) (matrix : GL (Fin 2) (completion X place)) :
    (localGL X place matrix).val = localMatrix X place matrix.val := rfl

end AlgebraicGeometry.SchemeOverField
