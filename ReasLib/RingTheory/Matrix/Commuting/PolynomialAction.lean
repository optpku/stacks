module

public import ReasLib.RingTheory.Matrix.Commuting
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polynomial actions of commuting matrices

A polynomial can be evaluated at a pairwise commuting family of matrices even
when the ambient matrix ring is noncommutative.  The resulting matrices act on
the finite free module of vectors by the native matrix-to-linear-map
algebra equivalence.
-/

@[expose] public section

noncomputable section

universe uR uι uκ uS

namespace Matrix.Commuting

def commutingAdjoinGenerator {R A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (v : σ → A) (i : σ) : Algebra.adjoin R (Set.range v) :=
  ⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem commutingAdjoin_isMulCommutative {R A σ : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] (v : σ → A)
    (hcomm : ∀ i j, Commute (v i) (v j)) :
    IsMulCommutative (Algebra.adjoin R (Set.range v)) := by
  apply Algebra.isMulCommutative_adjoin R
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact (hcomm i j).eq

def polynomialEvalOfCommute {R A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (v : σ → A) (hcomm : ∀ i j, Commute (v i) (v j)) :
    MvPolynomial σ R →ₐ[R] A := by
  open scoped IsMulCommutative in
    let S := Algebra.adjoin R (Set.range v)
    letI : IsMulCommutative S := commutingAdjoin_isMulCommutative v hcomm
    let w : σ → S := commutingAdjoinGenerator v
    exact S.val.comp (MvPolynomial.aeval w)

@[simp]
theorem polynomialEvalOfCommute_X {R A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (v : σ → A) (hcomm : ∀ i j, Commute (v i) (v j)) (i : σ) :
    polynomialEvalOfCommute (R := R) v hcomm (MvPolynomial.X i) = v i := by
  simp [polynomialEvalOfCommute, commutingAdjoinGenerator]

@[simp]
theorem polynomialEvalOfCommute_C {R A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (v : σ → A) (hcomm : ∀ i j, Commute (v i) (v j)) (r : R) :
    polynomialEvalOfCommute (R := R) v hcomm (MvPolynomial.C r) = algebraMap R A r := by
  simp [polynomialEvalOfCommute]

variable (R : Type uR) [CommRing R]
variable (ι : Type uι) (κ : Type uκ)
variable {S : Type uS} [CommRing S] [Algebra R S]

section Evaluation

variable [Fintype κ] [DecidableEq κ]

/-- Evaluate a multivariate polynomial at a pairwise commuting family of matrices. -/
def polynomialMatrixEval (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) :
    MvPolynomial ι R →ₐ[R] Matrix κ κ S :=
  polynomialEvalOfCommute (R := R) M hM

@[simp]
theorem polynomialMatrixEval_X (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) (a : ι) :
    polynomialMatrixEval R ι κ M hM (MvPolynomial.X a) = M a := by
  exact polynomialEvalOfCommute_X (R := R) M hM a

@[simp]
theorem polynomialMatrixEval_C (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) (r : R) :
    polynomialMatrixEval R ι κ M hM (MvPolynomial.C r) = algebraMap R (Matrix κ κ S) r := by
  exact polynomialEvalOfCommute_C (R := R) M hM r

variable [DecidableEq κ]

/-- The induced action on the finite free module of `κ`-indexed vectors. -/

def polynomialMatrixAction (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) :
    MvPolynomial ι R →ₐ[R] ((κ → S) →ₗ[S] κ → S) :=
  ((Matrix.toLinAlgEquiv' (R := S) (n := κ)).restrictScalars R).toAlgHom.comp
    (polynomialMatrixEval R ι κ M hM)

@[simp]
theorem polynomialMatrixAction_X (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) (a : ι) :
    polynomialMatrixAction R ι κ M hM (MvPolynomial.X a) =
      Matrix.toLinAlgEquiv' (R := S) (n := κ) (M a) := by
  simp [polynomialMatrixAction]

@[simp]
theorem polynomialMatrixAction_apply (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) (p : MvPolynomial ι R) (v : κ → S) :
    polynomialMatrixAction R ι κ M hM p v =
      polynomialMatrixEval R ι κ M hM p *ᵥ v := by
  exact Matrix.toLinAlgEquiv'_apply _ _

end Evaluation

section Universal

variable [Fintype κ] [DecidableEq κ]

/-- The canonical action of each universal commuting matrix on its free module. -/
def universalMatrixAction (a : ι) :
    ((κ → CoefficientRing R ι κ) →ₗ[CoefficientRing R ι κ]
      κ → CoefficientRing R ι κ) :=
  Matrix.toLinAlgEquiv' (R := CoefficientRing R ι κ) (n := κ)
    (universalMatrix R ι κ a)

@[simp]
theorem universalMatrixAction_apply (a : ι) (v : κ → CoefficientRing R ι κ) :
    universalMatrixAction R ι κ a v = universalMatrix R ι κ a *ᵥ v := by
  exact Matrix.toLinAlgEquiv'_apply _ _

theorem universalMatrixAction_commute (a b : ι) :
    Commute (universalMatrixAction R ι κ a) (universalMatrixAction R ι κ b) := by
  change universalMatrixAction R ι κ a * universalMatrixAction R ι κ b =
    universalMatrixAction R ι κ b * universalMatrixAction R ι κ a
  simpa only [universalMatrixAction, map_mul] using
    congrArg (Matrix.toLinAlgEquiv' (R := CoefficientRing R ι κ) (n := κ))
      (universalMatrix_commute R ι κ a b).eq

/-- Specialize the universal matrix action along a commuting matrix family. -/
def universalActionSpecialization (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) (a : ι) :
    ((κ → S) →ₗ[S] κ → S) :=
  Matrix.toLinAlgEquiv' (R := S) (n := κ)
    ((universalMatrix R ι κ a).map (eval R M hM).toRingHom)

@[simp]
theorem universalActionSpecialization_eq (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) (a : ι) :
    universalActionSpecialization R ι κ M hM a =
      Matrix.toLinAlgEquiv' (R := S) (n := κ) (M a) := by
  apply congrArg (fun N : Matrix κ κ S => Matrix.toLinAlgEquiv' (R := S) (n := κ) N)
  ext i j
  exact eval_universalMatrix R M hM a i j

@[simp]
theorem universalActionSpecialization_apply (M : ι → Matrix κ κ S)
    (hM : ∀ a b, Commute (M a) (M b)) (a : ι) (v : κ → S) :
    universalActionSpecialization R ι κ M hM a v = M a *ᵥ v := by
  rw [universalActionSpecialization_eq]
  rfl

/-- The universal polynomial action specializes to the matrix action on generators. -/
theorem polynomialMatrixAction_eq_specialization
    (M : ι → Matrix κ κ S) (hM : ∀ a b, Commute (M a) (M b)) (a : ι) :
    polynomialMatrixAction R ι κ M hM (MvPolynomial.X a) =
      universalActionSpecialization R ι κ M hM a := by
  rw [polynomialMatrixAction_X, universalActionSpecialization_eq]

end Universal

end Matrix.Commuting
