module

public import ReasLib.RingTheory.MvPolynomial.StandardGrading
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Tactic.DSimpPercent

/-!
# Projective spectra of multivariable polynomial rings

The degree-zero piece of the standard grading gives the canonical structure morphism from the
projective spectrum of a multivariable polynomial ring to the spectrum of its coefficient ring.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry
namespace MvPolynomialProj

/-- Constants recover a homogeneous degree-zero polynomial from its constant coefficient. -/
theorem degreeZero_leftInverse (σ : Type u) (R : Type v) [CommRing R] :
    Function.LeftInverse (MvPolynomial.standardGrading.degreeZeroC σ R)
      (fun p : MvPolynomial.standardGrading σ R 0 ↦ MvPolynomial.constantCoeff p.1) := by
  intro p
  apply Subtype.ext
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr p.2)).symm

/-- The constant coefficient of the canonical degree-zero constant is the original scalar. -/
theorem degreeZero_rightInverse (σ : Type u) (R : Type v) [CommRing R] :
    Function.RightInverse (MvPolynomial.standardGrading.degreeZeroC σ R)
      (fun p : MvPolynomial.standardGrading σ R 0 ↦ MvPolynomial.constantCoeff p.1) := by
  intro r
  exact MvPolynomial.constantCoeff_C σ r

/-- Constant coefficient preserves multiplication on the degree-zero piece. -/
theorem degreeZero_map_mul (σ : Type u) (R : Type v) [CommRing R]
    (p q : MvPolynomial.standardGrading σ R 0) :
    MvPolynomial.constantCoeff (p * q).1 =
      MvPolynomial.constantCoeff p.1 * MvPolynomial.constantCoeff q.1 :=
  map_mul (MvPolynomial.constantCoeff : MvPolynomial σ R →+* R) p.1 q.1

/-- Constant coefficient preserves addition on the degree-zero piece. -/
theorem degreeZero_map_add (σ : Type u) (R : Type v) [CommRing R]
    (p q : MvPolynomial.standardGrading σ R 0) :
    MvPolynomial.constantCoeff (p + q).1 =
      MvPolynomial.constantCoeff p.1 + MvPolynomial.constantCoeff q.1 :=
  map_add (MvPolynomial.constantCoeff : MvPolynomial σ R →+* R) p.1 q.1

/-- The degree-zero affine base of the standard multivariable-polynomial projective spectrum is
canonically the spectrum of the coefficient ring. The coefficient universe may be larger than
the variable universe, so finite variable types require no universe lift. -/
noncomputable abbrev degreeZeroSpecIso' (σ : Type u) (R : Type (max u v)) [CommRing R] :
    Spec (.of (MvPolynomial.standardGrading σ R 0)) ≅ Spec (.of R) :=
  -- Reuse the canonical maps, independently of the general equivalence's proof fields.
  let e : MvPolynomial.standardGrading σ R 0 ≃+* R :=
    { toFun := dsimp% only [MvPolynomial.standardGrading.degreeZeroRingEquiv]
        (MvPolynomial.standardGrading.degreeZeroRingEquiv σ R).toFun
      invFun := dsimp% only [MvPolynomial.standardGrading.degreeZeroRingEquiv]
        (MvPolynomial.standardGrading.degreeZeroRingEquiv σ R).invFun
      left_inv := degreeZero_leftInverse σ R
      right_inv := degreeZero_rightInverse σ R
      map_mul' := degreeZero_map_mul σ R
      map_add' := degreeZero_map_add σ R }
  (Scheme.Spec.mapIso e.toCommRingCatIso.op).symm

/-- The degree-zero spectrum identification when variables and coefficients share a universe. -/
noncomputable def degreeZeroSpecIso (σ : Type u) (R : Type u) [CommRing R] :
    Spec (.of (MvPolynomial.standardGrading σ R 0)) ≅ Spec (.of R) :=
  degreeZeroSpecIso'.{u, 0} σ R

/-- The canonical structure morphism from the projective spectrum of a standard graded
multivariable polynomial ring to the spectrum of its coefficient ring, allowing the variable
universe to be smaller than the coefficient universe. -/
noncomputable abbrev toSpec' (σ : Type u) (R : Type (max u v)) [CommRing R] :
    Proj (MvPolynomial.standardGrading σ R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (MvPolynomial.standardGrading σ R) ≫ (degreeZeroSpecIso'.{u, v} σ R).hom

/-- The canonical structure morphism when variables and coefficients share a universe. -/
noncomputable def toSpec (σ : Type u) (R : Type u) [CommRing R] :
    Proj (MvPolynomial.standardGrading σ R) ⟶ Spec (.of R) :=
  toSpec'.{u, 0} σ R

end MvPolynomialProj
end AlgebraicGeometry
