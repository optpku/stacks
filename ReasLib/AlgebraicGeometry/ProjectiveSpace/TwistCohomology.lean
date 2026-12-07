module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.GradedPieces
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections

/-!
# Cohomology of twists on standard projective space

This file identifies the cohomology modules of canonical twisting sheaves on standard projective
space.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.twistingSheaf

/-- A degree-`d` polynomial gives the global section of `𝒪(d)` represented at every
projective point by that polynomial with denominator one. -/
def polynomialSection
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (p : ProjectiveSpace.gradedPiece R n d) :
    (ProjectiveSpace.twistingSheaf R n d).val.obj (Opposite.op ⊤) :=
  Proj.AssociatedModule.degreeZeroToGlobalSections (ProjectiveSpace.grading R n)
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading (ProjectiveSpace.grading R n)) d)
    ⟨p.1, by simpa only [GradedModule.shiftGrading_apply, zero_add] using p.2⟩

/-- Taking the polynomial section preserves addition. -/
theorem polynomialSection_add
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (p q : ProjectiveSpace.gradedPiece R n d) :
    polynomialSection R n d (p + q) =
      polynomialSection R n d p + polynomialSection R n d q := by
  exact (Proj.AssociatedModule.degreeZeroToGlobalSections (ProjectiveSpace.grading R n)
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading (ProjectiveSpace.grading R n)) d)).map_add
    ⟨p.1, by simpa only [GradedModule.shiftGrading_apply, zero_add] using p.2⟩
    ⟨q.1, by simpa only [GradedModule.shiftGrading_apply, zero_add] using q.2⟩

/-- Polynomial sections respect the base-ring action induced by the structure morphism. -/
theorem polynomialSection_smul
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (r : R) (p : ProjectiveSpace.gradedPiece R n d) :
    polynomialSection R n d (r • p) =
      Scheme.Hom.globalSectionsMap (ProjectiveSpace.toSpec R n) r •
        polynomialSection R n d p := sorry

/-- The canonical `R`-linear polynomial-to-section map for a twist of projective space. -/
def polynomialToGlobalSections
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    ModuleCat.of R (ProjectiveSpace.gradedPiece R n d) ⟶
      (ModuleCat.restrictScalars
        (Scheme.Hom.globalSectionsMap (ProjectiveSpace.toSpec R n))).obj
          ((RingedSpace.moduleSectionsEvaluationFunctor
            (ProjectiveSpace.scheme R n).toRingedSpace ⊤).obj
              (ProjectiveSpace.twistingSheaf R n d)) :=
  ModuleCat.ofHom
    (X := ModuleCat.of R (ProjectiveSpace.gradedPiece R n d))
    (Y := (ModuleCat.restrictScalars
      (Scheme.Hom.globalSectionsMap (ProjectiveSpace.toSpec R n))).obj
        ((RingedSpace.moduleSectionsEvaluationFunctor
          (ProjectiveSpace.scheme R n).toRingedSpace ⊤).obj
            (ProjectiveSpace.twistingSheaf R n d)))
    { toFun := polynomialSection R n d
      map_add' := polynomialSection_add R n d
      map_smul' := polynomialSection_smul R n d }

/-- The canonical polynomial-to-`H⁰` map: take the fraction section with denominator one,
then apply the natural map from sections to their zeroth right derived functor. No inverse
or choice of a cohomology identification enters this construction. -/
def polynomialToCohomologyZero
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    ModuleCat.of R (ProjectiveSpace.gradedPiece R n d) ⟶
      Scheme.Hom.cohomology (ProjectiveSpace.toSpec R n)
        (ProjectiveSpace.twistingSheaf R n d) 0 :=
  polynomialToGlobalSections R n d ≫
    (ModuleCat.restrictScalars
      (Scheme.Hom.globalSectionsMap (ProjectiveSpace.toSpec R n))).map
        ((RingedSpace.moduleSectionsEvaluationFunctor
          (ProjectiveSpace.scheme R n).toRingedSpace ⊤).toRightDerivedZero.app
            (ProjectiveSpace.twistingSheaf R n d))

/-- The canonical polynomial-to-`H⁰` map is invertible over any commutative base ring,
in every twist in positive dimension, and in every nonnegative twist in dimension zero. -/
theorem polynomialToCohomologyZero_isIso
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (h : 0 < n ∨ 0 ≤ d) :
    IsIso (polynomialToCohomologyZero R n d) := sorry

/-- Degree-zero cohomology of the degree-`d` twisting sheaf on positive-dimensional standard
projective space is the degree-`d` homogeneous piece of the polynomial ring. -/
theorem cohomology_zero
    (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n) (d : ℤ) :
    IsIsomorphic
      (Scheme.Hom.cohomology (ProjectiveSpace.toSpec R n)
        (ProjectiveSpace.twistingSheaf R n d) 0)
      (ModuleCat.of R (ProjectiveSpace.gradedPiece R n d)) := by
  letI := polynomialToCohomologyZero_isIso R n d (Or.inl hn)
  exact ⟨(asIso (polynomialToCohomologyZero R n d)).symm⟩

/-- Cohomology of the degree-`d` twisting sheaf on positive-dimensional standard projective
space vanishes in every degree distinct from zero and the dimension. -/
theorem cohomology_isZero_of_ne
    (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n) (d : ℤ) (q : ℕ)
    (hq0 : q ≠ 0) (hqn : q ≠ n) :
    IsZero
      (Scheme.Hom.cohomology (ProjectiveSpace.toSpec R n)
        (ProjectiveSpace.twistingSheaf R n d) q) := sorry

/-- Top-degree cohomology of the degree-`d` twisting sheaf on positive-dimensional standard
projective space is the linear dual of the homogeneous piece in degree `-n - 1 - d`. -/
theorem cohomology_top
    (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n) (d : ℤ) :
    IsIsomorphic
      (Scheme.Hom.cohomology (ProjectiveSpace.toSpec R n)
        (ProjectiveSpace.twistingSheaf R n d) n)
      (ModuleCat.of R (ProjectiveSpace.topCohomologyDual R n d)) := sorry

/-- For a nonnegative twist on standard projective space, degree-zero cohomology is the
corresponding homogeneous piece of the polynomial ring. -/
theorem cohomology_zero_of_nonneg
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (hd : 0 ≤ d) :
    IsIsomorphic
      (Scheme.Hom.cohomology (ProjectiveSpace.toSpec R n)
        (ProjectiveSpace.twistingSheaf R n d) 0)
      (ModuleCat.of R (ProjectiveSpace.gradedPiece R n d)) := by
  letI := polynomialToCohomologyZero_isIso R n d (Or.inr hd)
  exact ⟨(asIso (polynomialToCohomologyZero R n d)).symm⟩

/-- For a negative twist on standard projective space, top-degree cohomology is the linear dual
of the homogeneous piece in degree `-n - 1 - d`. -/
theorem cohomology_top_of_neg
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (hd : d < 0) :
    IsIsomorphic
      (Scheme.Hom.cohomology (ProjectiveSpace.toSpec R n)
        (ProjectiveSpace.twistingSheaf R n d) n)
      (ModuleCat.of R (ProjectiveSpace.topCohomologyDual R n d)) := sorry

/-- Cohomology of a twisting sheaf on standard projective space vanishes outside the
degree-zero nonnegative-twist case and the top-degree negative-twist case. -/
theorem cohomology_isZero_of_not_cases
    (R : Type u) [CommRing R] (n q : ℕ) (d : ℤ)
    (h_zero : ¬ (q = 0 ∧ 0 ≤ d)) (h_top : ¬ (q = n ∧ d < 0)) :
    IsZero
      (Scheme.Hom.cohomology (ProjectiveSpace.toSpec R n)
        (ProjectiveSpace.twistingSheaf R n d) q) := sorry

end AlgebraicGeometry.ProjectiveSpace.twistingSheaf
