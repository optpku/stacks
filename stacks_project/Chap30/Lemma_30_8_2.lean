module

import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology.Naturality
import StacksCheckRecall

universe u

/- Lemma 30.8.2

There is a single family of twist-cohomology identifications for all coefficient rings,
positive dimensions and twists. Both ends of every coefficient and multiplication comparison
use this same family. Coefficient compatibility uses the actual homogeneous-fraction sheaf
map and the canonical forward resolution comparisons with additive sheaf cohomology. -/
@[stacks 01XV] #check
  (AlgebraicGeometry.ProjectiveSpace.twistingSheaf.cohomology_naturality_sharedIdentifications :
    ∃ (zeroIdent : AlgebraicGeometry.ProjectiveSpace.twistingSheaf.ZeroIdentifications.{u})
      (topIdent : AlgebraicGeometry.ProjectiveSpace.twistingSheaf.TopIdentifications.{u}),
      (∀ (R R' : Type u) [CommRing R] [CommRing R'] (φ : R →+* R')
        (n : ℕ) (hn : 0 < n) (d : ℤ),
        AlgebraicGeometry.ProjectiveSpace.twistingSheaf.BaseChangeCompatibleWith φ n d
          (zeroIdent R n hn d) (topIdent R n hn d)
          (zeroIdent R' n hn d) (topIdent R' n hn d)) ∧
      (∀ (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n) (d : ℤ) (m : ℕ)
        (f : MvPolynomial (Fin (n + 1)) R)
        (hf : f ∈ AlgebraicGeometry.ProjectiveSpace.grading R n m),
        AlgebraicGeometry.ProjectiveSpace.twistingSheaf.MulCompatibleWith n d m f hf
          (zeroIdent R n hn d) (topIdent R n hn d)
          (zeroIdent R n hn (d + (m : ℤ))) (topIdent R n hn (d + (m : ℤ)))))
