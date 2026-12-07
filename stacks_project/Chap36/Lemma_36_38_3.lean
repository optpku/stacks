module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Affine
import StacksCheckRecall

universe u

/- Lemma 36.38.3 (1): for an affine scheme `Spec R`, the group `K₀(Spec R)` is
additively equivalent to the projective-module group `K₀(R)` via the canonical
normalized perfect-derived comparison. -/
@[stacks 0FDH] #check
  (AlgebraicGeometry.Scheme.K0.canonicalAffineEquiv :
    ∀ (R : CommRingCat.{u}),
      AlgebraicGeometry.Scheme.K0 (AlgebraicGeometry.Spec R) ≃+
        CategoryTheory.ModuleCat.K0.projective R)

/- The comparison and its inverse agree with degree-zero finite projective modules. -/
#check
  (AlgebraicGeometry.Scheme.K0.canonicalAffineEquiv_apply_degreeZero :
    ∀ (R : CommRingCat.{u}) (M : CategoryTheory.ModuleCat.FiniteProjective R)
      (K : CategoryTheory.PerfectDerived R)
      (_ : K.obj ≅
        (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj),
      AlgebraicGeometry.Scheme.K0.canonicalAffineEquiv R
          ((AlgebraicGeometry.Scheme.K0.affineDerivedEquiv R).symm
            (CategoryTheory.TriangulatedK0.of K)) =
        CategoryTheory.ModuleCat.K0.projectiveOf R M)

#check
  (AlgebraicGeometry.Scheme.K0.canonicalAffineEquiv_symm_apply_projectiveOf_degreeZero :
    ∀ (R : CommRingCat.{u}) (M : CategoryTheory.ModuleCat.FiniteProjective R)
      (K : CategoryTheory.PerfectDerived R)
      (_ : K.obj ≅
        (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj),
      (AlgebraicGeometry.Scheme.K0.canonicalAffineEquiv R).symm
          (CategoryTheory.ModuleCat.K0.projectiveOf R M) =
        (AlgebraicGeometry.Scheme.K0.affineDerivedEquiv R).symm
          (CategoryTheory.TriangulatedK0.of K))

/- Lemma 36.38.3 (2): if `R` is Noetherian, the group `K₀'(Spec R)` is
additively equivalent to the finite-module group `K₀'(R)`. -/
@[stacks 0FDH] #check
  (AlgebraicGeometry.Scheme.K0'.affineEquiv :
    ∀ (R : CommRingCat.{u}) [IsNoetherianRing R],
      AlgebraicGeometry.Scheme.K0' (AlgebraicGeometry.Spec R) ≃+
        CategoryTheory.ModuleCat.K0.finite R)
