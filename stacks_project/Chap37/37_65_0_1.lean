module

import ReasLib.AlgebraicGeometry.Scheme.Normalization.IntegralClosurePullback
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory Limits

universe u

/- 37.65.0.1: if `B` is the integral closure of a Dedekind domain `A` in a finite
extension of `FractionRing A`, then the normalization of the pullback of
`X ⟶ Spec(A)` to `Spec(B)` maps to the displayed commutative pullback diagram.
This is a diagram check using `pullback.condition`, rather than a separate
normalization property. -/
@[stacks 09IK] #check
  ((by
    intro A L _ _ _ _ _ _ _ X f _ _
    letI : IsDedekindDomain (integralClosure A L) :=
      FractionRing.IntegralClosure.isDedekind_of_finite_extension
    let g : Spec (CommRingCat.of (integralClosure A L)) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A L)))
    exact congrArg (fun h => (pullback f g).normalizationTo ≫ h)
      (pullback.condition (f := f) (g := g))) :
    ∀ (A L : Type u) [CommRing A] [IsDedekindDomain A] [Field L]
      [Algebra A L] [Algebra (FractionRing A) L]
      [IsScalarTower A (FractionRing A) L] [FiniteDimensional (FractionRing A) L]
      (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)) [Flat f]
      [Scheme.Hom.FiniteType f],
    let B := integralClosure A L
    -- Local instance justification (search instability): the nonseparable finite-extension theorem supplies the canonical Dedekind structure needed for normalization prerequisites.
    letI : IsDedekindDomain B :=
      FractionRing.IntegralClosure.isDedekind_of_finite_extension
    let g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B))
    let X_B := pullback f g
    X_B.normalizationTo ≫ (pullback.fst f g ≫ f) =
      X_B.normalizationTo ≫ (pullback.snd f g ≫ g))
