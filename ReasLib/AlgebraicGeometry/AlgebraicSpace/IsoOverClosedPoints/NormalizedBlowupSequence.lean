module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.NormalizedSequence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverClosedPoints.Excision

/-!
# Normalized-blowup factorizations and elementary étale excision

Finite normalized-blowup factorizations of a normal algebraic space over a finite family of closed points can
be detected on affine elementary étale neighborhoods of those points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism that is an isomorphism away from finitely many distinct closed points
of a normal decent algebraic space with finitely many irreducible components on compact opens
factors into normalized closed-point blowups over those points if and only if its
excision base changes factor into normalized closed-point blowups over the distinguished
points of affine elementary étale neighborhoods.

Normality ensures that a normalized blowup at one marked point is an isomorphism
away from that point, including at the other marked points. -/
theorem existsNormalizedBlowupSequence_iff {ι : Type v} [Finite ι] {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsDecent X] [IsNormal X]
    [HasFiniteIrreducibleComponentsOnCompactOpens X] (x : ι → Points X)
    (hx : ∀ i, x i ∈ closedPoints (Points X)) (hx_inj : Function.Injective x)
    (U : ∀ i, EtaleNeighborhood X (x i)) (hU_affine : ∀ i, IsAffine (U i).scheme)
    (hU_elem : ∀ i, (U i).IsElementary)
    (hU : supportedOnRange X x U) (Y : IsoOverClosedPoints X x hx) :
    FactorsAsNormalizedBlowups Y.obj.hom (Set.range x) ↔
      ∀ i, FactorsAsNormalizedBlowups
        (((excisionFamilyFunctor X x hx hx_inj U hU_affine hU_elem hU).obj Y i).obj.hom)
        {ofOver.pointsEquiv (U i).toOver (U i).point} :=
  sorry

end AlgebraicGeometry.AlgebraicSpace
