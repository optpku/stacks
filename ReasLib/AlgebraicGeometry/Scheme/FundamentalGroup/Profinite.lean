module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The profinite fundamental group of a connected scheme at a geometric point is
the automorphism group of its finite étale fiber functor, equipped with the
canonical profinite topology. -/
noncomputable def profiniteFundamentalGroup {X : Scheme.{u}} [ConnectedSpace X]
    {K : Type u} [Field K] [IsAlgClosed K] (point : Spec (.of K) ⟶ X) :
    ProfiniteGrp.{u + 1} :=
  ProfiniteGrp.of (Aut (Scheme.FiniteEtale.finiteFiber point))

/-- Both historical profinite wrappers use the finite étale fiber at the same
specified field-valued point. -/
theorem profiniteFundamentalGroup_eq_etaleFundamentalGroup
    {X : Scheme.{u}} [ConnectedSpace X] {K : Type u} [Field K] [IsAlgClosed K]
    (point : Spec (.of K) ⟶ X) :
    profiniteFundamentalGroup point =
      GeometricPoint.etaleFundamentalGroup X (GeometricPoint.of K point) := rfl

end AlgebraicGeometry.Scheme
