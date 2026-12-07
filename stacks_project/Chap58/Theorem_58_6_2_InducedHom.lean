module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup
public import stacks_project.Chap58.Theorem_58_6_2_Fiber

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped FintypeCatDiscrete

universe u

/-!
This source-facing file owns no chapter-level aliases.  The induced homomorphism,
restriction functor, and fibre-isomorphism homomorphism are owned by the
namespaced `AlgebraicGeometry.Scheme.GeometricPoint` API.
-/

#check @GeometricPoint.fundamentalGroupMap
#check @GeometricPoint.fundamentalGroupRestriction
#check @GeometricPoint.autHom
