module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiniteEtale
public import stacks_project.Chap58.Lemma_58_5_5

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

/-!
This source-facing file owns no chapter-level aliases.  The finite étale
geometric-fiber functor, postcomposition of geometric points, its base-change
comparison, and the induced continuous action are owned by the namespaced
`AlgebraicGeometry.Scheme.GeometricPoint` API.
-/

#check @GeometricPoint.finiteFiber
#check @GeometricPoint.map
#check @GeometricPoint.map_hom
#check @GeometricPoint.finiteFiberBaseChangeIso
#check @GeometricPoint.fiberAction
