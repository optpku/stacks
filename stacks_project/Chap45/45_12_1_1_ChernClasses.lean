module

public import ReasLib.AlgebraicGeometry.ChernClass.ProjectiveBundle

@[expose] public section

open AlgebraicGeometry.ChernClass

/-! Checks for the projective-bundle Chern constructions derived from a theory. -/
#check @AlgebraicGeometry.ChernClass.CohomologyTheory.projectiveBundleContext
#check @AlgebraicGeometry.ChernClass.CohomologyTheory.projectiveBundleEquiv
#check @AlgebraicGeometry.ChernClass.CohomologyTheory.projectiveBundleEquiv_apply
#check @AlgebraicGeometry.ChernClass.ProjectiveBundleContext.tautologicalFirstChernClass
#check @AlgebraicGeometry.ChernClass.ProjectiveBundleContext.tautologicalFirstChernClass_def
#check @AlgebraicGeometry.ChernClass.ProjectiveBundleContext.signedChernCoordinates
#check @AlgebraicGeometry.ChernClass.ProjectiveBundleContext.projectiveBundleEquiv_signedChernCoordinates
#check @AlgebraicGeometry.ChernClass.ProjectiveBundleContext.chernClass
#check @AlgebraicGeometry.ChernClass.ProjectiveBundleContext.chernClass_zero
#check @AlgebraicGeometry.ChernClass.ProjectiveBundleContext.chernClass_relation
