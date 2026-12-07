module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.TwistedSections.Cohomology

/-!
# Canonical graded action on twisted cohomology

The canonical action on truncated tensor-twist cohomology is
`GradedSections.Cohomology.instModule`, specialized to
`TwistedSections.Cohomology.truncated`. Its homogeneous computation rules are
`TwistedSections.Cohomology.smul_of` and `TwistedSections.Cohomology.degree_smul`;
the underlying multiplication morphisms are `TwistedSections.twistMap` and
`TwistedSections.actionMap`.
-/
