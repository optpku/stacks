module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.ProjSpec.Canonical

/- 37.51.0.1: The integral and nonnegative relative spectra of the twists on `P = Proj(A)`
form a commutative two-square diagram with `U`, `L`, `X = Spec(A)`, and `Z = Spec(A₀)`. -/
@[stacks 0EKG] #check (AlgebraicGeometry.ProjSpec.RawInput.diagram :
  (R : AlgebraicGeometry.ProjSpec.RawInput) →
    AlgebraicGeometry.ProjSpec.Diagram R.toConstruction)
