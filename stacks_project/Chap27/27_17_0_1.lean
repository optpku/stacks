module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Module
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory

/- 27.17.0.1: the Veronese formula uses the original algebra map `psi`. -/
@[stacks 01O6] #check @AlgebraicGeometry.Scheme.Modules.relativeProjTilde_def

#check @AlgebraicGeometry.Scheme.Modules.relativeProjTilde
#check @AlgebraicGeometry.Scheme.Modules.RelativeProjTestQuadruple
