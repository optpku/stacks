module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalClosed
open LocallyRingedSpace.Hom
open RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction
open Scheme
open Scheme.Hom

noncomputable section

universe u

/- Example 48.20.11 -/
-- The source-facing facade follows the explicit comparison-hom API.  In particular,
-- no comparison is selected from the proposition `IsIsomorphic`.
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.DerivedQCoh.normalizedDualizingTrace
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.DerivedQCoh.normalizedDualizingHomEquiv
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properNormalizedSheafyTraceMap
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properNormalizedSheafyTraceMap_isIso
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properNormalizedSheafyTraceMap_eq_trace

-- The bounded-above coherent sheafy specialization uses the canonical opens-site
-- monoidal structure, and exposes its normalized trace and omega formulas.
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properTraceMap_omega
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properNormalizedTrace_eq
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properDualizingTraceMap_eq_trace
@[stacks 0B6X] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properDualizingTraceIso

end
