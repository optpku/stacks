module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Acyclicity
import StacksCheckRecall

@[expose] public section

/- Lemma 20.11.6 (01ET): if a module is acyclic on all nonempty finite intersections of an open
cover, the specified Čech-to-total augmentation β is a quasi-isomorphism. -/
@[stacks 01ET]
#check @AlgebraicGeometry.RingedSpace.ModuleCech.IsAcyclicOnIntersections.cechToTotal_quasiIso

/- The normalized comparison and the object-level conclusion follow from β. -/
#check @AlgebraicGeometry.RingedSpace.ModuleCech.IsAcyclicOnIntersections.exists_comparison
#check @AlgebraicGeometry.RingedSpace.ModuleCech.IsAcyclicOnIntersections.isIsomorphic_cohomology

#check @AlgebraicGeometry.RingedSpace.ModuleCech.IsAcyclicOnIntersections
#check @AlgebraicGeometry.RingedSpace.ModuleCech.IsUnderlyingAcyclicOnIntersections
#check @AlgebraicGeometry.RingedSpace.ModuleCech.IsAcyclicOnIntersections.iff_underlying
#check @AlgebraicGeometry.RingedSpace.ModuleCech.IsAcyclicOnIntersections.of_underlying
