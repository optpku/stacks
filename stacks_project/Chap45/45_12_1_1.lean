module

public import stacks_project.Chap45.«45_12_1_1_ChernClasses»
import StacksCheckRecall

@[expose] public section

/- Stacks 0FI6: the alternating relation for the Chern classes derived from
axiom 0FI4 (4) of a cohomology theory. -/
@[stacks 0FI6] #check
  AlgebraicGeometry.ChernClass.ProjectiveBundleContext.chernClass_relation
