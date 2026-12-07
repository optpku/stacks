module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.ReductionPossible
import StacksCheckRecall

@[expose] public section

/- Lemma 54.8.8: uniform annihilation of the cokernels of the normalized traces
on normal modifications implies reduction to rational singularities. -/
@[stacks 0B4S] #check @RationalSingularity.ofTraceCokernelAnnihilatedBy
