module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.Cohomology
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}
variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
variable [ModuleDerived.KFlat.TensorDescends X] [ModuleDerived.KFlat.IsLocalization X]

/- Lemma 20.42.8 (08I1): the tensor comparison uses the canonical K-flat tensor and
 the concrete closed owner computing K-injective sheaf RHom. -/
@[stacks 08I1 "canonical derived tensor/dual comparison"]
#check fun (L M : ModuleDerived X) ↦
  letI := ModuleDerived.InternalHom.monoidalClosed X
  MonoidalClosed.Dual.tensorComparison L M

@[stacks 08I1 "identification with actual sheaf RHom"]
#check @ModuleDerived.InternalHom.monoidalClosed_ihom_obj

/- The induced map has the actual H⁰ group as its source. Its normalization identifies
 it uniquely with the categorical comparison, and includes functoriality in M. -/
@[stacks 08I1 "normalized global hypercohomology dual comparison"]
#check @ModuleDerived.InternalHom.globalHypercohomologyZero_homComparison

/- Reusable categorical formulas remain available independently of this specialization. -/
#check @MonoidalClosed.Dual.homComparison
#check @MonoidalClosed.Dual.homComparison_apply
#check @MonoidalClosed.Dual.homComparison_natural_apply

end AlgebraicGeometry.RingedSpace
