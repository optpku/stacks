module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}
variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]
variable [MonoidalClosed (ModuleDerived X)]

/- Lemma 20.50.5 (1): the closed-monoidal dual of a perfect object of `D(𝒪_X)` is
perfect. -/
@[stacks 08DQ "(1)"]
#check @IsPerfect.dual

/- Lemma 20.50.5 (2): the canonical map from a perfect object to its bidual is an
isomorphism. -/
@[stacks 08DQ "(2)"]
#check fun {K : ModuleDerived X} (hK : IsPerfect K) ↦
  hK.isRightDualizable.isIso_bidualComparison

/- Lemma 20.50.5 (3): tensoring with the dual of a perfect object canonically represents
the internal Hom out of that object. -/
@[stacks 08DQ "(3)"]
#check fun {K : ModuleDerived X} (hK : IsPerfect K) (M : ModuleDerived X) ↦
  hK.isRightDualizable.isIso_tensorComparison M

/- Lemma 20.50.5 (4): global hypercohomology of `M ⊗ MonoidalClosed.dual K`
in degree zero is naturally isomorphic to `Hom(K, M)` as an additive group, compatibly
with the canonical tensor-unit comparison. -/
@[stacks 08DQ "(4)"]
#check @IsPerfect.globalHypercohomologyZero_duality

end AlgebraicGeometry.RingedSpace.ModuleDerived
