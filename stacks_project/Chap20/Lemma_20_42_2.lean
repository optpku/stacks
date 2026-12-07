module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.Cohomology
import StacksCheckRecall

@[expose] public section

namespace AlgebraicGeometry.RingedSpace

/- Lemma 20.42.2 (08DJ) uses actual K-injective sheaf Hom and the canonical
K-flat tensor. The normalized actual H⁰ comparison recovers the same 08DI
currying map, including its compatibility with the total-derived tensor owner. -/
@[stacks 08DJ]
#check @ModuleDerived.InternalHom.actualInternalHomTensorIso

#check @CategoryTheory.MonoidalClosed.internalHomTensorIso_natural_left
#check @CategoryTheory.MonoidalClosed.internalHomTensorIso_natural_middle
#check @ModuleDerived.InternalHom.actualInternalHomTensorIso_natural_right
#check @ModuleDerived.InternalHom.actualInternalHomTensorIso_naturality
#check @ModuleDerived.InternalHom.actualHomToGlobalH0
#check @ModuleDerived.InternalHom.actualHomToGlobalH0_bijective
#check @ModuleDerived.InternalHom.actualHomToGlobalH0_natural_right
#check @ModuleDerived.InternalHom.actualHomToGlobalH0_naturality
#check @ModuleDerived.InternalHom.actualHomToGlobalH0_internalHomTensorIso
#check @ModuleDerived.InternalHom.actualTensorHomEquiv_total

end AlgebraicGeometry.RingedSpace
