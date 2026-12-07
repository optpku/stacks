module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

/- Definition 59.71.1 (1): a sheaf of sets on `Xₑₜ` is constructible when every affine open admits
a finite constructible locally closed decomposition on which the restriction is finite locally
constant. -/
@[stacks 03RW] #check @CategoryTheory.Sheaf.IsConstructibleEtaleSet

/- Definition 59.71.1 (2): a sheaf of abelian groups on `Xₑₜ` is constructible when every affine
open admits a finite constructible locally closed decomposition on which the restriction is finite
locally constant. -/
@[stacks 03RW] #check @CategoryTheory.Sheaf.IsConstructibleEtaleAddCommGrp

/- Definition 59.71.1 (3): for a Noetherian ring `Λ`, a sheaf of `Λ`-modules on `Xₑₜ` is
constructible when every affine open admits a finite constructible locally closed decomposition on
which the restriction is locally constant of finite type. -/
@[stacks 03RW] #check @CategoryTheory.Sheaf.IsConstructibleEtaleModule

end CategoryTheory.Sheaf
