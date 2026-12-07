module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits.Coproduct

/-!
# Explicit coproduct availability for differential graded modules

The named witnesses below use the concrete direct-sum cofans and their universal properties
from `Limits.Coproduct`. Consumers can bind these witnesses locally for a specified family.
The index universe is independent of the algebra universe; the module universe is large
enough to contain the indexed direct sum, as in the concrete construction.
-/

@[expose] public section

universe u v w x

open CategoryTheory CategoryTheory.Limits

namespace LeftDifferentialGradedModule.Coproduct

/-- The specified family of left DG modules has a coproduct, witnessed by its concrete
direct-sum cofan. This is a named witness for local instance bindings. -/
theorem hasColimit {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, x} R}
    {I : Type v} (M : I → LeftDifferentialGradedModule.{u, max v w} A) :
    HasColimit (Discrete.functor M) :=
  HasColimit.mk ⟨cofan M, isColimit M⟩

end LeftDifferentialGradedModule.Coproduct

namespace DifferentialGradedModule.Coproduct

/-- The specified family of right DG modules has a coproduct, witnessed by its concrete
direct-sum cofan. This is a named witness for local instance bindings. -/
theorem hasColimit {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, x} R}
    {I : Type v} (M : I → DifferentialGradedModule.{u, max v w} A) :
    HasColimit (Discrete.functor M) :=
  HasColimit.mk ⟨cofan M, isColimit M⟩

end DifferentialGradedModule.Coproduct
