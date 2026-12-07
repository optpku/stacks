module

import StacksCheckRecall
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

section

variable (S : Scheme.{u}) [IsNoetherian S]
variable (ωS : RingedSpace.ModuleDerived S.toRingedSpace)
variable (hωS : Scheme.IsDualizingComplex ωS)

/- Situation 48.20.1: `S` is a Noetherian scheme and `ωS` is a dualizing complex on `S`. -/
@[stacks 0AU4] #check
  (AlgebraicGeometry.Scheme.IsDualizingComplex (X := S) :
    RingedSpace.ModuleDerived S.toRingedSpace → Prop)

#check (hωS : Scheme.IsDualizingComplex ωS)

end
