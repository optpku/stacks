module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Abelian

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable [AlgebraicStack X] [IsLocallyNoetherian X]

/-- The inclusion of coherent modules into quasi-coherent modules. -/
abbrev Coh.qCohLift : Coh X ⥤ QCoh X :=
  Coh.toQCoh

end AlgebraicGeometry.AlgebraicStack
