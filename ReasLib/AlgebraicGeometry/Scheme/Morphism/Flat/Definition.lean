module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat

universe u

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

/-- Compatibility abbreviation for `AlgebraicGeometry.Flat`. Use `Flat` in new code. -/
abbrev isFlatMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop := Flat f

end AlgebraicGeometry
