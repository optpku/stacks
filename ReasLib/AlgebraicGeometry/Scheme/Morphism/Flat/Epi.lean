module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Flat

/-- A surjective flat morphism of schemes is an epimorphism. -/
theorem epi_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] : Epi f :=
  epi_of_flat_of_surjective f

end AlgebraicGeometry.Flat
