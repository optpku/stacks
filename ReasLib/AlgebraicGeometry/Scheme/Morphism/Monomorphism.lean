module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A compatibility alias for the existing universally-injective API. -/
abbrev injectiveOfMono {X Y : Scheme.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective f := AlgebraicGeometry.Scheme.Hom.injective f

end AlgebraicGeometry.Scheme.Hom
