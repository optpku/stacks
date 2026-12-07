module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Twist

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

/-! Stacks 01MY uses the actual Serre twists of graded rings represented by integer submodules. -/

universe u

section

variable {A B : Type u} [CommRing A] [CommRing B]
  {calA : Nat → Submodule ℤ A} {calB : Nat → Submodule ℤ B}
  [GradedAlgebra calA] [GradedAlgebra calB]
  (psi : calA →+*ᵍ calB)

/- The canonical morphism on its natural domain, with a map of integral Serre algebras. -/
@[stacks 01MY] #check
  (AlgebraicGeometry.serreProjMap psi : AlgebraicGeometry.SerreProjMap psi)

#check
  (AlgebraicGeometry.SerreProjMap.serreProjMap_isCanonical psi :
    (AlgebraicGeometry.serreProjMap psi).IsCanonical)

#check
  (AlgebraicGeometry.SerreProjMap.existsUnique psi :
    ∃! c : AlgebraicGeometry.SerreProjMap psi, c.IsCanonical)

end
