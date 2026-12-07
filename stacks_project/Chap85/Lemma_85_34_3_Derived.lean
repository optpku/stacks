module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module.EnlargedAugmentation

/-!
# The all-stage spaces-étale augmentation

The augmentation is presented by the genuine all-stage ringed-topos morphism.  The former
site-level degree-zero functor is deliberately not exported: it does not define a morphism of
sites for a general simplicial augmentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open Functor
open RingedSite
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

/-- Source-facing name for the all-stage augmentation as a morphism of ringed topoi. -/
abbrev spacesEtaleAugmentationHom :
    RingedSite.ToposHom (etaleTotalRingedSite U) (spacesRingedSite X) :=
  spacesEtaleAugmentationToposHom a

/-- The source-facing augmentation has the all-stage underlying geometric morphism. -/
theorem spacesEtaleAugmentationHom_toTopos :
    (spacesEtaleAugmentationHom a).toTopos =
      SmallCoefficients.spacesEtaleAugmentation U a := rfl

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
