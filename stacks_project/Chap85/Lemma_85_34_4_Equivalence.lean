module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module.EnlargedAugmentation

/-! # Source-facing facade for the all-stage augmentation

The reusable ReasLib object is the ringed-topos morphism from the all-stage construction.  This
facade keeps the Chapter 85 import surface while avoiding the invalid degree-zero site map.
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

/-- The enlarged-universe compatibility facade points to the all-stage ToposHom owner. -/
abbrev enlargedAugmentation :
    RingedSite.ToposHom (etaleTotalRingedSite U) (spacesRingedSite X) :=
  spacesEtaleAugmentationToposHom a

/-- The facade preserves the all-stage geometric morphism. -/
theorem enlargedAugmentation_toTopos :
    (enlargedAugmentation a).toTopos = SmallCoefficients.spacesEtaleAugmentation U a := rfl

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
