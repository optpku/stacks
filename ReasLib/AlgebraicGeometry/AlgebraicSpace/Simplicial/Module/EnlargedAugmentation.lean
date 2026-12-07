module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module

/-! # All-stage augmentation as a ringed-topos morphism

The simplicial augmentation is represented by the all-stage `ToposHom` supplied by
`spacesEtaleAugmentationRinged`.  This module is the ReasLib owner for the facade used by
source-facing Chapter 85 files; no degree-zero site functor is introduced.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open RingedSite
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

/-- The all-stage ringed-topos augmentation used by downstream constructions. -/
abbrev spacesEtaleAugmentationToposHom :
    RingedSite.ToposHom (etaleTotalRingedSite U) (spacesRingedSite X) :=
  spacesEtaleAugmentationRinged U a

/-- The underlying geometric morphism is the all-stage augmentation. -/
theorem spacesEtaleAugmentationToposHom_toTopos :
    (spacesEtaleAugmentationToposHom a).toTopos =
      SmallCoefficients.spacesEtaleAugmentation U a := rfl

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
