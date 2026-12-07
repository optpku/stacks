module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk.Inverse

/-!
# Stalk comparison for the compact-support presheaf

The stalk isomorphism with its explicit forward and inverse maps. The forward
comparison, neighbourhood shrinking, and inverse construction are re-exported
from `Stalk.Inverse`.
-/

@[expose] public section

open CategoryTheory hiding Over
open CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [fQuasiFinite : LocallyQuasiFinite f]
  [fLocallyFiniteType : LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

include fQuasiFinite fLocallyFiniteType

/-- The finite-support presheaf stalk is naturally isomorphic to the coproduct of
abelian étale stalks at the same-field geometric lifts. -/
@[stacks 0F6P]
def lowerShriekPresheafStalkIso :
    lowerShriekPresheaf f ⋙ (toSmallEtalePoint ybar).presheafFiber ≅
      abelianStalkCoproduct f ybar where
  hom := lowerShriekPresheafStalkComparison f ybar
  inv := lowerShriekPresheafStalkComparisonInv f ybar
  hom_inv_id := lowerShriekPresheafStalkComparison_hom_inv_id f ybar
  inv_hom_id := lowerShriekPresheafStalkComparison_inv_hom_id f ybar

/-- The component of the finite-support stalk isomorphism at an abelian étale sheaf. -/
def lowerShriekPresheafStalkIso_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toSmallEtalePoint ybar).presheafFiber.obj ((lowerShriekPresheaf f).obj F) ≅
      (abelianStalkCoproduct f ybar).obj F :=
  (lowerShriekPresheafStalkIso f ybar).app F

/-- The forward map of `lowerShriekPresheafStalkIso` is the germ-sum comparison. -/
theorem lowerShriekPresheafStalkIso_hom :
    (lowerShriekPresheafStalkIso f ybar).hom =
      lowerShriekPresheafStalkComparison f ybar :=
  rfl

/-- The inverse map of `lowerShriekPresheafStalkIso` is the coproduct of stalk
maps from finite étale neighbourhoods. -/
theorem lowerShriekPresheafStalkIso_inv :
    (lowerShriekPresheafStalkIso f ybar).inv =
      lowerShriekPresheafStalkComparisonInv f ybar :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end
