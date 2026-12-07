module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Thickening.IsUniversalFirstOrder

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
  (T : Thickening.Over X) (U : Thickening.Over Y)
  [FormallyUnramified U.left.hom]
  [IsUniversalFirstOrder T] [IsUniversalFirstOrder U]
  (f : T.left.left ⟶ U.left.left)
  (sq : IsPullback f T.left.hom U.left.hom g) [Flat g]

/- Lemma 37.7.7 (1): in a cartesian square whose lower horizontal morphism is formally
unramified and whose vertical base morphism is flat, the ambient component of the canonical
map between universal first-order thickenings is flat. -/
@[stacks 04F9] #check
  (AlgebraicGeometry.Thickening.IsUniversalFirstOrder.comparison_flat g T U f sq :
    Flat (AlgebraicGeometry.Thickening.IsUniversalFirstOrder.comparison
      g T U f sq.toCommSq).right.left)

/- Lemma 37.7.7 (2): the conormal sheaves of the formally unramified morphisms are
computed on the defining closed immersions of their universal first-order thickenings. -/
@[stacks 04F9] #check
  (AlgebraicGeometry.Thickening.IsUniversalFirstOrder.comparison_conormalMap_isIso g T U f sq :
    IsIso (AlgebraicGeometry.Scheme.Hom.Conormal.map
      (⟨AlgebraicGeometry.Thickening.IsUniversalFirstOrder.comparison_comm g T U f sq.toCommSq⟩ :
        CommSq f T.hom.left U.hom.left
          (AlgebraicGeometry.Thickening.IsUniversalFirstOrder.comparison
            g T U f sq.toCommSq).right.left)))

end AlgebraicGeometry.Thickening.IsUniversalFirstOrder
