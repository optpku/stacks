module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyUnramified.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.BaseChange

/-!
# Universal first-order thickenings and base change

Universality to first order is preserved by cartesian base change. For a formally unramified
closed part, the canonical comparison between universal first-order thickenings is flat under
flat base change, and the associated conormal comparison is an epimorphism.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Thickening.IsUniversalFirstOrder

/-- Universality to first order is preserved by a cartesian base change of both the closed
and ambient schemes of a thickening. -/
theorem of_isPullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    (T : Thickening.Over X) (U : Thickening.Over Y)
    (k : (Thickening.Over.map g).obj T ⟶ U)
    (leftSq : IsPullback k.left.left T.left.hom U.left.hom g)
    (rightSq : IsPullback k.right.left T.right.hom U.right.hom g)
    [IsUniversalFirstOrder U] : IsUniversalFirstOrder T := sorry

/-- If the target closed part is formally unramified, the ambient component of the canonical
comparison between universal first-order thickenings is flat when the base morphism is flat. -/
instance comparison_flat {X Y : Scheme.{u}} (g : X ⟶ Y)
    (T : Thickening.Over X) (U : Thickening.Over Y)
    [FormallyUnramified U.left.hom]
    [IsUniversalFirstOrder T] [IsUniversalFirstOrder U]
    (f : T.left.left ⟶ U.left.left)
    (sq : IsPullback f T.left.hom U.left.hom g) [Flat g] :
    Flat (comparison g T U f sq.toCommSq).right.left := sorry

/-- The canonical comparison identifies the closed part with the pullback of the target
closed immersion. This uses universality of both first-order thickenings. -/
theorem comparison_isPullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    (T : Thickening.Over X) (U : Thickening.Over Y)
    [FormallyUnramified U.left.hom]
    [IsUniversalFirstOrder T] [IsUniversalFirstOrder U]
    (f : T.left.left ⟶ U.left.left)
    (sq : IsPullback f T.left.hom U.left.hom g) :
    IsPullback f T.hom.left U.hom.left
      (comparison g T U f sq.toCommSq).right.left := sorry

/-- Flat base change identifies the conormal sheaves of the defining closed immersions of
universal first-order thickenings. These are the conormal sheaves of the formally unramified
morphisms; no immersion hypothesis on the morphisms to the bases is required. -/
theorem comparison_conormalMap_isIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    (T : Thickening.Over X) (U : Thickening.Over Y)
    [FormallyUnramified U.left.hom]
    [IsUniversalFirstOrder T] [IsUniversalFirstOrder U]
    (f : T.left.left ⟶ U.left.left)
    (sq : IsPullback f T.left.hom U.left.hom g) [Flat g] :
    IsIso (Scheme.Hom.Conormal.map
      (⟨comparison_comm g T U f sq.toCommSq⟩ :
        CommSq f T.hom.left U.hom.left
          (comparison g T U f sq.toCommSq).right.left)) := by
  letI : IsClosedImmersion T.hom.left := T.prop.toIsClosedImmersion
  letI : IsClosedImmersion U.hom.left := U.prop.toIsClosedImmersion
  let hT : IsImmersion T.hom.left :=
    { isLocallyClosed_range := T.hom.left.isClosedEmbedding.2.isLocallyClosed }
  let hU : IsImmersion U.hom.left :=
    { isLocallyClosed_range := U.hom.left.isClosedEmbedding.2.isLocallyClosed }
  let hflat : Flat (comparison g T U f sq.toCommSq).right.left := comparison_flat g T U f sq
  exact @Scheme.Hom.Conormal.map_isIso_of_isPullback_of_flat
    (Z := T.left.left) (X := T.right.left) (Z' := U.left.left) (X' := U.right.left)
    (f := f) (i := T.hom.left) (i' := U.hom.left)
    (g := (comparison g T U f sq.toCommSq).right.left)
    hT hU hflat (comparison_isPullback g T U f sq)

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
  (T : Thickening.Over X) (U : Thickening.Over Y)
  (k : (Thickening.Over.map g).obj T ⟶ U)
  (leftSq : IsPullback k.left.left T.left.hom U.left.hom g)
  (rightSq : IsPullback k.right.left T.right.hom U.right.hom g)
  [h_unramified : FormallyUnramified U.left.hom]
  [h_universal : IsUniversalFirstOrder U]

include leftSq rightSq h_unramified h_universal

/-- For a cartesian base change of a universal first-order thickening along a formally
unramified closed part, the conormal comparison induced by the morphism of thickenings is an
epimorphism. -/
theorem conormalMap_epi :
    Epi (Scheme.Hom.Conormal.map
      (⟨by
        have hw := congrArg
          (fun a : ((Thickening.Over.map g).obj T).left ⟶ U.right ↦ a.left)
          (MorphismProperty.Arrow.w k)
        change k.left.left ≫ U.hom.left = T.hom.left ≫ k.right.left at hw
        exact hw⟩ :
        CommSq k.left.left T.hom.left U.hom.left k.right.left)) := sorry

end AlgebraicGeometry.Thickening.IsUniversalFirstOrder
