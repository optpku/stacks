module

public import ReasLib.CategoryTheory.Sites.Over.Topos

/-!
# Composition of morphisms of topoi on slice sites

This module records the compatibility of the morphisms of topoi induced by
postcomposition on slice sites with composition in the ambient category.
-/

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

noncomputable section

universe uC vC w

namespace CategoryTheory.Over.Site

variable {C : Type uC} [Category.{vC} C]

variable (J : GrothendieckTopology C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

variable [Functor.IsContinuous (mapFunctor f) (J.over X) (J.over Y)]
    [Functor.IsCocontinuous (mapFunctor f) (J.over X) (J.over Y)]
    [HasWeakSheafify (J.over Y) (Type w)]
    [∀ P : (Over X)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasLeftKanExtension P]
    [∀ P : (Over X)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasPointwiseRightKanExtension P]
    [Functor.IsContinuous (mapFunctor g) (J.over Y) (J.over Z)]
    [Functor.IsCocontinuous (mapFunctor g) (J.over Y) (J.over Z)]
    [HasWeakSheafify (J.over Z) (Type w)]
    [∀ P : (Over Y)ᵒᵖ ⥤ Type w, (mapFunctor g).op.HasLeftKanExtension P]
    [∀ P : (Over Y)ᵒᵖ ⥤ Type w, (mapFunctor g).op.HasPointwiseRightKanExtension P]
    [Functor.IsContinuous (mapFunctor (f ≫ g)) (J.over X) (J.over Z)]
    [Functor.IsCocontinuous (mapFunctor (f ≫ g)) (J.over X) (J.over Z)]
    [∀ P : (Over X)ᵒᵖ ⥤ Type w, (mapFunctor (f ≫ g)).op.HasLeftKanExtension P]
    [∀ P : (Over X)ᵒᵖ ⥤ Type w,
      (mapFunctor (f ≫ g)).op.HasPointwiseRightKanExtension P]

/-- The inverse images of the composite slice morphism and of the composite arrow are
canonically isomorphic. This compares the chosen presentations, rather than asserting equality
of bundles containing chosen right adjoints and adjunctions (Stacks, Tags 03L5 and 0EYV). -/
def morphismOfTopoi_comp :
    (MorphismOfTopoiIn.comp (morphismOfTopoi J g) (morphismOfTopoi J f)).inverseImage ≅
      (morphismOfTopoi J (f ≫ g)).inverseImage :=
  Functor.sheafPushforwardContinuousComp' (Over.mapComp f g).symm
    (Type w) (J.over X) (J.over Y) (J.over Z)

/-- The direct-image comparison is the mate of the inverse-image comparison, using the
adjunctions stored in the two chosen geometric morphisms. Both directions are constructed
by the mate equivalence; no invertibility assertion is used to choose inverse data. -/
def morphismOfTopoi_comp_pushforward :
    (MorphismOfTopoiIn.comp (morphismOfTopoi J g) (morphismOfTopoi J f)).pushforward ≅
      (morphismOfTopoi J (f ≫ g)).pushforward :=
  conjugateIsoEquiv
    (MorphismOfTopoiIn.comp (morphismOfTopoi J g) (morphismOfTopoi J f)).adjunction
    (morphismOfTopoi J (f ≫ g)).adjunction (morphismOfTopoi_comp J f g).symm

/-- The slice composition comparisons intertwine the adjunction units. -/
theorem morphismOfTopoi_comp_unit (P : Sheaf (J.over Z) (Type w)) :
    (MorphismOfTopoiIn.comp (morphismOfTopoi J g) (morphismOfTopoi J f)).adjunction.unit.app P ≫
        (morphismOfTopoi_comp_pushforward J f g).hom.app
          ((MorphismOfTopoiIn.comp (morphismOfTopoi J g)
            (morphismOfTopoi J f)).inverseImage.obj P) =
      (morphismOfTopoi J (f ≫ g)).adjunction.unit.app P ≫
        (morphismOfTopoi J (f ≫ g)).pushforward.map
          ((morphismOfTopoi_comp J f g).inv.app P) :=
  unit_conjugateEquiv
    (MorphismOfTopoiIn.comp (morphismOfTopoi J g) (morphismOfTopoi J f)).adjunction
    (morphismOfTopoi J (f ≫ g)).adjunction (morphismOfTopoi_comp J f g).inv P

/-- The slice composition comparisons intertwine the adjunction counits. -/
theorem morphismOfTopoi_comp_counit (Q : Sheaf (J.over X) (Type w)) :
    (morphismOfTopoi J (f ≫ g)).inverseImage.map
        ((morphismOfTopoi_comp_pushforward J f g).hom.app Q) ≫
        (morphismOfTopoi J (f ≫ g)).adjunction.counit.app Q =
      (morphismOfTopoi_comp J f g).inv.app
          ((MorphismOfTopoiIn.comp (morphismOfTopoi J g)
            (morphismOfTopoi J f)).pushforward.obj Q) ≫
        (MorphismOfTopoiIn.comp (morphismOfTopoi J g)
          (morphismOfTopoi J f)).adjunction.counit.app Q :=
  conjugateEquiv_counit
    (MorphismOfTopoiIn.comp (morphismOfTopoi J g) (morphismOfTopoi J f)).adjunction
    (morphismOfTopoi J (f ≫ g)).adjunction (morphismOfTopoi_comp J f g).inv Q

end CategoryTheory.Over.Site
