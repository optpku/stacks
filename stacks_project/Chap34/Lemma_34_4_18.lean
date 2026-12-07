module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig

open CategoryTheory

universe u

/- Lemma 34.4.18 (1): for composable morphisms of schemes `f : X ⟶ Y` and
`g : Y ⟶ Z`, the associated big étale morphisms of topoi compose up to the
canonical invertible 2-morphism, represented by a natural isomorphism of pushforwards. -/
@[stacks 021J] #check
  (AlgebraicGeometry.Scheme.Etale.Big.morphismOfTopoi_comp :
    ∀ {X Y Z : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
      (CategoryTheory.MorphismOfTopoiIn.comp
          (AlgebraicGeometry.Scheme.Etale.Big.morphismOfTopoi g)
          (AlgebraicGeometry.Scheme.Etale.Big.morphismOfTopoi f)).pushforward ≅
        (AlgebraicGeometry.Scheme.Etale.Big.morphismOfTopoi (f ≫ g)).pushforward)

/- Lemma 34.4.18 (2): for composable morphisms of schemes `f : X ⟶ Y` and
`g : Y ⟶ Z`, the associated small étale morphisms of topoi satisfy
`g_small ∘ f_small = (g ∘ f)_small`. -/
@[stacks 021J] #check
  (AlgebraicGeometry.Scheme.Etale.SmallToBig.smallMorphism_comp :
    ∀ {X Y Z : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
      CategoryTheory.MorphismOfTopoiIn.comp
          (AlgebraicGeometry.Scheme.Etale.SmallToBig.smallMorphism g)
          (AlgebraicGeometry.Scheme.Etale.SmallToBig.smallMorphism f) =
        AlgebraicGeometry.Scheme.Etale.SmallToBig.smallMorphism (f ≫ g))
