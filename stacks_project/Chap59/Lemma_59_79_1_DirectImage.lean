module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Adjunction.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace StacksProject.Chap59

/-- The direct-image functor on abelian sheaves induced by the small étale pullback along a scheme
morphism. -/
noncomputable abbrev etaleDirectImage {X Z : Scheme.{u}} (i : Z ⟶ X) :
    Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  Scheme.etaleAbelianPushforward i

end StacksProject.Chap59

namespace AlgebraicGeometry

/- Preserve the chapter's old spelling as a name-resolution alias, without declaring
a second direct-image functor in the library namespace. -/
export StacksProject.Chap59 (etaleDirectImage)

/- Exactness of the small étale direct-image functor for a closed immersion. -/
#check (AlgebraicGeometry.Scheme.Etale.directImage_exact_of_isClosedImmersion :
  ∀ {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i],
    exactFunctor
      (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
      ((Scheme.smallEtalePullback i).sheafPushforwardContinuous AddCommGrpCat.{u}
        X.smallEtaleTopology Z.smallEtaleTopology))

end AlgebraicGeometry
