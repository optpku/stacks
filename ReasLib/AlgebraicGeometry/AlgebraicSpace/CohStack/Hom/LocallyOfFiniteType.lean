module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmoothLocal.Properties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.MorphismProperty
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFiniteType

/-!
# Locally finite type morphisms of lifted groupoid fibrations
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver
open AlgebraicGeometry.AlgebraicSpace.CohStack (AlgebraicStack)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack.Hom

/-- A 1-morphism `f : X ⟶ Y` of categories fibred in groupoids over `Over S`, in
the Hom-universe of `CohStack.toGroupoids`, is locally of finite type if some
commutative square with algebraic-space vertices, smooth vertical arrows, and
surjective source atlas has locally-of-finite-type top arrow. -/
class LocallyOfFiniteType {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) : Prop where
  /-- There is a smooth presentation of `f` by algebraic spaces whose source
  atlas is surjective and whose top arrow is locally of finite type. -/
  exists_surjective_smooth_presentation :
    ∃ (U V : AlgebraicSpace S) (a : Classifying.toGroupoids U ⟶ X)
      (b : Classifying.toGroupoids V ⟶ Y) (h : U ⟶ V),
      IsSmoothSurjectivePresentation f a b h ∧
        AlgebraicSpace.LocallyOfFiniteType h

/-- A 1-morphism is locally of finite type if and only if it admits a smooth
algebraic-space presentation with surjective source atlas and
locally-of-finite-type top arrow. -/
theorem locallyOfFiniteType_iff {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) :
    LocallyOfFiniteType f ↔
      ∃ (U V : AlgebraicSpace S) (a : Classifying.toGroupoids U ⟶ X)
        (b : Classifying.toGroupoids V ⟶ Y) (h : U ⟶ V),
        IsSmoothSurjectivePresentation f a b h ∧
          AlgebraicSpace.LocallyOfFiniteType h :=
  ⟨fun h ↦ h.exists_surjective_smooth_presentation, fun h ↦ ⟨h⟩⟩

namespace LocallyOfFiniteType

/-- On representable morphisms of algebraic stacks, smooth presentations test
local finite type exactly when every representing algebraic-space morphism is
locally of finite type (Stacks, Section 101.17). -/
theorem iff_has {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (hf : Classifying.relativelyRepresentableByAlgebraicSpaces f) :
    LocallyOfFiniteType f ↔ has (@AlgebraicSpace.LocallyOfFiniteType S) f :=
  (locallyOfFiniteType_iff f).trans
    (has_iff_exists_smoothPresentation (@AlgebraicSpace.LocallyOfFiniteType S) f hf).symm

/-- Local finite type in the lifted presentation is the shared property of the
original representable morphism. This uses the common property transport. -/
theorem homULiftMap_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicGeometry.AlgebraicStack X] [AlgebraicGeometry.AlgebraicStack Y]
    (f : X ⟶ Y) (hf : AlgebraicGeometry.relativelyRepresentableByAlgebraicSpaces f) :
    LocallyOfFiniteType (Classifying.homULiftMap f) ↔
      AlgebraicGeometry.Groupoids.Hom.LocallyOfFiniteType f :=
  (iff_has _ ((Classifying.homULiftMap_representable_iff f).mpr hf)).trans ((has_homULiftMap_iff _ f).trans (AlgebraicGeometry.Groupoids.Hom.LocallyOfFiniteType.iff_has f hf).symm)


/-- The identity 1-morphism of an algebraic stack is locally of finite type. -/
instance id {S : Scheme.{u}}
    {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    [AlgebraicStack X] : LocallyOfFiniteType (𝟙 X) :=
  sorry

/-- A morphism of algebraic spaces that is locally of finite type induces a
1-morphism of categories fibred in groupoids that is locally of finite type. -/
instance of_toGroupoids {S : Scheme.{u}} {U V : AlgebraicSpace S} (h : U ⟶ V)
    [AlgebraicSpace.LocallyOfFiniteType h] :
    LocallyOfFiniteType (Classifying.toGroupoids.map h) :=
  sorry

/-- A locally-of-finite-type 1-morphism admits a smooth algebraic-space
presentation with surjective source atlas and locally-of-finite-type top
arrow. -/
theorem spec {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) [LocallyOfFiniteType f] :
    ∃ (U V : AlgebraicSpace S) (a : Classifying.toGroupoids U ⟶ X)
      (b : Classifying.toGroupoids V ⟶ Y) (h : U ⟶ V),
      IsSmoothSurjectivePresentation f a b h ∧
        AlgebraicSpace.LocallyOfFiniteType h :=
  LocallyOfFiniteType.exists_surjective_smooth_presentation

end LocallyOfFiniteType

end AlgebraicGeometry.AlgebraicSpace.CohStack.Hom
