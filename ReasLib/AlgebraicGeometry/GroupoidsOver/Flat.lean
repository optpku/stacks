module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.MorphismProperty

/-!
# Flat morphisms of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` that is
representable by algebraic spaces is flat when every representing morphism of
algebraic spaces `Fy ⟶ ofOver U` is flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/-- A 1-morphism of categories fibred in groupoids over `Over S` is flat when
it is representable by algebraic spaces and every representing morphism
`fy : Fy ⟶ ofOver U` is a flat morphism of algebraic spaces. -/
class Flat {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) : Prop where
  /-- The 1-morphism is representable by algebraic spaces. -/
  representable : relativelyRepresentableByAlgebraicSpaces f
  /-- Every representing morphism of algebraic spaces is flat. -/
  of_represents : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
    RepresentsBaseChange f y Fy fy → AlgebraicSpace.Flat fy

namespace Flat

/-- Flatness is invariant under an invertible 2-cell. -/
theorem iff_of_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    {f g : X ⟶ Y} (e : f ≅ g) : Flat f ↔ Flat g := by
  constructor
  · intro h
    exact ⟨(representable_iff_of_iso e).mp h.representable,
      (has.iff_of_iso (@AlgebraicSpace.Flat S) e).mp h.of_represents⟩
  · intro h
    exact ⟨(representable_iff_of_iso e).mpr h.representable,
      (has.iff_of_iso (@AlgebraicSpace.Flat S) e).mpr h.of_represents⟩

/-- Precomposition by a flat morphism of schemes preserves flatness of a
represented slice morphism. No stack hypothesis is required. -/
theorem precomp_overMap {S : Scheme.{u}} {X : GroupoidsOver S} {U V : Over S}
    (f : V ⟶ U) (g : GroupoidsOver.slice U ⟶ X)
    [AlgebraicGeometry.Flat f.left] [Flat g] :
    Flat (FiberedCategoryOver.Groupoids.overMap f ≫ g) := by
  sorry

/-- The identity 1-morphism of a category fibred in groupoids is flat. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} : Flat (𝟙 X) := sorry

/-- A representing morphism of algebraic spaces for a flat 1-morphism is
flat. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) [Flat f]
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.Flat fy := of_represents y Fy fy h

/-- A flat 1-morphism is representable by algebraic spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [Flat f] : relativelyRepresentableByAlgebraicSpaces f := representable

/-- A 1-morphism is flat if and only if it is representable by algebraic spaces
and every representing morphism of algebraic spaces is flat. -/
theorem iff {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    Flat f ↔ relativelyRepresentableByAlgebraicSpaces f ∧
      ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y) (Fy : AlgebraicSpace S)
        (fy : Fy ⟶ AlgebraicSpace.ofOver U),
        RepresentsBaseChange f y Fy fy → AlgebraicSpace.Flat fy := by
  constructor
  · intro h
    exact ⟨h.representable, h.of_represents⟩
  · rintro ⟨hr, hp⟩
    exact ⟨hr, hp⟩

end Flat

end AlgebraicGeometry.Groupoids.Hom
