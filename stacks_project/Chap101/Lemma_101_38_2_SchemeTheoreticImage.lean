module

public import stacks_project.Chap101.Definition_101_38_1_SchemeTheoreticImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Hom.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage.FlatCover

/-!
# Existence of scheme-theoretic images of morphisms of algebraic stacks

`IsSchemeTheoreticImage` is owned by Definition 101.38.1. This module records
when a morphism factors through a closed substack and when a scheme-theoretic
image exists; there is no chosen image carrier.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- A morphism factors through a closed-substack representative up to
2-isomorphism, as in the public groupoid-morphism API. Full faithfulness of
`Z.ι` does not identify its source with a literal replete subcategory of `Y`. -/
def factorsThrough {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (Z : ClosedSubstack Y) :
    Prop :=
  Groupoids.Hom.FactorsThrough f Z.ι

/-- Strict factorization through the chosen representative: the composite is
literally equal to `f`. This is stronger than `factorsThrough`; no reverse
comparison is asserted for an arbitrary closed-substack representative. -/
def strictlyFactorsThrough {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (Z : ClosedSubstack Y) :
    Prop :=
  ∃ toZ : X ⟶ Z.Y, toZ ≫ Z.ι = f

namespace factorsThrough

/-- Package a 1-morphism and a factorization 2-isomorphism, retaining the given
map into the closed-substack representative. -/
theorem mk {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} {Z : ClosedSubstack Y}
    (toZ : X ⟶ Z.Y) (hfac : Nonempty (toZ ≫ Z.ι ≅ f)) : factorsThrough f Z :=
  ⟨toZ, hfac⟩

/-- A factorization supplies a map into the same representative and a
2-isomorphism from its composite with the given inclusion to `f`. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} {Z : ClosedSubstack Y}
    (h : factorsThrough f Z) :
    ∃ toZ : X ⟶ Z.Y, Nonempty (toZ ≫ Z.ι ≅ f) :=
  h

/-- Factoring through a closed substack uses the public 2-isomorphism
factorization predicate. -/
theorem iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) (Z : ClosedSubstack Y) :
    factorsThrough f Z ↔ ∃ toZ : X ⟶ Z.Y, Nonempty (toZ ≫ Z.ι ≅ f) :=
  Iff.rfl

/-- A strict factorization gives a factorization 2-isomorphism by `eqToIso`,
without changing its map into the chosen representative. -/
theorem of_strict {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} {Z : ClosedSubstack Y}
    (h : strictlyFactorsThrough f Z) : factorsThrough f Z := by
  obtain ⟨toZ, hfac⟩ := h
  exact mk toZ ⟨eqToIso hfac⟩

/-- Compatibility with callers supplying a literal factorization equality. -/
theorem mk_of_eq {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} {Z : ClosedSubstack Y}
    (toZ : X ⟶ Z.Y) (hfac : toZ ≫ Z.ι = f) : factorsThrough f Z :=
  of_strict ⟨toZ, hfac⟩

/-- A scheme-theoretic image supplies exactly its given factorization map and
its `fac` 2-isomorphism; no image carrier or inverse is chosen. -/
theorem of_isSchemeTheoreticImage {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} {Z : ClosedSubstack Y}
    (toImage : X ⟶ Z.Y) [h : IsSchemeTheoreticImage f toImage Z.ι] :
    factorsThrough f Z :=
  mk toImage h.fac

/-- The chapter predicate has the same flat-cover descent criterion as the
public scheme-theoretic-image API, for the same inclusion `Z.ι`. -/
theorem comp_iff {S : Scheme.{u}} {W X Y : GroupoidsOver S}
    [AlgebraicStack W] [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) (g : W ⟶ X)
    [Surjective g] [Flat g] [LocallyOfFinitePresentation g]
    (Z : ClosedSubstack Y) :
    factorsThrough f Z ↔ factorsThrough (g ≫ f) Z :=
  factorsThrough_comp_iff f g Z.ι

end factorsThrough

#check (AlgebraicGeometry.AlgebraicStack.HasSchemeTheoreticImage :
  ∀ {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y], (X ⟶ Y) → Prop)

/-- Existence of a scheme-theoretic image is the existence of a closed-substack
factorization that is a scheme-theoretic image. -/
theorem hasSchemeTheoreticImage_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    HasSchemeTheoreticImage f ↔
      ∃ (Z : ClosedSubstack Y) (toImage : X ⟶ Z.Y),
        IsSchemeTheoreticImage f toImage Z.ι :=
  by
    constructor
    · rintro ⟨Z, toImage, ι, h⟩
      exact ⟨{ Y := Z.toGroupoids
               ι := ι
               isAlgebraicStack := inferInstance
               isClosedImmersion := h.isClosedImmersion
               isStrictlyFull := { full := h.full, faithful := h.faithful } },
        toImage, h⟩
    · rintro ⟨Z, toImage, h⟩
      exact ⟨AlgebraicStacks.of Z.Y, toImage, Z.ι, h⟩

end AlgebraicGeometry.AlgebraicStack
