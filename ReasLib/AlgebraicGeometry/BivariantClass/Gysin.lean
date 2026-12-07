module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.BivariantClass

/-- A morphism of schemes over a base has a Gysin map when it factors as an immersion
followed by a smooth morphism. -/
def HasGysinMap {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) : Prop :=
  MorphismProperty.comp
    (MorphismProperty.inverseImage (@IsImmersion : MorphismProperty Scheme.{u}) (Over.forget S))
    (MorphismProperty.inverseImage (@Smooth : MorphismProperty Scheme.{u}) (Over.forget S)) f

namespace HasGysinMap

/-- A morphism has a Gysin map exactly when it admits explicit factorization data consisting
of an immersion followed by a smooth morphism. -/
theorem iff_exists {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    HasGysinMap f ↔
      ∃ (middle : Over S) (i : X ⟶ middle) (g : middle ⟶ Y),
        IsImmersion i.left ∧ Smooth g.left ∧ i ≫ g = f := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.Z, d.i, d.p, d.hi, d.hp, d.fac⟩
  · rintro ⟨P, i, g, hi, hg, hfac⟩
    exact ⟨{ Z := P, i := i, p := g, fac := hfac, hi := hi, hp := hg }⟩

end HasGysinMap

end AlgebraicGeometry.BivariantClass
