module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Regular morphisms of schemes

This file defines regular morphisms of schemes and records their component properties.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- Pointwise regularity is the flatness and geometric-regularity part of the Stacks
regular-at-`x` notion. The latter is used for morphisms whose fibres are locally
Noetherian (see `regular_iff_forall_regularAt`); this predicate is kept as the
corresponding weaker pointwise auxiliary property. -/
def RegularAt (f : X ⟶ Y) (x : X) : Prop :=
  f.flatAt x ∧
    IsGeometricallyRegularAt (f.fiberToSpecResidueField (f x)) (f.asFiber x)

/-- Pointwise regularity is equivalent to pointwise flatness together with geometric
regularity of the residue-field fibre at its distinguished point. -/
theorem regularAt_iff (f : X ⟶ Y) (x : X) :
    f.RegularAt x ↔ f.flatAt x ∧
      IsGeometricallyRegularAt (f.fiberToSpecResidueField (f x)) (f.asFiber x) := sorry

namespace RegularAt

/-- A scheme morphism that is regular at a point is flat there. -/
theorem flatAt {f : X ⟶ Y} {x : X} (h : f.RegularAt x) :
    f.flatAt x := sorry

/-- At a point where a scheme morphism is regular, its residue-field fibre is
geometrically regular at the distinguished point. -/
theorem isGeometricallyRegularAt {f : X ⟶ Y} {x : X} (h : f.RegularAt x) :
    IsGeometricallyRegularAt
      (f.fiberToSpecResidueField (f x)) (f.asFiber x) := sorry

end RegularAt
end Scheme.Hom

/-- A scheme morphism is regular when it has locally Noetherian fibres, is flat, and its
fibres are geometrically regular over their residue fields. -/
class Regular {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- Every fibre of a regular morphism is locally Noetherian. -/
  isLocallyNoetherian_fiber :
    ∀ y : Y, IsLocallyNoetherian (f.fiber y)
  /-- A regular morphism is flat. -/
  flat : Flat f
  /-- Every fibre of a regular morphism is geometrically regular over the residue field. -/
  isGeometricallyRegular_fiber :
    ∀ y : Y, Scheme.Hom.IsGeometricallyRegular (f.fiberToSpecResidueField y)

namespace Regular

variable {X Y : Scheme.{u}}

/-- Regularity is equivalent to locally Noetherian fibres, flatness, and geometrically regular
fibres. -/
theorem iff (f : X ⟶ Y) :
    Regular f ↔ Flat f ∧
      (∀ y : Y, IsLocallyNoetherian (f.fiber y)) ∧
      (∀ y : Y, Scheme.Hom.IsGeometricallyRegular (f.fiberToSpecResidueField y)) := by
  constructor
  · intro h
    exact ⟨h.flat, h.isLocallyNoetherian_fiber, h.isGeometricallyRegular_fiber⟩
  · rintro ⟨hflat, hnoeth, hgeom⟩
    exact ⟨hnoeth, hflat, hgeom⟩

/-- A regular scheme morphism is canonically flat. -/
instance instFlat (f : X ⟶ Y) [Regular f] : Flat f := sorry

/-- A regular scheme morphism is regular at every source point. -/
theorem regularAt (f : X ⟶ Y) [Regular f] (x : X) :
    f.RegularAt x := sorry

end Regular

/-- A scheme morphism with locally Noetherian fibres is regular exactly when it is
regular at every source point. -/
theorem regular_iff_forall_regularAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    [∀ y : Y, IsLocallyNoetherian (f.fiber y)] :
    Regular f ↔ ∀ x : X, f.RegularAt x := sorry

end AlgebraicGeometry
