module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.RegularLocalRing.Flat

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

/-- Regular-locality of stalks descends along a point-surjective flat morphism of locally
ringed spaces. -/
theorem regular_of_flat_of_surjective
    {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
    [RingedSpace.Hom.IsFlat f.toShHom]
    (h_surjective : Function.Surjective f.base)
    (h_regular : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) :
    ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) := by
  intro y
  obtain ⟨x, rfl⟩ := h_surjective y
  letI := h_regular x
  exact RingHom.Flat.isRegularLocalRing_of_isLocalHom
    (f := (f.stalkMap x).hom) (RingedSpace.Hom.IsFlat.flatAt (f := f.toShHom) x)

end AlgebraicGeometry.LocallyRingedSpace.Hom
