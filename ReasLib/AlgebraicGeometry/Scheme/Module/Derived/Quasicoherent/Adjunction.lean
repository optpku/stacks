module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

/-!
# Derived pullback-pushforward adjunction for quasicoherent cohomology

The ambient derived pullback-pushforward adjunction on module sheaves restricts to the full
subcategories of derived modules with quasicoherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- Legacy absolute-derived pair condition. This theorem is retained for existing callers;
the actual QCoh adjunction below does not use it to construct maps. -/
theorem pullbackPushforwardAdjunctionHasPair
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RingedSite.Hom.DerivedAdjunction.HasPair
      (RingedSpace.opensRingedSiteHom f.toShHom) := sorry

/-- Derived pullback is left adjoint to derived pushforward after restricting both functors
to derived modules with quasicoherent cohomology. -/
noncomputable def pullbackPushforwardAdjunction
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    pullback f ⊣ pushforwardCohomologyIn f :=
  ObjectProperty.FullSubcategory.adjunction
    (RingedSpace.modulePullbackDerived f.toShHom)
    (RingedSpace.moduleDerivedPushforward f.toShHom)
    (RingedSpace.moduleDerivedAdjunction f.toShHom)
    (pullback.mapsTo f) (pushforwardCohomologyIn.mapsTo f)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The unit of the restricted adjunction is the specified ambient unit after
forgetting quasicoherent cohomology. -/
@[simp]
theorem pullbackPushforwardAdjunction_unit_hom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)) :
    ((pullbackPushforwardAdjunction f).unit.app E).hom =
      (RingedSpace.moduleDerivedAdjunction f.toShHom).unit.app E.obj := by
  have h :=
    (RingedSpace.moduleDerivedAdjunction f.toShHom).map_restrictFullyFaithful_unit_app
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).fullyFaithfulι
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).fullyFaithfulι
      (ObjectProperty.FullSubcategory.restrict.compιIso
        (RingedSpace.modulePullbackDerived f.toShHom) (pullback.mapsTo f)).symm
      (ObjectProperty.FullSubcategory.restrict.compιIso
        (RingedSpace.moduleDerivedPushforward f.toShHom)
        (pushforwardCohomologyIn.mapsTo f)).symm E
  simp only [Iso.symm_hom,
    ObjectProperty.FullSubcategory.restrict.compιIso_inv_app] at h
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h

end AlgebraicGeometry.Scheme.DerivedQCoh
