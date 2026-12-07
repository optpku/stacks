module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.BaseChange

variable {X' X Y' Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the ambient derived base-change components after lifting them to
derived objects with quasicoherent cohomology. -/
theorem map_naturality
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (sq : CommSq g' f' f g) {E F : DerivedQCoh X} (φ : E ⟶ F) :
    (pushforwardCohomologyIn f ⋙ pullback g).map φ ≫
        ObjectProperty.homMk
          ((pullback.inclusionIso g).hom.app ((pushforwardCohomologyIn f).obj F) ≫
            (RingedSpace.modulePullbackDerived g.toShHom).map
              ((pushforwardCohomologyIn.inclusionIso f).hom.app F) ≫
            (Scheme.Hom.DerivedBaseChange.map sq).app F.obj ≫
            (RingedSpace.moduleDerivedPushforward f'.toShHom).map
              ((pullback.inclusionIso g').inv.app F) ≫
            (pushforwardCohomologyIn.inclusionIso f').inv.app ((pullback g').obj F)) =
      ObjectProperty.homMk
          ((pullback.inclusionIso g).hom.app ((pushforwardCohomologyIn f).obj E) ≫
            (RingedSpace.modulePullbackDerived g.toShHom).map
              ((pushforwardCohomologyIn.inclusionIso f).hom.app E) ≫
            (Scheme.Hom.DerivedBaseChange.map sq).app E.obj ≫
            (RingedSpace.moduleDerivedPushforward f'.toShHom).map
              ((pullback.inclusionIso g').inv.app E) ≫
            (pushforwardCohomologyIn.inclusionIso f').inv.app ((pullback g').obj E)) ≫
        (pullback g' ⋙ pushforwardCohomologyIn f').map φ := by
  apply ObjectProperty.hom_ext
  change (RingedSpace.modulePullbackDerived g.toShHom).map
      ((RingedSpace.moduleDerivedPushforward f.toShHom).map φ.hom) ≫
      (𝟙 _ ≫ (RingedSpace.modulePullbackDerived g.toShHom).map (𝟙 _) ≫
        (Scheme.Hom.DerivedBaseChange.map sq).app F.obj ≫
        (RingedSpace.moduleDerivedPushforward f'.toShHom).map (𝟙 _) ≫ 𝟙 _) =
    (𝟙 _ ≫ (RingedSpace.modulePullbackDerived g.toShHom).map (𝟙 _) ≫
      (Scheme.Hom.DerivedBaseChange.map sq).app E.obj ≫
      (RingedSpace.moduleDerivedPushforward f'.toShHom).map (𝟙 _) ≫ 𝟙 _) ≫
      (RingedSpace.moduleDerivedPushforward f'.toShHom).map
        ((RingedSpace.modulePullbackDerived g'.toShHom).map φ.hom)
  simp only [(RingedSpace.modulePullbackDerived g.toShHom).map_id,
    (RingedSpace.moduleDerivedPushforward f'.toShHom).map_id,
    Category.id_comp, Category.comp_id]
  erw [Category.comp_id, Category.comp_id]
  exact (Scheme.Hom.DerivedBaseChange.map sq).naturality φ.hom

/-- The canonical derived base-change transformation on complexes with quasicoherent
cohomology. -/
noncomputable def map
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (sq : CommSq g' f' f g) :
    pushforwardCohomologyIn f ⋙ pullback g ⟶ pullback g' ⋙ pushforwardCohomologyIn f' where
  app E := ObjectProperty.homMk
    ((pullback.inclusionIso g).hom.app ((pushforwardCohomologyIn f).obj E) ≫
      (RingedSpace.modulePullbackDerived g.toShHom).map
        ((pushforwardCohomologyIn.inclusionIso f).hom.app E) ≫
      (Scheme.Hom.DerivedBaseChange.map sq).app E.obj ≫
      (RingedSpace.moduleDerivedPushforward f'.toShHom).map
        ((pullback.inclusionIso g').inv.app E) ≫
      (pushforwardCohomologyIn.inclusionIso f').inv.app ((pullback g').obj E))
  naturality _ _ φ := map_naturality g' f' f g sq φ

/-- Forgetting quasicoherent cohomology from the derived base-change map recovers the
canonical ambient derived base-change component. -/
theorem map_app_hom
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (sq : CommSq g' f' f g) (E : DerivedQCoh X) :
    ((map g' f' f g sq).app E).hom =
      (pullback.inclusionIso g).hom.app ((pushforwardCohomologyIn f).obj E) ≫
        (RingedSpace.modulePullbackDerived g.toShHom).map
          ((pushforwardCohomologyIn.inclusionIso f).hom.app E) ≫
        (Scheme.Hom.DerivedBaseChange.map sq).app E.obj ≫
        (RingedSpace.moduleDerivedPushforward f'.toShHom).map
          ((pullback.inclusionIso g').inv.app E) ≫
        (pushforwardCohomologyIn.inclusionIso f').inv.app ((pullback g').obj E) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Tor independence makes the canonical base-change transformation on `DerivedQCoh`
invertible. -/
theorem map_isIso_of_torIndependent
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (sq : IsPullback g' f' f g)
    (hTor : Scheme.TorIndependentOver (Over.mk f) (Over.mk g)) :
    IsIso (map g' f' f g sq.toCommSq) := by
  letI : ∀ E : DerivedQCoh X, IsIso ((map g' f' f g sq.toCommSq).app E) := fun E ↦ by
    letI := pullbackPushforwardAdjunctionHasPair f
    letI := pullbackPushforwardAdjunctionHasPair f'
    letI := RingedSpace.modulePullbackDerived.compComparison_isIso f'.toShHom g.toShHom
    letI := RingedSpace.modulePullbackDerived.compComparison_isIso g'.toShHom f.toShHom
    letI := TorIndependentBaseChange.map_app_isIso g' f' f g sq hTor E
    letI : IsIso ((inclusion Y').map ((map g' f' f g sq.toCommSq).app E)) := by
      change IsIso ((pullback.inclusionIso g).hom.app
        ((pushforwardCohomologyIn f).obj E) ≫
          (RingedSpace.modulePullbackDerived g.toShHom).map
            ((pushforwardCohomologyIn.inclusionIso f).hom.app E) ≫
          (Scheme.Hom.DerivedBaseChange.map sq.toCommSq).app E.obj ≫
          (RingedSpace.moduleDerivedPushforward f'.toShHom).map
            ((pullback.inclusionIso g').inv.app E) ≫
          (pushforwardCohomologyIn.inclusionIso f').inv.app ((pullback g').obj E))
      infer_instance
    exact isIso_of_reflects_iso ((map g' f' f g sq.toCommSq).app E) (inclusion Y')
  exact NatIso.isIso_of_isIso_app _

end AlgebraicGeometry.Scheme.DerivedQCoh.BaseChange
