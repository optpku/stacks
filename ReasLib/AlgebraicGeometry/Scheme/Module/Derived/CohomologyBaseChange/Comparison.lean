module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison.Chart
@[expose] public section
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor.LeftDerived.Homotopy.Composition
open CategoryTheory.ModuleCat.Pushout.DerivedExtension
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry
open scoped TensorProduct
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.DerivedQCoh
structure CohomologyBaseChangeComparison.{v}
    {X' X S' S : Scheme.{v}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) where
namespace CohomologyBaseChangeComparison
noncomputable def of
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) :
    CohomologyBaseChangeComparison g' f' f g sq := {}
set_option backward.isDefEq.respectTransparency false in
noncomputable def affinePullbackIso
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (_D : CohomologyBaseChangeComparison g' f' f g sq)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    affinePullbackSectionsFunctor g' f' U V' ≅
      affineTargetPullbackSectionsFunctor g' f' U V' :=
  let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
  let F := ModuleCat.derivedRestrictionOfScalars (f'.appLE V' U' inf_le_right).hom
  NatIso.ofComponents
    (fun K ↦ F.mapIso ((affineChartPullbackIso g' f' f g sq V U V' hU hV').app K))
    (fun a ↦ by
      simpa only [Functor.map_comp, Functor.comp_map, Functor.mapIso_hom,
        Iso.app_hom, affinePullbackSectionsFunctor,
        affineTargetPullbackSectionsFunctor] using
        congrArg (fun b ↦ F.map b) ((affineChartPullbackIso g' f' f g sq V U V' hU hV').hom.naturality a))
noncomputable def pointModel
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (_D : CohomologyBaseChangeComparison g' f' f g sq) (x' : X') :=
  DerivedBaseChangeModel _ _ _ (f.stalkMap (g' x'))
    (baseChangeStalkMap g' f' f g sq x')
noncomputable def pointTargetComparison
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq) (x' : X') :
    D.pointModel x' ⟶
      ModuleCat.derivedExtensionOfScalars (g'.stalkMap x').hom ⋙
        ModuleCat.derivedRestrictionOfScalars
          ((pointTensorMap g' f' f g sq x').hom.comp
            (baseChangeRingRightMap _ _ _ (f.stalkMap (g' x'))
              (baseChangeStalkMap g' f' f g sq x')).hom) :=
  canonicalPointTargetComparison g' f' f g sq x'
noncomputable def pointComparisonMap
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (_D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') :=
  canonicalPointComparisonMap g' f' f g sq K K' α x'
theorem pointComparisonMap_spec
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') :
    D.pointComparisonMap K K' α x' =
      (D.pointTargetComparison x').app
          (Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X).obj K) (g' x')) ≫
        (ModuleCat.derivedRestrictionOfScalars
          ((pointTensorMap g' f' f g sq x').hom.comp
            (baseChangeRingRightMap _ _ _ (f.stalkMap (g' x'))
              (baseChangeStalkMap g' f' f g sq x')).hom)).map
          (pointPullbackStalkMap g' K K' α x') := rfl
theorem pointTargetComparison_naturality
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq) (x' : X')
    {M N : DerivedCategory (ModuleCat (X.presheaf.stalk (g' x')))} (φ : M ⟶ N) :
    (D.pointModel x').map φ ≫ (D.pointTargetComparison x').app N =
      (D.pointTargetComparison x').app M ≫
        (ModuleCat.derivedExtensionOfScalars (g'.stalkMap x').hom ⋙
          ModuleCat.derivedRestrictionOfScalars
            ((pointTensorMap g' f' f g sq x').hom.comp
              (baseChangeRingRightMap _ _ _ (f.stalkMap (g' x'))
                (baseChangeStalkMap g' f' f g sq x')).hom)).map φ :=
  (D.pointTargetComparison x').naturality φ
noncomputable def pointCohomologyMap
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (_D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') (i : ℤ) :=
  canonicalPointCohomologyMap g' f' f g sq K K' α x' i
theorem pointMap_spec
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') (i : ℤ) :
    D.pointCohomologyMap K K' α x' i =
      canonicalPointCohomologyMap g' f' f g sq K K' α x' i := rfl
noncomputable def pointLiftRestrictionIso
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (x' : X') :=
  Iso.refl ((D.pointModel x').obj
    (Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X).obj K) (g' x')))
noncomputable def affine
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K')
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    AffineBaseChangeComparison
      (RingedSpace.sectionsRingOnOpen S.toRingedSpace V)
      (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)
      (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V')
      (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
      (f.appLE V U hU) (g.appLE V V' hV')
      (g'.appLE U U' inf_le_left) (f'.appLE V' U' inf_le_right)
      ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U).obj
        ((ModuleDerived.Quasicoherent.inclusion X).obj K))
      ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U').obj
        ((ModuleDerived.Quasicoherent.inclusion X').obj K')) :=
  let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
  AffineBaseChangeComparison.of
    (RingedSpace.sectionsRingOnOpen S.toRingedSpace V)
    (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)
    (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V')
    (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
    (f.appLE V U hU) (g.appLE V V' hV')
    (g'.appLE U U' inf_le_left) (f'.appLE V' U' inf_le_right)
    ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U).obj
      ((ModuleDerived.Quasicoherent.inclusion X).obj K))
    ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U').obj
      ((ModuleDerived.Quasicoherent.inclusion X').obj K'))
    (affineChartFirstMap g' f' f g sq K V U V' hU hV')
    ((D.affinePullbackIso V U V' hU hV').hom.app K ≫
      (ModuleCat.derivedRestrictionOfScalars
        (f'.appLE V' U' inf_le_right).hom).map
          ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U').map
            ((ModuleDerived.Quasicoherent.inclusion X').map α)))
noncomputable def affineComparison
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :=
  D.affine K K' α c.V c.U c.V' c.mapU c.mapV'
theorem affineMap_spec
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :
    (D.affineComparison K K' α c).map =
      affineChartFirstMap g' f' f g sq K c.V c.U c.V' c.mapU c.mapV' ≫
        (D.affinePullbackIso c.V c.U c.V' c.mapU c.mapV').hom.app K ≫
          (ModuleCat.derivedRestrictionOfScalars
            (f'.appLE c.V'
              (g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)) inf_le_right).hom).map
            ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace
              (g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens))).map
                ((ModuleDerived.Quasicoherent.inclusion X').map α)) := by
  dsimp only [affineComparison, affine, AffineBaseChangeComparison.map,
    AffineBaseChangeComparison.of]
  rfl
theorem affine_toPullbackSections
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} {K : ModuleDerived.Quasicoherent X} {K' : ModuleDerived.Quasicoherent X'}
    {α : (pullback g').obj K ⟶ K'}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    (D.affine K K' α V U V' hU hV').toPullbackSections =
      affineChartFirstMap g' f' f g sq K V U V' hU hV' := rfl
theorem affine_toTargetSections
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} {K : ModuleDerived.Quasicoherent X} {K' : ModuleDerived.Quasicoherent X'}
    {α : (pullback g').obj K ⟶ K'}
    (D : CohomologyBaseChangeComparison g' f' f g sq)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    (D.affine K K' α V U V' hU hV').toTargetSections =
      (D.affinePullbackIso V U V' hU hV').hom.app K ≫
        (ModuleCat.derivedRestrictionOfScalars
          (f'.appLE V' U' inf_le_right).hom).map
            ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U').map
              ((ModuleDerived.Quasicoherent.inclusion X').map α)) := rfl
end CohomologyBaseChangeComparison
namespace CohomologyBaseChangeLocalizationModel
noncomputable def localizationFunctor
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (c : AffineBaseChangeChart g' f' f g) (x' : X')
    (hx' : x' ∈ (c.U' : X'.Opens)) :
    DerivedCategory (ModuleCat
      (RingedSpace.sectionsRingOnOpen X'.toRingedSpace
        (g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)))) ⥤
      DerivedCategory (ModuleCat (X'.presheaf.stalk x')) :=
  ModuleCat.derivedExtensionOfScalars
    (X'.presheaf.germ
      (g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)) x'
      (c.memPullback hx')).hom
end CohomologyBaseChangeLocalizationModel
structure CohomologyBaseChangeLocalizationModel.{v}
    {X' X S' S : Scheme.{v}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) where
  comparison : CohomologyBaseChangeComparison g' f' f g sq
namespace CohomologyBaseChangeLocalizationModel
noncomputable def of
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (comparison : CohomologyBaseChangeComparison g' f' f g sq) :
    CohomologyBaseChangeLocalizationModel g' f' f g sq where
  comparison := comparison
theorem affineLocalizationMap_isIso
    {Y : Scheme.{u}} (K : ModuleDerived.Quasicoherent Y)
    (U : Y.Opens) (hU : IsAffineOpen U) (y : Y) (hy : y ∈ U) :
    IsIso (Stalk.localizationMap U y hy
      ((ModuleDerived.Quasicoherent.inclusion Y).obj K)) := sorry
set_option maxHeartbeats 800000 in
noncomputable def localizationTargetIso
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K' : ModuleDerived.Quasicoherent X')
    (c : AffineBaseChangeChart g' f' f g) (x' : X')
    (hx' : x' ∈ (c.U' : X'.Opens)) :
    let U' := g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)
    (CohomologyBaseChangeLocalizationModel.localizationFunctor c x' hx').obj
        ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U').obj
          ((ModuleDerived.Quasicoherent.inclusion X').obj K')) ≅
      Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X').obj K') x' :=
  let U' : X'.Opens := c.inducedU'
  @asIso _ _ _ _
    (Stalk.localizationMap (X := X'.toRingedSpace) U' x' (c.memPullback hx')
      ((ModuleDerived.Quasicoherent.inclusion X').obj K'))
    (affineLocalizationMap_isIso (Y := X') K' U' c.inducedU'.2 x' (c.memPullback hx'))
noncomputable def localizationSourceIso
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X)
    (c : AffineBaseChangeChart g' f' f g) (x' : X')
    (hx' : x' ∈ (c.U' : X'.Opens)) :
    let U' := g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)
    (CohomologyBaseChangeLocalizationModel.localizationFunctor c x' hx').obj
        (affineTargetLinearSource
          (RingedSpace.sectionsRingOnOpen X.toRingedSpace c.U)
          (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
          (g'.appLE c.U U' inf_le_left)
          ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace c.U).obj
            ((ModuleDerived.Quasicoherent.inclusion X).obj K))) ≅
      (ModuleCat.derivedExtensionOfScalars (g'.stalkMap x').hom).obj
          (Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X).obj K) (g' x')) :=
  (localizationFunctor c x' hx').mapIso
      ((affineChartPullbackIso g' f' f g sq c.V c.U c.V' c.mapU c.mapV').app K) ≪≫
    D.localizationTargetIso ((pullback g').obj K) c x' hx' ≪≫
    (Stalk.functor x').mapIso ((pullback.inclusionIso g').app K) ≪≫
    ((RingedSpace.modulePullbackDerived.Stalk.iso g'.toShHom x').app
      ((ModuleDerived.Quasicoherent.inclusion X).obj K)).symm
set_option backward.isDefEq.respectTransparency false in
noncomputable def affineLinearComparison
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :
    let U' := g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)
    AffineTargetLinearComparison
      (RingedSpace.sectionsRingOnOpen S.toRingedSpace c.V)
      (RingedSpace.sectionsRingOnOpen X.toRingedSpace c.U)
      (RingedSpace.sectionsRingOnOpen S'.toRingedSpace c.V')
      (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
      (f.appLE c.V c.U c.mapU) (g.appLE c.V c.V' c.mapV')
      (g'.appLE c.U U' inf_le_left) (f'.appLE c.V' U' inf_le_right)
      ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace c.U).obj
        ((ModuleDerived.Quasicoherent.inclusion X).obj K))
      ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U').obj
        ((ModuleDerived.Quasicoherent.inclusion X').obj K'))
      (D.comparison.affineComparison K K' α c) where
  map :=
    (affineChartPullbackMap g' f' c.U c.V').app K ≫
      (RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace
        (g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens))).map
          ((ModuleDerived.Quasicoherent.inclusion X').map α)
  restriction_eq :=
    let U' := g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)
    let F := ModuleCat.derivedRestrictionOfScalars (f'.appLE c.V' U' inf_le_right).hom
    congrArg (fun b ↦ affineChartFirstMap g' f' f g sq K
      c.V c.U c.V' c.mapU c.mapV' ≫ b)
      (F.map_comp ((affineChartPullbackMap g' f' c.U c.V').app K)
        ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U').map
          ((ModuleDerived.Quasicoherent.inclusion X').map α)))
theorem localization_comm
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g}
    (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g)
    (x' : X') (hx' : x' ∈ (c.U' : X'.Opens)) :
    (CohomologyBaseChangeLocalizationModel.localizationFunctor c x' hx').map
          ((D.affineLinearComparison K K' α c).map) ≫
        (D.localizationTargetIso K' c x' hx').hom =
      (D.localizationSourceIso K c x' hx').hom ≫
        pointPullbackStalkMap g' K K' α x' := sorry
noncomputable def pointMap
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') (i : ℤ) :=
  D.comparison.pointCohomologyMap K K' α x' i
theorem pointMap_spec
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') (i : ℤ) :
    D.pointMap K K' α x' i =
      canonicalPointCohomologyMap g' f' f g sq K K' α x' i := rfl
noncomputable def affineComparison
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :=
  D.comparison.affineComparison K K' α c
theorem affineMap_spec
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} (D : CohomologyBaseChangeLocalizationModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :
    (D.affineComparison K K' α c).map =
      affineChartFirstMap g' f' f g sq K c.V c.U c.V' c.mapU c.mapV' ≫
        (D.comparison.affinePullbackIso c.V c.U c.V' c.mapU c.mapV').hom.app K ≫
          (ModuleCat.derivedRestrictionOfScalars
            (f'.appLE c.V'
              (g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens)) inf_le_right).hom).map
            ((RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace
              (g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens))).map
                ((ModuleDerived.Quasicoherent.inclusion X').map α)) := D.comparison.affineMap_spec K K' α c
end CohomologyBaseChangeLocalizationModel
end AlgebraicGeometry.Scheme.DerivedQCoh
end
