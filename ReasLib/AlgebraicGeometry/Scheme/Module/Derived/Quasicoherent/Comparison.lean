module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact

/-!
# Comparison for Derived Quasicoherent Modules

This module defines the canonical comparison from the derived category of quasicoherent
modules to ambient derived modules with quasicoherent cohomology. It also records the
restricted ambient derived pushforward and its compatibility with quasicoherent pushforward.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- Quasicoherent modules in the ringed-space presentation of a scheme form a weak Serre
subcategory. -/
instance ringedSpaceQuasiCoherent_isWeakSerreClass (X : Scheme.{u}) :
    ObjectProperty.IsWeakSerreClass
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
  QCoh.isWeakSerreClass X

end AlgebraicGeometry.Scheme.QCoh

namespace AlgebraicGeometry.Scheme.QCoh.Derived

/-- The ringed-space presentation of quasicoherent modules uses its standard derived
category. -/
noncomputable instance ringedSpaceHasDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory (RingedSpace.QCoh X.toRingedSpace) :=
  HasDerivedCategory.standard (RingedSpace.QCoh X.toRingedSpace)

end AlgebraicGeometry.Scheme.QCoh.Derived

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The canonical comparison from the derived category of quasicoherent modules to ambient
derived modules whose cohomology is quasicoherent. -/
noncomputable abbrev comparison (X : Scheme.{u}) :
    DerivedCategory (QCoh X) ⥤
      DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
  (QCoh.ringedSpaceEquivalence X).mapDerivedCategory.functor ⋙
    DerivedCategory.CohomologyIn.Comparison.functor
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

/-- The specified comparison commutes with the actual change of module
presentation. Its maps are induced by the identity-on-data ordinary comparison. -/
noncomputable def comparisonAmbientIso (X : Scheme.{u}) :
    comparison X ⋙ (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ≅
      (QCoh.inclusion X).mapDerivedCategory ⋙
        (Scheme.Modules.ringedSpaceEquivalence X).mapDerivedCategory.functor := by
  let A := Equivalence.MapDerivedCategory.forwardExact (QCoh.ringedSpaceEquivalence X)
  let B := ExactFunctor.of (RingedSpace.QCoh.inclusion X.toRingedSpace)
  let C := ExactFunctor.of (QCoh.inclusion X)
  let D := Equivalence.MapDerivedCategory.forwardExact (Scheme.Modules.ringedSpaceEquivalence X)
  let e : A.comp B ≅ C.comp D :=
    ObjectProperty.isoMk _ (QCoh.ringedSpaceEquivalence.inclusionIso X)
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft A.mapDerivedCategory
      (DerivedCategory.CohomologyIn.Comparison.compιIso
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) ≪≫
    (ExactFunctor.MapDerivedCategory.compFunctorIso A B).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso e ≪≫
    ExactFunctor.MapDerivedCategory.compFunctorIso C D


namespace comparison

/-- Forgetting the canonical comparison recovers the derived quasicoherent inclusion after
changing from the scheme presentation to the ringed-space presentation. -/
theorem compInclusion_isomorphic (X : Scheme.{u}) :
    IsIsomorphic
      (comparison X ⋙
        (DerivedCategory.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι)
      ((QCoh.ringedSpaceEquivalence X).mapDerivedCategory.functor ⋙
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace).ι.mapDerivedCategory) := by
  exact ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.CohomologyIn.Comparison.compιIso
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))⟩

end comparison

namespace pushforwardCohomologyIn

open AlgebraicGeometry TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false in
/-- A scheme isomorphism induces an isomorphism of its coefficient ring sheaves. -/
theorem structureMap_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso (RingedSpace.Hom.toRingCatSheafHom f.toShHom) := by
  haveI : IsIso (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) := by
    haveI : IsIso ((sheafToPresheaf _ CommRingCat.{u}).map
        (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom)) := by
      change IsIso f.toShHom.hom.c
      infer_instance
    exact (fullyFaithfulSheafToPresheaf _ CommRingCat.{u}).isIso_of_isIso_map _
  change IsIso ((sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map _)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The structure-module pushforward comparison along an isomorphism.
The maps are the original coefficient map and its proved inverse, section by section. -/
def isoPushforwardStructure {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (RingedSpace.Hom.pushforward f.toShHom).obj (SheafOfModules.unit X.toRingedSpace.ringCatSheaf) ≅
      SheafOfModules.unit Y.toRingedSpace.ringCatSheaf := by
  let φ := RingedSpace.Hom.toRingCatSheafHom f.toShHom
  letI : IsIso φ := structureMap_isIso f
  let ψ := inv φ
  let h : (RingedSpace.Hom.pushforward f.toShHom).obj
      (SheafOfModules.unit X.toRingedSpace.ringCatSheaf) ⟶
      SheafOfModules.unit Y.toRingedSpace.ringCatSheaf :=
    { val :=
        { app := fun U => ModuleCat.homEquiv.symm
            { toFun := (ψ.hom.app U).hom
              map_add' := (ψ.hom.app U).hom.map_add
              map_smul' := by
                intro r s
                let t : ((TopCat.Sheaf.pushforward RingCat.{u} f.toShHom.hom.base).obj
                  X.toRingedSpace.ringCatSheaf).obj.obj U := s
                change (ψ.hom.app U).hom ((φ.hom.app U).hom r * t) =
                  r * (ψ.hom.app U).hom t
                rw [map_mul]
                congr 1
                exact ConcreteCategory.congr_hom
                  (congr_app (congrArg (fun a => a.hom) (IsIso.hom_inv_id φ)) U) r }
          naturality := by
            intro U V i
            apply ConcreteCategory.hom_ext
            intro s
            exact ConcreteCategory.congr_hom (ψ.hom.naturality i) s } }
  let g : SheafOfModules.unit Y.toRingedSpace.ringCatSheaf ⟶
      (RingedSpace.Hom.pushforward f.toShHom).obj
        (SheafOfModules.unit X.toRingedSpace.ringCatSheaf) :=
    { val :=
        { app := fun U => ModuleCat.homEquiv.symm
            { toFun := (φ.hom.app U).hom
              map_add' := (φ.hom.app U).hom.map_add
              map_smul' := by intro r s; exact (φ.hom.app U).hom.map_mul r s }
          naturality := by
            intro U V i
            apply ConcreteCategory.hom_ext
            intro s
            exact ConcreteCategory.congr_hom (φ.hom.naturality i) s } }
  refine ⟨h, g, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom
      (congr_app (congrArg (fun a => a.hom) (IsIso.inv_hom_id φ)) U) s
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom
      (congr_app (congrArg (fun a => a.hom) (IsIso.hom_inv_id φ)) U) s

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward along an isomorphism preserves quasicoherent module sheaves. -/
theorem moduleObj_isQuasicoherent_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (M : X.toRingedSpace.Modules)
    [M.IsQuasicoherent] : ((RingedSpace.Hom.pushforward f.toShHom).obj M).IsQuasicoherent := by
  let φ := RingedSpace.Hom.toRingCatSheafHom f.toShHom
  let G := Opens.map f.toShHom.hom.base
  let e := Opens.mapMapIso ((Scheme.forgetToTop).mapIso (asIso f))
  letI : G.IsEquivalence := e.isEquivalence_functor
  letI : G.IsLeftAdjoint := e.toAdjunction.isLeftAdjoint
  haveI : e.inverse.IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) := by
    change (Opens.map ((Scheme.forgetToTop).map (inv f))).IsContinuous _ _
    infer_instance
  haveI (Z : Opens Y) : (Over.post (X := Z) G).IsContinuous
      ((Opens.grothendieckTopology Y).over Z)
      ((Opens.grothendieckTopology X).over (G.obj Z)) := by
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous G _ _).overPost Z)
  haveI : G.IsCocontinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) := by
    apply (e.toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr
    exact CoverPreserving.of_isContinuous _ _ _
  letI : IsIso φ := structureMap_isIso f
  exact SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint G φ
    (isoPushforwardStructure f)


/-- For an exact module pushforward, preservation of quasicoherent cohomology
reduces to preservation of quasicoherent module sheaves. The comparison with
total right derivation is the canonical exact-functor comparison. -/
theorem mapsTo_of_exact {X Y : Scheme.{u}} (f : X ⟶ Y)
    [CategoryTheory.Limits.PreservesFiniteLimits (RingedSpace.Hom.pushforward f.toShHom)]
    [CategoryTheory.Limits.PreservesFiniteColimits (RingedSpace.Hom.pushforward f.toShHom)]
    (hpush : RingedSpace.quasiCoherentModuleProperty X.toRingedSpace ≤
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace).inverseImage
        (RingedSpace.Hom.pushforward f.toShHom)) :
    DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).inverseImage
          (RingedSpace.moduleDerivedPushforward f.toShHom) := by
  intro E hE n
  let F := ExactFunctor.of (RingedSpace.Hom.pushforward f.toShHom)
  let c := Functor.RightDerived.Exact.homotopyIso F.obj
  apply ObjectProperty.prop_of_iso _
    ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules n).mapIso (c.app E))
  apply ObjectProperty.prop_of_iso _ (F.homologyIso E n).symm
  exact hpush _ (hE n)

open AlgebraicGeometry CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism case of quasicoherent derived pushforward has a complete
proof through exactness and the actual coefficient-sheaf comparison. -/
theorem mapsTo_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).inverseImage
          (RingedSpace.moduleDerivedPushforward f.toShHom) := by
  let e := (Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace).mapIso (asIso f)
  let P := RingedSpace.Hom.pushforward f.toShHom
  letI : PreservesLimitsOfSize.{0, 0} P :=
    (RingedSpace.Hom.pullbackPushforwardAdjunction f.toShHom).rightAdjoint_preservesLimits
  letI : PreservesColimitsOfSize.{0, 0} P :=
    (RingedSpace.Hom.pushforwardPullbackAdjunctionOfIso e).leftAdjoint_preservesColimits
  letI : PreservesFiniteLimits P := PreservesLimitsOfSize.preservesFiniteLimits _
  letI : PreservesFiniteColimits P := PreservesColimitsOfSize.preservesFiniteColimits _
  apply mapsTo_of_exact f
  intro M hM
  letI := hM
  exact moduleObj_isQuasicoherent_of_isIso f M

/-- Derived pushforward along a quasi-compact, quasi-separated morphism preserves ambient
derived modules with quasicoherent cohomology. -/
theorem mapsTo {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).inverseImage
          (RingedSpace.moduleDerivedPushforward f.toShHom) := sorry

end pushforwardCohomologyIn

/-- The specified open-subspace direct image has quasicoherent cohomology for a
quasi-compact open inclusion. This transports the existing direct-image theorem along
the comparison of the two actual right-derived models. -/
theorem openPushforward_hasQuasicoherentCohomology (X : Scheme.{u}) (U : X.Opens)
    [QuasiCompact U.ι]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)
      ((RingedSpace.modulePushforwardFromOpenDerived U).obj E.obj) := by
  apply ObjectProperty.prop_of_iso _
    ((RingedSpace.OpenSubspace.Pushforward.derivedPushforwardIso X.toRingedSpace U).app
      E.obj).symm
  exact pushforwardCohomologyIn.mapsTo U.ι E.obj E.property

/-- Extension by the specified `Rj_*`, without choosing an essential preimage of
restriction. No pseudo-coherence on the ambient scheme is asserted. -/
noncomputable def openPushforwardExtension (X : Scheme.{u}) (U : X.Opens)
    [QuasiCompact U.ι]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)) :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
  ⟨(RingedSpace.modulePushforwardFromOpenDerived U).obj E.obj,
    openPushforward_hasQuasicoherentCohomology X U E⟩

/-- Ambient derived pushforward restricted to complexes with quasicoherent cohomology. -/
noncomputable def pushforwardCohomologyIn {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⥤
      DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).lift
      ((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
          RingedSpace.moduleDerivedPushforward f.toShHom)
      (fun E ↦ pushforwardCohomologyIn.mapsTo f E.obj E.property)

namespace pushforwardCohomologyIn

/-- Forgetting the restricted ambient pushforward recovers ambient derived pushforward. -/
noncomputable def inclusionIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    pushforwardCohomologyIn f ⋙
        (DerivedCategory.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).ι ≅
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
          RingedSpace.moduleDerivedPushforward f.toShHom :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).liftCompιIso
      ((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
          RingedSpace.moduleDerivedPushforward f.toShHom)
      (fun E ↦ mapsTo f E.obj E.property)

/-- Restrict the actual ambient direct image to a target open. The comparison is
the specified open-base-change mate, precomposed with the full-subcategory
inclusion; it involves no choice of an isomorphism of derived objects.
In particular it applies to every affine open of the target. -/
noncomputable def openRestrictionComparison {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (V : S.Opens) :
    pushforwardCohomologyIn f ⋙ inclusion S ⋙
        RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V ⟶
      (inclusion X ⋙
        RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
          (RingedSpace.preimageOpen f.toShHom V)) ⋙
        RingedSpace.moduleDerivedPushforward
          (RingedSpace.restrictedMorphismToOpen f.toShHom V) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (inclusionIso f).hom
      (RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (inclusion X)
      (RingedSpace.OpenSubspace.BaseChange.derivedCanonicalComparison f.toShHom V) ≫
    (Functor.associator (inclusion X)
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
        (RingedSpace.preimageOpen f.toShHom V))
      (RingedSpace.moduleDerivedPushforward
        (RingedSpace.restrictedMorphismToOpen f.toShHom V))).inv

/-- The specified restriction comparison is invertible on every open, including
the empty open. No compactness assumption on the target is needed. -/
theorem openRestrictionComparison_isIso {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (V : S.Opens) :
    IsIso (openRestrictionComparison f V) := by
  letI := RingedSpace.OpenSubspace.BaseChange.derivedCanonicalComparison_isIso f.toShHom V
  unfold openRestrictionComparison
  infer_instance

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem openRestrictionComparison_app {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (V : S.Opens) (E : DerivedQCoh X) :
    (openRestrictionComparison f V).app E =
      (RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V).map
          ((inclusionIso f).hom.app E) ≫
        (RingedSpace.OpenSubspace.BaseChange.derivedCanonicalComparison f.toShHom V).app
          E.obj := by
  simp [openRestrictionComparison]

end pushforwardCohomologyIn

/-- For a morphism of Noetherian schemes, canonical derived quasicoherent pushforward and
restricted ambient derived pushforward agree after applying the comparison functors. -/
theorem pushforwardComparison_isomorphic {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian X] [IsNoetherian Y] :
    IsIsomorphic
      (QCoh.Derived.pushforward f ⋙ comparison Y)
      (comparison X ⋙ pushforwardCohomologyIn f) := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh
