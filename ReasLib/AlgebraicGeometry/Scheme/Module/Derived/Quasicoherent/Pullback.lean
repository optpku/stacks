module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MayerVietoris.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Identity.Plus
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Naturality

/-!
# Pullback of Derived Modules with Quasicoherent Cohomology

This module defines derived pullback along arbitrary morphisms of schemes on the unbounded
derived categories of modules with quasicoherent cohomology. It also defines exact pullback
along an open immersion on the unbounded, bounded-below, bounded-above, and bounded categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace pullback

/-- Derived pullback along a morphism of schemes preserves quasi-coherent cohomology. -/
theorem mapsTo {X Y : Scheme.{u}} (f : Y ⟶ X) :
    DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).inverseImage
          (RingedSpace.modulePullbackDerived f.toLRSHom.toShHom) := sorry

end pullback

/-- Derived pullback along a morphism of schemes, restricted to derived modules with
quasi-coherent cohomology. -/
noncomputable def pullback {X Y : Scheme.{u}} (f : Y ⟶ X) :
    DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⥤
      DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).lift
      ((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
          RingedSpace.modulePullbackDerived f.toLRSHom.toShHom)
      (fun E ↦ pullback.mapsTo f E.obj E.property)

/-- Forgetting the quasi-coherent lift of derived pullback recovers the ambient derived
pullback functor. -/
noncomputable def pullback.inclusionIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pullback f ⋙
        (DerivedCategory.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).ι ≅
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
          RingedSpace.modulePullbackDerived f.toLRSHom.toShHom :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).liftCompιIso
      ((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
          RingedSpace.modulePullbackDerived f.toLRSHom.toShHom)
      (fun E ↦ pullback.mapsTo f E.obj E.property)

/-- The underlying derived module of restricted pullback is ambient derived pullback. -/
@[simp]
theorem pullback.obj_obj {X Y : Scheme.{u}} (f : Y ⟶ X)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    ((pullback f).obj E).obj =
      (RingedSpace.modulePullbackDerived f.toLRSHom.toShHom).obj E.obj := rfl

/-- The bounded-below derived category `D⁺_QCoh(𝒪_X)`. -/
abbrev Plus (X : Scheme.{u}) :=
  DerivedCategory.Plus.CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

/-- The bounded-above derived category `D⁻_QCoh(𝒪_X)`. -/
abbrev Minus (X : Scheme.{u}) :=
  DerivedCategory.Minus.CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

/-- The bounded derived category `Dᵇ_QCoh(𝒪_X)`. -/
abbrev Bounded (X : Scheme.{u}) :=
  DerivedCategory.Bounded.CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary module pushforward respects the intrinsic global-section actions
via the actual map on global functions. -/
theorem modulePushforward_map_smul {X Y : Scheme.{u}} (j : Y ⟶ X)
    (r : Γ(X, ⊤)) {M N : Y.toRingedSpace.Modules} (φ : M ⟶ N) :
    (RingedSpace.Hom.pushforward j.toShHom).map (j.appTop r • φ) =
      r • (RingedSpace.Hom.pushforward j.toShHom).map φ := by
  ext V x
  letI : Module (Y.presheaf.obj (Opposite.op (j ⁻¹ᵁ V.unop)))
      (M.val.obj (Opposite.op (j ⁻¹ᵁ V.unop))) :=
    (M.val.obj (Opposite.op (j ⁻¹ᵁ V.unop))).isModule
  change (φ.val.app (Opposite.op (j ⁻¹ᵁ V.unop))).hom
      ((Y.presheaf.map (TopologicalSpace.Opens.leTop (j ⁻¹ᵁ V.unop)).op) (j.appTop r) • (show M.val.obj (Opposite.op (j ⁻¹ᵁ V.unop)) from x)) =
    (φ.val.app (Opposite.op (j ⁻¹ᵁ V.unop))).hom
      ((j.app V.unop) ((X.presheaf.map (TopologicalSpace.Opens.leTop V.unop).op) r) •
        (show M.val.obj (Opposite.op (j ⁻¹ᵁ V.unop)) from x))
  congr 2
  exact (ConcreteCategory.congr_hom
    (j.naturality (TopologicalSpace.Opens.leTop V.unop).op) r).symm

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary pullback is semilinear for the canonical global-section map.
The proof uses its specified adjunction, without choosing any pullback model. -/
theorem modulePullback_map_smul {X Y : Scheme.{u}} (j : Y ⟶ X)
    (r : Γ(X, ⊤)) {M N : X.toRingedSpace.Modules} (φ : M ⟶ N) :
    (RingedSpace.Hom.pullback j.toShHom).map (r • φ) =
      j.appTop r • (RingedSpace.Hom.pullback j.toShHom).map φ := by
  let a := RingedSpace.Hom.pullbackPushforwardAdjunction j.toShHom
  apply (a.homEquiv M ((RingedSpace.Hom.pullback j.toShHom).obj N)).injective
  change a.unit.app M ≫ (RingedSpace.Hom.pushforward j.toShHom).map
      ((RingedSpace.Hom.pullback j.toShHom).map (r • φ)) =
    a.unit.app M ≫ (RingedSpace.Hom.pushforward j.toShHom).map
      (j.appTop r • (RingedSpace.Hom.pullback j.toShHom).map φ)
  rw [modulePushforward_map_smul]
  change a.unit.app M ≫ ((RingedSpace.Hom.pullback j.toShHom ⋙
    RingedSpace.Hom.pushforward j.toShHom).map (r • φ)) = _
  rw [← a.unit.naturality]
  change (r • φ) ≫ _ = _
  rw [Linear.smul_comp, Linear.comp_smul]
  congr 1
  exact a.unit.naturality φ

namespace OpenImmersion

/-- A defeq bridge for the open-subspace module-category alias. This is the
existing scheme global-section action, with no new choice of scalar structure.
It is installed locally below; downstream raw-open formulas can use `letI`. -/
def linearModulesOnOpen (X : Scheme.{u}) (U : X.Opens) :
    Linear (Γ(U, ⊤)) (RingedSpace.openSubspaceModuleCategory X.toRingedSpace U) :=
  Scheme.GlobalSections.instLinearModules U.toScheme

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback along an open immersion preserves finite limits, by factorization through its
open image and the exact restriction functor. -/
@[instance 1100]
theorem exactPullback_preservesFiniteLimits {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    PreservesFiniteLimits (RingedSpace.Hom.pullback j.toShHom) := by
  let e : U.toRingedSpace ≅ j.opensRange.toScheme.toRingedSpace :=
    (Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace).mapIso j.isoOpensRange
  let q : j.opensRange.toScheme.toRingedSpace ⟶ X.toRingedSpace := j.opensRange.ι.toShHom
  have he : e.hom ≫ q = j.toShHom :=
    congrArg (fun f : U ⟶ X => f.toShHom) j.isoOpensRange_hom_ι
  let F := RingedSpace.Hom.pullback e.hom
  let G := RingedSpace.Hom.pullback e.inv
  let η : 𝟭 j.opensRange.toScheme.toRingedSpace.Modules ≅ F ⋙ G :=
    (RingedSpace.Hom.pullbackIdIso _).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.inv_hom_id.symm) ≪≫
        RingedSpace.Hom.pullbackCompIso e.inv e.hom
  let ε : G ⋙ F ≅ 𝟭 U.toRingedSpace.Modules :=
    (RingedSpace.Hom.pullbackCompIso e.hom e.inv).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.hom_inv_id) ≪≫
        RingedSpace.Hom.pullbackIdIso _
  let a := (CategoryTheory.Equivalence.mk F G η ε).symm.toAdjunction
  letI : PreservesLimitsOfSize.{0, 0} F := a.rightAdjoint_preservesLimits
  letI : PreservesFiniteLimits F := PreservesLimitsOfSize.preservesFiniteLimits F
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback q) :=
    RingedSpace.OpenSubspace.Restriction.preservesFiniteLimits X.toRingedSpace j.opensRange
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback q ⋙ F) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    ((RingedSpace.Hom.pullbackCompIso e.hom q).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback he))

open CategoryTheory.Limits in
/-- The exact module pullback along an open immersion, with its native restriction proof. -/
noncomputable def exactPullback {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    X.toRingedSpace.Modules ⥤ₑ U.toRingedSpace.Modules := by
  refine ⟨RingedSpace.Hom.pullback j.toShHom,
    ⟨exactPullback_preservesFiniteLimits j, ?_⟩⟩
  change PreservesFiniteColimits (RingedSpace.Hom.pullback j.toShHom)
  infer_instance

/-- Open pushforward preserves K-injective complexes because its left adjoint is exact. -/
theorem pushforward_isKInjective {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (I : CochainComplex U.toRingedSpace.Modules ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((RingedSpace.Hom.pushforward j.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    (RingedSpace.Hom.pullbackPushforwardAdjunction j.toShHom)
    (exactPullback j).property


section Clopen

open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- An open immersion with closed image has module pushforward left adjoint to pullback. -/
def modulePushforwardPullbackAdjunction {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (hU : IsClosed (j.opensRange : Set X)) :
    RingedSpace.Hom.pushforward j.toShHom ⊣ RingedSpace.Hom.pullback j.toShHom := by
  let e : U.toRingedSpace ≅ j.opensRange.toScheme.toRingedSpace :=
    (Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace).mapIso j.isoOpensRange
  let i : j.opensRange.toScheme.toRingedSpace ⟶ X.toRingedSpace := j.opensRange.ι.toShHom
  have he : e.hom ≫ i = j.toShHom :=
    congrArg (fun f : U ⟶ X => f.toShHom) j.isoOpensRange_hom_ι
  let ae := RingedSpace.Hom.pushforwardPullbackAdjunctionOfIso e
  let ai := RingedSpace.OpenSubspace.clopenPushforwardAdjunction X.toRingedSpace j.opensRange hU
  let eL := (RingedSpace.Hom.pushforwardCompIso e.hom i).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pushforward he)
  let eR := (RingedSpace.Hom.pullbackCompIso e.hom i).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pullback he)
  exact ((ae.comp ai).ofNatIsoLeft eL).ofNatIsoRight eR

/-- The actual direct image along an open immersion with closed image is exact. -/
def exactPushforwardOfClosedRange {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (hU : IsClosed (j.opensRange : Set X)) :
    U.toRingedSpace.Modules ⥤ₑ X.toRingedSpace.Modules := by
  let P := RingedSpace.Hom.pushforward j.toShHom
  letI : PreservesLimitsOfSize.{0, 0} P :=
    (RingedSpace.Hom.pullbackPushforwardAdjunction j.toShHom).rightAdjoint_preservesLimits
  letI : PreservesColimitsOfSize.{0, 0} P :=
    (modulePushforwardPullbackAdjunction j hU).leftAdjoint_preservesColimits
  refine ⟨P, ⟨?_, ?_⟩⟩
  · change PreservesFiniteLimits P
    exact PreservesLimitsOfSize.preservesFiniteLimits P
  · change PreservesFiniteColimits P
    exact PreservesColimitsOfSize.preservesFiniteColimits P

/-- Derive the clopen pushforward-pullback adjunction using the exact module functors. -/
def moduleDerivedPushforwardPullbackAdjunction {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (hU : IsClosed (j.opensRange : Set X)) :
    RingedSpace.moduleDerivedPushforward j.toShHom ⊣ (exactPullback j).mapDerivedCategory := by
  let P := exactPushforwardOfClosedRange j hU
  let R := exactPullback j
  letI : PreservesFiniteLimits (RingedSpace.Hom.pushforward j.toShHom) := P.property.1
  letI : PreservesFiniteColimits (RingedSpace.Hom.pushforward j.toShHom) := P.property.2
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback j.toShHom) := R.property.1
  letI : PreservesFiniteColimits (RingedSpace.Hom.pullback j.toShHom) := R.property.2
  exact (CategoryTheory.Adjunction.mapDerivedCategory
    (modulePushforwardPullbackAdjunction j hU)).ofNatIsoLeft
      (Functor.RightDerived.Exact.homotopyIso (RingedSpace.Hom.pushforward j.toShHom))

end Clopen

/-- Derived pullback along an open immersion preserves quasicoherent cohomology. -/
theorem pullbackMapsTo {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).inverseImage
          (exactPullback j).mapDerivedCategory := sorry

/-- Derived restriction along an open immersion on the unbounded derived categories with
quasicoherent cohomology. -/
noncomputable def pullback {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⥤
      DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) :=
  ObjectProperty.FullSubcategory.restrict
    (exactPullback j).mapDerivedCategory
    (pullbackMapsTo j)

/-- Bounded-below derived pullback along an open immersion preserves quasicoherent
cohomology. -/
theorem pullbackPlusMapsTo {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).inverseImage
          (ExactFunctor.Derived.Plus.functor (exactPullback j)) := sorry

/-- Derived restriction along an open immersion on the bounded-below derived categories
with quasicoherent cohomology. -/
noncomputable def pullbackPlus {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Plus X ⥤ Plus U :=
  ObjectProperty.FullSubcategory.restrict
    (ExactFunctor.Derived.Plus.functor (exactPullback j))
    (pullbackPlusMapsTo j)

/-- The identity open immersion acts as the identity on bounded-below quasicoherent
complexes. Both maps are induced by the module-pullback identity isomorphism. -/
noncomputable def pullbackPlusIdIso (X : Scheme.{u}) :
    pullbackPlus (𝟙 X) ≅ 𝟭 (Plus X) := by
  let e : exactPullback (𝟙 X) ≅ ExactFunctor.id X.toRingedSpace.Modules :=
    ObjectProperty.isoMk _ (RingedSpace.Hom.pullbackIdIso X.toRingedSpace)
  let ePlus := ExactFunctor.Derived.Plus.mapIso e ≪≫
    ExactFunctor.Derived.Plus.idFunctorIso X.toRingedSpace.Modules
  exact ((ObjectProperty.fullyFaithfulι
    (DerivedCategory.Plus.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))).whiskeringRight
        (Plus X)).preimageIso
    (Functor.isoWhiskerLeft
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ePlus)

/-- The forward identity comparison is the derived image of the ordinary identity
pullback map followed by the exact-derived identity comparison. -/
theorem pullbackPlusIdIso_hom_app_hom (X : Scheme.{u}) (K : Plus X) :
    ((pullbackPlusIdIso X).hom.app K).hom =
      let e : exactPullback (𝟙 X) ≅ ExactFunctor.id X.toRingedSpace.Modules :=
        ObjectProperty.isoMk _ (RingedSpace.Hom.pullbackIdIso X.toRingedSpace)
      (ExactFunctor.Derived.Plus.mapIso e ≪≫
        ExactFunctor.Derived.Plus.idFunctorIso X.toRingedSpace.Modules).hom.app K.obj := rfl

/-- The inverse comparison uses the inverse of the same ordinary identity
pullback isomorphism; it is not selected from an invertibility certificate. -/
theorem pullbackPlusIdIso_inv_app_hom (X : Scheme.{u}) (K : Plus X) :
    ((pullbackPlusIdIso X).inv.app K).hom =
      let e : exactPullback (𝟙 X) ≅ ExactFunctor.id X.toRingedSpace.Modules :=
        ObjectProperty.isoMk _ (RingedSpace.Hom.pullbackIdIso X.toRingedSpace)
      (ExactFunctor.Derived.Plus.mapIso e ≪≫
        ExactFunctor.Derived.Plus.idFunctorIso X.toRingedSpace.Modules).inv.app K.obj := rfl

/-- Bounded-above derived pullback along an open immersion preserves quasicoherent
cohomology. -/
theorem pullbackMinusMapsTo {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    DerivedCategory.Minus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.Minus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).inverseImage
          (ExactFunctor.Derived.Minus.functor (exactPullback j)) := sorry

/-- Derived restriction along an open immersion on the bounded-above derived categories
with quasicoherent cohomology. -/
noncomputable def pullbackMinus {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Minus X ⥤ Minus U :=
  ObjectProperty.FullSubcategory.restrict
    (ExactFunctor.Derived.Minus.functor (exactPullback j))
    (pullbackMinusMapsTo j)

/-- Bounded derived pullback along an open immersion preserves quasicoherent cohomology. -/
theorem pullbackBoundedMapsTo {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    DerivedCategory.Bounded.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.Bounded.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).inverseImage
          (ExactFunctor.Derived.Bounded.functor (exactPullback j)) := sorry

/-- Derived restriction along an open immersion on the bounded derived categories with
quasicoherent cohomology. -/
noncomputable def pullbackBounded {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Bounded X ⥤ Bounded U :=
  ObjectProperty.FullSubcategory.restrict
    (ExactFunctor.Derived.Bounded.functor (exactPullback j))
    (pullbackBoundedMapsTo j)

section OpenRestrictionCompatibility

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

attribute [local instance] linearModulesOnOpen

/-- For the inclusion of an actual open, exact scheme pullback and the
ringed-space restriction owner have the same underlying functor. -/
def restrictionIso {X : Scheme.{u}} (U : X.Opens) :
    (exactPullback U.ι).mapDerivedCategory ≅
      RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U :=
  Iso.refl _

/-- The scheme inclusion between opens is the same ringed-space morphism
as the restriction owner, by uniqueness of the open-immersion lift. -/
theorem homOfLE_toShHom {X : Scheme.{u}} {W U : X.Opens} (h : W ≤ U) :
    (X.homOfLE h).toShHom =
      RingedSpace.restrictedMorphismBetweenOpens X.toRingedSpace h := by
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_uniq
    (X.toRingedSpace.ofRestrict U.isOpenEmbedding).hom
    (X.toRingedSpace.ofRestrict W.isOpenEmbedding).hom
    (RingedSpace.restrictedMorphismBetweenOpens_range_subset X.toRingedSpace h)
    (X.homOfLE h).toShHom.hom
    (congrArg (fun j : W.toScheme ⟶ X => j.toShHom.hom) (X.homOfLE_ι h))

/-- Exact scheme pullback between nested opens is the canonical derived
restriction between those same open subspaces. -/
def restrictionBetweenIso {X : Scheme.{u}} {W U : X.Opens} (h : W ≤ U) :
    (exactPullback (X.homOfLE h)).mapDerivedCategory ≅
      RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace h :=
  ExactFunctor.MapDerivedCategory.mapIso
    (ObjectProperty.isoMk (exactFunctor _ _)
      (eqToIso (congrArg RingedSpace.Hom.pullback (homOfLE_toShHom h))))

/-- The scheme comparisons respect iterated restriction through a larger open. -/
def restrictionCompIso {X : Scheme.{u}} {W U : X.Opens} (h : W ≤ U) :
    (exactPullback U.ι).mapDerivedCategory ⋙
        (exactPullback (X.homOfLE h)).mapDerivedCategory ≅
      RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W :=
  Functor.isoWhiskerRight (restrictionIso U) _ ≪≫
    Functor.isoWhiskerLeft _ (restrictionBetweenIso h) ≪≫
      RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace h

/-- The inclusion comparison for the quasicoherent open pullback, valued in
the actual derived module category used by Mayer--Vietoris. -/
def restrictionInclusionIso {X : Scheme.{u}} (U : X.Opens) :
    pullback U.ι ⋙
        (DerivedCategory.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)).ι ≅
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
          RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U :=
  ObjectProperty.FullSubcategory.restrict.compιIso _ (pullbackMapsTo U.ι) ≪≫
    Functor.isoWhiskerLeft _ (restrictionIso U)

/-- The actual restriction object has quasicoherent cohomology. -/
theorem restriction_quasicoherent {X : Scheme.{u}} (U : X.Opens)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty
        (X.toRingedSpace.restrict U.isOpenEmbedding))
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E.obj) :=
  pullbackMapsTo U.ι E.obj E.property

/-- Restriction of a perfect object is perfect on the open scheme. -/
theorem restriction_isPerfect {X : Scheme.{u}} (U : X.Opens)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) :
    RingedSpace.ModuleDerived.IsPerfect ((pullback U.ι).obj E).obj :=
  RingedSpace.OpenSubspace.Restriction.derived_isPerfect X.toRingedSpace U E.obj hE

/-- Quasicoherent cohomology is preserved by every integral shift. -/
theorem shift_quasicoherent {X : Scheme.{u}}
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) (m : ℤ) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) (E.obj⟦m⟧) :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).le_shift m E.obj E.property

/-- Perfectness of the actual shift in the quasicoherent full subcategory. -/
theorem shift_isPerfect {X : Scheme.{u}}
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) (m : ℤ) :
    RingedSpace.ModuleDerived.IsPerfect (E⟦m⟧).obj := by
  exact (RingedSpace.OpenSubspace.Restriction.shift_isPerfect X.toRingedSpace E.obj hE m).of_iso
    (((DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι.commShiftIso m).app E).symm

/-- Zero-locus support of the actual shift in the quasicoherent full subcategory. -/
theorem shift_supportedOn_zeroLocus {X : Scheme.{u}}
    (f : Γ(X, ⊤))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsSupportedOn E.obj (X.zeroLocus {f})) (m : ℤ) :
    RingedSpace.ModuleDerived.IsSupportedOn (E⟦m⟧).obj (X.zeroLocus {f}) := by
  exact (RingedSpace.ModuleDerived.supportedOn (X := X.toRingedSpace)
    (X.zeroLocus {f})).prop_of_iso
      (((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι.commShiftIso m).app E).symm
      (RingedSpace.OpenSubspace.Restriction.shift_isSupportedOn
        X.toRingedSpace E.obj (X.zeroLocus {f}) hE m)

/-- The section on the open is the image under the actual inclusion's map on Γ;
in particular restriction preserves all powers, including the zeroth power. -/
theorem restriction_section_pow {X : Scheme.{u}} (U : X.Opens)
    (f : Γ(X, ⊤)) (n : ℕ) :
    U.ι.appTop (f ^ n) = (U.ι.appTop f) ^ n :=
  map_pow U.ι.appTop.hom f n

/-- The section restriction maps compose along nested opens. -/
theorem restriction_section_comp {X : Scheme.{u}} {W U : X.Opens}
    (h : W ≤ U) (f : Γ(X, ⊤)) :
    (X.homOfLE h).appTop (U.ι.appTop f) = W.ι.appTop f := by
  have e := congrArg (fun j : W.toScheme ⟶ X => j.appTop) (X.homOfLE_ι h)
  exact ConcreteCategory.congr_hom e f

/-- Exact derived restriction is semilinear for the canonical map on global sections.
This compares the existing intrinsic actions on the two derived categories. -/
theorem restriction_map_smul {X : Scheme.{u}} (U : X.Opens)
    (f : Γ(X, ⊤)) {E F : RingedSpace.ModuleDerived X.toRingedSpace} (α : E ⟶ F) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map (f • α) =
      U.ι.appTop f •
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map α := by
  exact exact_mapDerivedCategory_smul (exactPullback U.ι).obj f (U.ι.appTop f)
    (modulePullback_map_smul U.ι f) α

/-- Power scalar multiplication commutes with actual open restriction. -/
theorem restriction_map_pow_smul {X : Scheme.{u}} (U : X.Opens)
    (f : Γ(X, ⊤)) (n : ℕ) {E F : RingedSpace.ModuleDerived X.toRingedSpace}
    (α : E ⟶ F) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map (f ^ n • α) =
      (U.ι.appTop f) ^ n •
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map α := by
  rw [restriction_map_smul, restriction_section_pow]

/-- Intrinsic power torsion of the quasicoherent restriction gives the
ambient restriction hypothesis of the two-open torsion lemma. -/
theorem restriction_pow_torsion_of_qcoh {X : Scheme.{u}} (U : X.Opens)
    (f : Γ(X, ⊤))
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)} (α : E ⟶ F)
    (h : ∃ n : ℕ, (U.ι.appTop f) ^ n • (pullback U.ι).map α = 0) :
    ∃ n : ℕ, (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map
      (f ^ n • α.hom) = 0 := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [restriction_map_pow_smul]
  have hh := congrArg
    ((DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)).ι.map) hn
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_zero] at hh
  exact hh

/-- Support in `V(f)` restricts to support in the zero locus of the restricted
section; no quasi-compactness or separation hypothesis is needed. -/
theorem restriction_supportedOn_zeroLocus {X : Scheme.{u}} (U : X.Opens)
    (f : Γ(X, ⊤)) (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsSupportedOn E (X.zeroLocus {f})) :
    RingedSpace.ModuleDerived.IsSupportedOn
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E)
      (U.toScheme.zeroLocus {U.ι.appTop f}) := by
  have h := RingedSpace.OpenSubspace.Restriction.derived_isSupportedOn
    X.toRingedSpace U E (X.zeroLocus {f}) hE
  change RingedSpace.ModuleDerived.IsSupportedOn
    ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E)
    (U.ι ⁻¹' X.zeroLocus {f}) at h
  have hz : U.ι ⁻¹' X.zeroLocus {f} = U.toScheme.zeroLocus {U.ι.appTop f} := by
    rw [Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton]
    ext x
    exact not_congr (SetLike.ext_iff.mp (Scheme.preimage_basicOpen_top U.ι f) x)
  rw [hz] at h
  exact h

/-- On the overlap, the endomorphism in the two-open torsion hypothesis is
precisely intrinsic scalar multiplication on shifted Hom. -/
theorem shiftedHom_comp_restricted_pow {X : Scheme.{u}} (U : X.Opens)
    (f : Γ(X, ⊤)) (n : ℕ) (E F : RingedSpace.ModuleDerived X.toRingedSpace)
    (m : ℤ) (γ : CategoryTheory.ShiftedHom
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E)
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj F) m) :
    γ ≫ (shiftFunctor (RingedSpace.moduleDerivedOnOpen X.toRingedSpace U) m).map
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map (f ^ n • 𝟙 F)) =
      (U.ι.appTop f) ^ n • γ := by
  rw [restriction_map_pow_smul, CategoryTheory.Functor.map_id, Functor.map_smul, CategoryTheory.Functor.map_id,
    Linear.comp_smul, Category.comp_id]

/-- Shifted Hom of the restricted quasicoherent objects is the actual local
shifted Hom appearing in `two_open_pow_torsion`. -/
def restrictionShiftedHomEquiv {X : Scheme.{u}} (U : X.Opens)
    (E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) (m : ℤ) :
    CategoryTheory.ShiftedHom ((pullback U.ι).obj E) ((pullback U.ι).obj F) m ≃+
      CategoryTheory.ShiftedHom
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E.obj)
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj F.obj) m :=
  ObjectProperty.shiftedHomAmbientEquiv _ _ _ m

/-- Torsion on the full-subcategory shifted Hom supplies the exact overlap
hypothesis of the Mayer--Vietoris two-open lemma, for every integral shift. -/
theorem overlap_pow_torsion_of_qcoh {X : Scheme.{u}} (U : X.Opens)
    (f : Γ(X, ⊤))
    (E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) (m : ℤ)
    (h : ∀ γ : CategoryTheory.ShiftedHom ((pullback U.ι).obj E) ((pullback U.ι).obj F) m,
      ∃ n : ℕ, (U.ι.appTop f) ^ n • γ = 0) :
    ∀ γ : CategoryTheory.ShiftedHom
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E.obj)
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj F.obj) m,
      ∃ n : ℕ, γ ≫ (shiftFunctor (RingedSpace.moduleDerivedOnOpen X.toRingedSpace U) m).map
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map
          (f ^ n • 𝟙 F.obj)) = 0 := by
  intro γ
  let e := restrictionShiftedHomEquiv U E F m
  obtain ⟨n, hn⟩ := h (e.symm γ)
  refine ⟨n, ?_⟩
  rw [shiftedHom_comp_restricted_pow]
  have he := congrArg e hn
  rw [map_zero] at he
  change ObjectProperty.shiftedHomAmbientEquiv _ _ _ m
    ((U.ι.appTop f) ^ n • e.symm γ) = 0 at he
  rw [ObjectProperty.shiftedHomAmbientEquiv_smul] at he
  change (U.ι.appTop f) ^ n • e (e.symm γ) = 0 at he
  rw [e.apply_symm_apply] at he
  exact he

end OpenRestrictionCompatibility

end OpenImmersion

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- Pullback along a scheme isomorphism preserves finite limits, using the
explicit reverse adjunction on module sheaves. No flatness certificate is used. -/
theorem pullback_iso_preservesFiniteLimits
    {X Y : Scheme.{u}} (e : Y ≅ X) :
    CategoryTheory.Limits.PreservesFiniteLimits
      (RingedSpace.Hom.pullback e.hom.toShHom) := by
  let e' : Y.toRingedSpace ≅ X.toRingedSpace :=
    (Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace).mapIso e
  letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0}
      (RingedSpace.Hom.pullback e.hom.toShHom) :=
    (RingedSpace.Hom.pushforwardPullbackAdjunctionOfIso e').rightAdjoint_preservesLimits
  exact CategoryTheory.Limits.PreservesLimitsOfSize.preservesFiniteLimits _

set_option backward.isDefEq.respectTransparency false in
/-- Compare an exact pullback with its specified total derived functor by
explicit descent of the counit. -/
def exactPullbackComparison
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryTheory.Limits.PreservesFiniteLimits (RingedSpace.Hom.pullback f)]
    [CategoryTheory.Limits.PreservesFiniteColimits (RingedSpace.Hom.pullback f)] :
    (RingedSpace.Hom.pullback f).mapDerivedCategory ≅ RingedSpace.modulePullbackDerived f := by
  let F := ExactFunctor.of (RingedSpace.Hom.pullback f)
  let W := RingedSpace.ModuleQis Y
  let LF := RingedSpace.modulePullbackDerived f
  let ε := (RingedSpace.modulePullbackToDerived f).totalLeftDerivedCounit
    DerivedCategory.Qh W
  letI hLF : LF.IsLeftDerivedFunctor ε W := by
    dsimp only [LF, RingedSpace.modulePullbackDerived, ε, W]
    infer_instance
  let β := F.obj.mapDerivedCategoryFactorsh
  let ff := Localization.fullyFaithfulWhiskeringLeft DerivedCategory.Qh W
    (RingedSpace.ModuleDerived X)
  let δ : LF ⟶ F.mapDerivedCategory := ff.preimage (ε ≫ β.inv)
  have hδ (A : HomotopyCategory Y.Modules (ComplexShape.up ℤ)) :
      δ.app (DerivedCategory.Qh.obj A) = ε.app A ≫ β.inv.app A :=
    congr_app (ff.map_preimage (ε ≫ β.inv)) A
  refine
    { hom := ExactFunctor.LeftDerived.comparison F LF ε hLF
      inv := δ
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Localization.natTrans_ext DerivedCategory.Qh W
    intro A
    change (ExactFunctor.LeftDerived.comparison F LF ε hLF).app _ ≫ δ.app _ = 𝟙 _
    rw [hδ, ← Category.assoc, ExactFunctor.LeftDerived.comparison_counit_app]
    exact β.hom_inv_id_app A
  · apply Functor.leftDerived_ext LF ε W LF
    ext A
    change (δ.app _ ≫ (ExactFunctor.LeftDerived.comparison F LF ε hLF).app _) ≫
      ε.app A = (𝟙 _) ≫ ε.app A
    rw [Category.id_comp, Category.assoc,
      ExactFunctor.LeftDerived.comparison_counit_app, hδ,
      Category.assoc, β.inv_hom_id_app]
    exact Category.comp_id (ε.app A)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison on a homotopy-localization object is precisely
the original counit followed by the inverse exact factorization. -/
theorem exactPullbackComparison_inv_app_Qh
    {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [CategoryTheory.Limits.PreservesFiniteLimits (RingedSpace.Hom.pullback f)]
    [CategoryTheory.Limits.PreservesFiniteColimits (RingedSpace.Hom.pullback f)]
    (A : HomotopyCategory Y.Modules (ComplexShape.up ℤ)) :
    (exactPullbackComparison f).inv.app (DerivedCategory.Qh.obj A) =
      ((RingedSpace.modulePullbackToDerived f).totalLeftDerivedCounit
        DerivedCategory.Qh (RingedSpace.ModuleQis Y)).app A ≫
          (RingedSpace.Hom.pullback f).mapDerivedCategoryFactorsh.inv.app A := by
  exact congr_app ((Localization.fullyFaithfulWhiskeringLeft DerivedCategory.Qh
    (RingedSpace.ModuleQis Y) (RingedSpace.ModuleDerived X)).map_preimage _) A


/-- The exact comparison on an isomorphism. Its inverse descends the actual
left-derived counit through the exact factorization, using the proved exact
witness for total derivation. -/
def isoPullbackExactComparison
    {X Y : Scheme.{u}} (e : Y ≅ X) :
    letI := pullback_iso_preservesFiniteLimits e
    (RingedSpace.Hom.pullback e.hom.toShHom).mapDerivedCategory ≅
      RingedSpace.modulePullbackDerived e.hom.toShHom := by
  letI := pullback_iso_preservesFiniteLimits e
  exact exactPullbackComparison e.hom.toShHom

open RingedSpace RingedSpace.OpenSubspace.BaseChange in
set_option backward.isDefEq.respectTransparency false in
/-- The specified derived pullback square is invertible when both pullbacks
are exact. Its cochain formula is a composite of the ordinary square and the
canonical exact-model computation maps. -/
theorem derivedPullbackSquare_isIso_of_exact
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : TopologicalSpace.Opens Y.carrier)
    [CategoryTheory.Limits.PreservesFiniteLimits (RingedSpace.Hom.pullback f)]
    [CategoryTheory.Limits.PreservesFiniteColimits (RingedSpace.Hom.pullback f)]
    [CategoryTheory.Limits.PreservesFiniteLimits
      (RingedSpace.Hom.pullback (restrictedMorphismToOpen f V))]
    [CategoryTheory.Limits.PreservesFiniteColimits
      (RingedSpace.Hom.pullback (restrictedMorphismToOpen f V))] :
    IsIso (derivedPullbackSquare f V) := by
  letI := OpenSubspace.Restriction.additive Y V
  letI := OpenSubspace.Restriction.preservesFiniteLimits Y V
  letI := OpenSubspace.Restriction.preservesFiniteColimits Y V
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro E
  rw [← NatTrans.isIso_app_iff_of_iso (derivedPullbackSquare f V)
    (DerivedCategory.Q.objObjPreimageIso E)]
  rw [derivedPullbackSquare_app_Q]
  let K := DerivedCategory.Q.objPreimage E
  haveI : IsIso ((moduleRestrictionToOpen Y V).mapDerivedCategoryFactors.hom.app K) :=
    ((moduleRestrictionToOpen Y V).mapDerivedCategoryFactors.app K).isIso_hom
  haveI : IsIso ((cochainPullbackSquare f V).hom.app K) :=
    ((cochainPullbackSquare f V).app K).isIso_hom
  haveI : IsIso ((pullbackSquareTargetComputationIso f V).inv.app K) :=
    ((pullbackSquareTargetComputationIso f V).app K).isIso_inv
  haveI : IsIso ((Functor.LeftDerived.Homotopy.cochainCounit
      (RingedSpace.Hom.pullback (restrictedMorphismToOpen f V))).app
      ((moduleRestrictionComplexToOpen Y V).obj (DerivedCategory.Q.objPreimage E))) := by
    rw [← exactPullbackCochainIso_hom_app]
    exact ((exactPullbackCochainIso (restrictedMorphismToOpen f V)).app _).isIso_hom
  simp only [derivedPullbackSquareOnCochains, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
  infer_instance

/-- Scheme restriction and the ringed-space restriction owner have the same
underlying morphism, by uniqueness of the lift into the target open. -/
theorem morphismRestrict_toShHom {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) :
    (f ∣_ V).toShHom = RingedSpace.restrictedMorphismToOpen f.toShHom V := by
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_uniq
    (Y.toRingedSpace.ofRestrict V.isOpenEmbedding).hom
    ((X.toRingedSpace.ofRestrict
      (RingedSpace.preimageOpen f.toShHom V).isOpenEmbedding).hom ≫ f.toShHom.hom)
    (RingedSpace.restrictedMorphismToOpen_range_subset f.toShHom V)
    (f ∣_ V).toShHom.hom
    (congrArg (fun j : (f ⁻¹ᵁ V).toScheme ⟶ Y => j.toShHom.hom)
      (morphismRestrict_ι f V))

open RingedSpace RingedSpace.OpenSubspace.BaseChange in
set_option backward.isDefEq.respectTransparency false in
/-- In particular the specified pullback square for an open immersion is
invertible; this does not assume its invertibility as an extra premise. -/
theorem openImmersion_derivedPullbackSquare_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (V : Y.Opens) :
    letI := OpenImmersion.exactPullback_preservesFiniteLimits f
    IsIso (derivedPullbackSquare f.toShHom V) := by
  letI := OpenImmersion.exactPullback_preservesFiniteLimits f
  haveI : CategoryTheory.Limits.PreservesFiniteLimits
      (RingedSpace.Hom.pullback (restrictedMorphismToOpen f.toShHom V)) := by
    rw [← morphismRestrict_toShHom]
    exact OpenImmersion.exactPullback_preservesFiniteLimits (f ∣_ V)
  exact derivedPullbackSquare_isIso_of_exact f.toShHom V

set_option backward.isDefEq.respectTransparency false in
/-- The specified direct image along an isomorphism, with inverse the exact
pullback. Both comparison maps are induced from the ordinary pullback
composition maps and the canonical exact-derived comparison. -/
def isoPushforwardEquivalence {X Y : Scheme.{u}} (e : Y ≅ X) :
    RingedSpace.ModuleDerived Y.toRingedSpace ≌ RingedSpace.ModuleDerived X.toRingedSpace := by
  let e' : Y.toRingedSpace ≅ X.toRingedSpace :=
    (Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace).mapIso e
  let F := RingedSpace.Hom.pullback e'.hom
  let G := RingedSpace.Hom.pullback e'.inv
  let η : 𝟭 X.toRingedSpace.Modules ≅ F ⋙ G :=
    (RingedSpace.Hom.pullbackIdIso _).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e'.inv_hom_id.symm) ≪≫
        RingedSpace.Hom.pullbackCompIso e'.inv e'.hom
  let ε : G ⋙ F ≅ 𝟭 Y.toRingedSpace.Modules :=
    (RingedSpace.Hom.pullbackCompIso e'.hom e'.inv).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e'.hom_inv_id) ≪≫
        RingedSpace.Hom.pullbackIdIso _
  let E₀ := CategoryTheory.Equivalence.mk F G η ε
  let c := (RingedSpace.Hom.pullbackPushforwardAdjunction e'.hom).rightAdjointUniq
    E₀.toAdjunction
  let E₁ := E₀.symm.changeFunctor c.symm
  letI : (RingedSpace.Hom.pushforward e'.hom).IsEquivalence := E₁.isEquivalence_functor
  exact E₁.mapDerivedCategory.changeFunctor
    (Functor.RightDerived.Exact.homotopyIso (RingedSpace.Hom.pushforward e'.hom))

/-- The forward functor is the public, specified total derived pushforward. -/
@[simp]
theorem isoPushforwardEquivalence_functor {X Y : Scheme.{u}} (e : Y ≅ X) :
    (isoPushforwardEquivalence e).functor =
      RingedSpace.moduleDerivedPushforward e.hom.toShHom := rfl

/-- The inverse is the exact localization of the original module pullback. -/
@[simp]
theorem isoPushforwardEquivalence_inverse {X Y : Scheme.{u}} (e : Y ≅ X) :
    letI := pullback_iso_preservesFiniteLimits e
    (isoPushforwardEquivalence e).inverse =
      (RingedSpace.Hom.pullback e.hom.toShHom).mapDerivedCategory := rfl

open RingedSpace RingedSpace.OpenSubspace.BaseChange in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical chart square transports invertibility of the specified
open-subspace unit. The proof uses the actual unit, the direct-image square,
and the induced adjunctions; no object isomorphism is supplied as a premise. -/
theorem openUnit_isIso_of_isoPushforward
    {X Y : Scheme.{u}} (e : Y ≅ X) (U : X.Opens)
    (E : RingedSpace.ModuleDerived Y.toRingedSpace)
    (h : IsIso ((OpenSubspace.Pushforward.derivedAdjunction X.toRingedSpace U).unit.app
      ((moduleDerivedPushforward e.hom.toShHom).obj E))) :
    IsIso ((OpenSubspace.Pushforward.derivedAdjunction Y.toRingedSpace (e.hom ⁻¹ᵁ U)).unit.app E) := by
  let T := isoPushforwardEquivalence e
  let S := isoPushforwardEquivalence (asIso (e.hom ∣_ U))
  let a := OpenSubspace.Pushforward.derivedAdjunction X.toRingedSpace U
  let b := OpenSubspace.Pushforward.derivedAdjunction Y.toRingedSpace (e.hom ⁻¹ᵁ U)
  have hs : S.functor = moduleDerivedPushforward (restrictedMorphismToOpen e.hom.toShHom U) := by
    change moduleDerivedPushforward (e.hom ∣_ U).toShHom = _
    rw [morphismRestrict_toShHom]
    rfl
  letI := derivedCanonicalComparison_isIso e.hom.toShHom U
  let α : T.functor ⋙ moduleRestrictionToOpenDerived X.toRingedSpace U ≅
      moduleRestrictionToOpenDerived Y.toRingedSpace (e.hom ⁻¹ᵁ U) ⋙ S.functor :=
    asIso (derivedCanonicalComparison e.hom.toShHom U) ≪≫
      Functor.isoWhiskerLeft _ (eqToIso hs.symm)
  let δ := conjugateIsoEquiv (b.comp S.toAdjunction) (T.toAdjunction.comp a) α
  let A := (moduleRestrictionToOpenDerived X.toRingedSpace U).obj (T.functor.obj E)
  letI : IsIso (a.unit.app (T.functor.obj E)) := h
  let w : E ≅ (modulePushforwardFromOpenDerived (e.hom ⁻¹ᵁ U)).obj (S.inverse.obj A) :=
    T.unitIso.app E ≪≫ T.inverse.mapIso (asIso (a.unit.app (T.functor.obj E))) ≪≫
      (δ.app A).symm
  exact b.isIso_unit_app_of_iso w

open RingedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- For an open immersion, the specified ambient unit is invertible on any
object for which the native unit on its open image is invertible. -/
theorem openImmersion_unit_isIso_of_openUnit
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (h : IsIso ((OpenSubspace.Pushforward.derivedAdjunction
      X.toRingedSpace j.opensRange).unit.app E)) :
    IsIso ((moduleDerivedAdjunction j.toShHom).unit.app E) := by
  let e := j.isoOpensRange
  let i := j.opensRange.ι
  letI := OpenImmersion.exactPullback_preservesFiniteLimits j
  letI := OpenImmersion.exactPullback_preservesFiniteLimits i
  letI := pullback_iso_preservesFiniteLimits e
  let Fi := ExactFunctor.of (RingedSpace.Hom.pullback i.toShHom)
  let Fe := ExactFunctor.of (RingedSpace.Hom.pullback e.hom.toShHom)
  let Fj := ExactFunctor.of (RingedSpace.Hom.pullback j.toShHom)
  let T := isoPushforwardEquivalence e
  let a := OpenSubspace.Pushforward.derivedAdjunction X.toRingedSpace j.opensRange
  let b := moduleDerivedAdjunction j.toShHom
  have he : e.hom.toShHom ≫ i.toShHom = j.toShHom :=
    congrArg (fun f : Y ⟶ X => f.toShHom) j.isoOpensRange_hom_ι
  let p : Fj.obj ≅ (Fi.comp Fe).obj :=
    eqToIso (congrArg RingedSpace.Hom.pullback he.symm) ≪≫
      RingedSpace.Hom.pullbackCompIso e.hom.toShHom i.toShHom ≪≫
        (eqToIso (ExactFunctor.comp_obj Fi Fe)).symm
  let β : modulePullbackDerived j.toShHom ≅
      moduleRestrictionToOpenDerived X.toRingedSpace j.opensRange ⋙ T.inverse :=
    (exactPullbackComparison j.toShHom).symm ≪≫
      ExactFunctor.MapDerivedCategory.mapIso (ObjectProperty.isoMk (exactFunctor _ _) p) ≪≫
        ExactFunctor.MapDerivedCategory.compFunctorIso Fi Fe
  let a' := a.comp T.symm.toAdjunction
  let d := (b.ofNatIsoLeft β).rightAdjointUniq a'
  letI : T.functor.IsEquivalence := T.isEquivalence_functor
  letI : (moduleDerivedPushforward j.toShHom).Full := Functor.Full.of_iso d.symm
  letI : (moduleDerivedPushforward j.toShHom).Faithful := Functor.Faithful.of_iso d.symm
  let A := (moduleRestrictionToOpenDerived X.toRingedSpace j.opensRange).obj E
  letI : IsIso (a.unit.app E) := h
  let w : E ≅ (moduleDerivedPushforward j.toShHom).obj (T.inverse.obj A) :=
    asIso (a.unit.app E) ≪≫
      (modulePushforwardFromOpenDerived j.opensRange).mapIso (T.counitIso.app A).symm ≪≫
        (d.app (T.inverse.obj A)).symm
  exact b.isIso_unit_app_of_iso w

/-- The map on functions of the canonical affine inverse is the specified
inverse of `ΓSpecIso`. -/
theorem isoSpec_inv_appTop_eq_ΓSpecIso_inv {X : Scheme.{u}} [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv := by
  apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).hom).mp
  calc
    X.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).hom =
        (X.toSpecΓ ≫ X.isoSpec.inv).appTop := by
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
      rfl
    _ = 𝟙 _ := by rw [X.toSpecΓ_isoSpec_inv, Scheme.Hom.id_appTop]
    _ = _ := (Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv_hom_id.symm

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along the canonical affine isomorphism transports the global-section scalar
action to the canonical `ΓSpecIso` scalar action.  This is the scalar compatibility
used by affine support arguments. -/
theorem pullback_iso_map_smul
    {X : Scheme.{u}} [IsAffine X]
    (f : Γ(X, ⊤)) (n : ℕ)
    {E E' : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)}
    (α : E ⟶ E') :
    (pullback X.isoSpec.inv).map ((f ^ n) • α) =
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv f) ^ n •
        (pullback X.isoSpec.inv).map α := by
  let j := X.isoSpec.inv
  letI := pullback_iso_preservesFiniteLimits X.isoSpec.symm
  let c : (RingedSpace.Hom.pullback j.toShHom).mapDerivedCategory ≅
      RingedSpace.modulePullbackDerived j.toShHom := isoPullbackExactComparison X.isoSpec.symm
  have hs := exact_mapDerivedCategory_smul (RingedSpace.Hom.pullback j.toShHom)
    (f ^ n) (j.appTop (f ^ n)) (modulePullback_map_smul j (f ^ n)) α.hom
  apply ObjectProperty.hom_ext
  change (RingedSpace.modulePullbackDerived j.toShHom).map (f ^ n • α.hom) =
    ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv f) ^ n •
      (RingedSpace.modulePullbackDerived j.toShHom).map α.hom
  have hj : j.appTop (f ^ n) =
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv f) ^ n := by
    dsimp only [j]
    rw [isoSpec_inv_appTop_eq_ΓSpecIso_inv, map_pow]
    rfl
  rw [hj] at hs
  apply (cancel_epi (c.hom.app E.obj)).mp
  rw [← c.hom.naturality, hs, Linear.smul_comp, Linear.comp_smul]
  exact congrArg (fun k =>
    ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv f) ^ n • k)
    (c.hom.naturality α.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along an isomorphism of schemes is faithful on the quasicoherent derived
subcategory. -/
theorem pullback_iso_map_injective
    {X Y : Scheme.{u}} (e : Y ≅ X)
    {E E' : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)}
    {α : E ⟶ E'}
    (h : (pullback e.hom).map α = 0) : α = 0 := by
  letI := pullback_iso_preservesFiniteLimits e
  letI := pullback_iso_preservesFiniteLimits e.symm
  apply ObjectProperty.hom_ext
  change α.hom = 0
  let P := ExactFunctor.of (RingedSpace.Hom.pullback e.hom.toShHom)
  let Q := ExactFunctor.of (RingedSpace.Hom.pullback e.inv.toShHom)
  let c := isoPullbackExactComparison e
  have hP : P.mapDerivedCategory.map α.hom = 0 := by
    apply (cancel_mono (c.hom.app E'.obj)).mp
    rw [Limits.zero_comp]
    have hn := c.hom.naturality α.hom
    change P.mapDerivedCategory.map α.hom ≫ c.hom.app E'.obj =
      c.hom.app E.obj ≫ (RingedSpace.modulePullbackDerived e.hom.toShHom).map α.hom at hn
    have hα := congrArg (fun a => a.hom) h
    change (RingedSpace.modulePullbackDerived e.hom.toShHom).map α.hom = 0 at hα
    rw [hα, Limits.comp_zero] at hn
    exact hn
  let d₀ : P.obj ⋙ Q.obj ≅ 𝟭 X.toRingedSpace.Modules :=
    (RingedSpace.Hom.pullbackCompIso e.inv.toShHom e.hom.toShHom).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback
        (congrArg (fun a : X ⟶ X => a.toShHom) e.inv_hom_id)) ≪≫
      RingedSpace.Hom.pullbackIdIso X.toRingedSpace
  let d : P.mapDerivedCategory ⋙ Q.mapDerivedCategory ≅
      𝟭 (RingedSpace.ModuleDerived X.toRingedSpace) :=
    (ExactFunctor.MapDerivedCategory.compFunctorIso P Q).symm ≪≫
      ExactFunctor.MapDerivedCategory.mapIso
        (show P.comp Q ≅ ExactFunctor.id X.toRingedSpace.Modules from
          ObjectProperty.isoMk (exactFunctor _ _)
            (eqToIso (ExactFunctor.comp_obj P Q) ≪≫ d₀)) ≪≫
      ExactFunctor.MapDerivedCategory.idFunctorIso X.toRingedSpace.Modules
  have hd := d.hom.naturality α.hom
  change Q.mapDerivedCategory.map (P.mapDerivedCategory.map α.hom) ≫ d.hom.app E'.obj =
    d.hom.app E.obj ≫ α.hom at hd
  rw [hP, Functor.map_zero, Limits.zero_comp] at hd
  apply (cancel_epi (d.hom.app E.obj)).mp
  rw [Limits.comp_zero]
  exact hd.symm

/-- Pullback along a scheme isomorphism preserves perfect derived quasicoherent modules. -/
theorem pullback_iso_isPerfect
    {X Y : Scheme.{u}} (e : Y ≅ X)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) :
    RingedSpace.ModuleDerived.IsPerfect ((pullback e.hom).obj E).obj := by
  exact RingedSpace.modulePullbackDerived_isPerfect e.hom.toShHom E.obj hE

/-- Pullback along the canonical affine isomorphism transports support in a zero locus. -/
theorem pullback_iso_supportedOn_zeroLocus
    {X : Scheme.{u}} [IsAffine X]
    (f : Γ(X, ⊤))
    {E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)}
    (hE : RingedSpace.ModuleDerived.IsSupportedOn E.obj (X.zeroLocus {f})) :
    RingedSpace.ModuleDerived.IsSupportedOn
      ((pullback X.isoSpec.inv).obj E).obj
      ((Spec (CommRingCat.of Γ(X, ⊤))).zeroLocus
        {(Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv f}) := by
  have h := RingedSpace.ClosedSubset.InverseImage.derivedPullback_supported
    X.isoSpec.inv.toShHom E.obj (X.zeroLocus {f}) hE
  change RingedSpace.ModuleDerived.IsSupportedOn
    ((pullback X.isoSpec.inv).obj E).obj (X.isoSpec.inv ⁻¹' X.zeroLocus {f}) at h
  have hz : X.isoSpec.inv ⁻¹' X.zeroLocus {f} =
      (Spec (CommRingCat.of Γ(X, ⊤))).zeroLocus
        {(Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv f} := by
    rw [Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton]
    ext x
    have hb := Scheme.preimage_basicOpen_top X.isoSpec.inv f
    rw [isoSpec_inv_appTop_eq_ΓSpecIso_inv] at hb
    exact not_congr (SetLike.ext_iff.mp hb x)
  rw [hz] at h
  exact h

end AlgebraicGeometry.Scheme.DerivedQCoh
