module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.NormalizedPairing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.PullbackSections
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DualizingModule
public import ReasLib.RingTheory.Normal.RationalSingularity

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open RingedSpace.Module.Derived

noncomputable section

universe u

namespace IsRationalSingularity

/-- The degree-minus-two derived global-sections functor over `Spec A`, with scalars
transported back to `A`. -/
noncomputable abbrev dualizingGlobalSectionsFunctor (A : Type u) [CommRing A] :
    RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace ⥤ ModuleCat.{u} A :=
  GlobalSections.functor
      (Spec (CommRingCat.of A)).toRingedSpace ⋙
    DerivedCategory.homologyFunctor
      (ModuleCat (Scheme.globalSectionsRing (Spec (CommRingCat.of A)))) (-2 : ℤ) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom


/-- The derived sections unit in degree minus two, using the fixed shift comparison. -/
noncomputable def shiftedSectionsUnit (S : Scheme.{u}) (M : S.Modules) :
    (RingedSpace.moduleGlobalSectionsFunctor S.toRingedSpace).obj M ⟶
      (GlobalSections.functor S.toRingedSpace ⋙
        DerivedCategory.homologyFunctor (ModuleCat (Scheme.globalSectionsRing S)) (-2 : ℤ)).obj
        (((DerivedCategory.singleFunctor S.Modules 0).obj M)⟦(2 : ℤ)⟧) :=
  let G := GlobalSections.functor S.toRingedSpace
  let H := DerivedCategory.homologyFunctor (ModuleCat (Scheme.globalSectionsRing S)) (-2 : ℤ)
  let K := (DerivedCategory.singleFunctor S.Modules 0).obj M
  Scheme.DerivedQCoh.ProperDualizingComplex.globalSectionsToHomologyZero S M ≫
    (((DerivedCategory.homologyFunctor (ModuleCat (Scheme.globalSectionsRing S)) 0).shiftIso
      (2 : ℤ) (-2 : ℤ) 0 (by decide)).app (G.obj K)).inv ≫
    H.map ((G.commShiftIso (2 : ℤ)).inv.app K)

/-- The section value is unchanged when ordinary sections are computed after pushforward. -/
noncomputable def ordinarySectionsComparison (A : Type u) [CommRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (M : X.Modules) :
    Scheme.Hom.globalSectionsMod f M ⟶
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).obj
        ((RingedSpace.moduleGlobalSectionsFunctor (Spec (CommRingCat.of A)).toRingedSpace).obj
          ((RingedSpace.Hom.pushforward f.toShHom).obj M)) :=
  let source := Scheme.Hom.globalSectionsMod f M
  let target := (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).obj
    ((RingedSpace.moduleGlobalSectionsFunctor (Spec (CommRingCat.of A)).toRingedSpace).obj
      ((RingedSpace.Hom.pushforward f.toShHom).obj M))
  @ModuleCat.ofHom A _ (source : Type u) (target : Type u)
    source.isAddCommGroup source.isModule target.isAddCommGroup target.isModule
    { toFun := fun s ↦ s
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- The canonical source comparison: ordinary sections, derived sections unit, and the
cochain-level pushforward unit, with their specified shift comparisons. -/
noncomputable def traceSourceUnit (A : Type u) [CommRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (M : X.Modules) :
    Scheme.Hom.globalSectionsMod f M ⟶
      (dualizingGlobalSectionsFunctor A).obj
        ((RingedSpace.moduleDerivedPushforward f.toShHom).obj
          (((DerivedCategory.singleFunctor X.Modules 0).obj M)⟦(2 : ℤ)⟧)) :=
  let S := Spec (CommRingCat.of A)
  let P := RingedSpace.Hom.pushforward f.toShHom
  let RP := RingedSpace.moduleDerivedPushforward f.toShHom
  let K := (CochainComplex.singleFunctor X.Modules (-2 : ℤ)).obj M
  let eX := ((DerivedCategory.singleFunctors X.Modules).shiftIso
    (2 : ℤ) (-2 : ℤ) 0 (by decide)).app M
  let eP := ((DerivedCategory.singleFunctors S.Modules).shiftIso
    (2 : ℤ) (-2 : ℤ) 0 (by decide)).app (P.obj M)
  let d := eP.hom ≫
    DerivedCategory.Q.map ((P.mapCochainComplexSingleFunctor (-2 : ℤ)).inv.app M) ≫
      (RingedSpace.moduleDerivedPushforward.unit f.toShHom).app K ≫ RP.map eX.inv
  ordinarySectionsComparison A f M ≫
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).map
      (shiftedSectionsUnit S (P.obj M)) ≫
    (dualizingGlobalSectionsFunctor A).map d

set_option backward.isDefEq.respectTransparency false in
/-- The base normalization is the tilde/global-sections unit followed by the derived
sections unit and the specified exact tilde and shift comparisons. -/
noncomputable def traceTargetUnit (A : Type u) [CommRing A] (M : ModuleCat.{u} A) :
    M ⟶ (dualizingGlobalSectionsFunctor A).obj
      ((affineDerivedTilde A).obj ((ModuleCat.single0 M)⟦(2 : ℤ)⟧)) :=
  let S := Spec (CommRingCat.of A)
  let E : ModuleCat.{u} A ⥤ₑ S.Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  -- Use exactly the bundled exact owner used in affineDerivedTilde.
  letI : Limits.PreservesFiniteLimits E.obj := E.property.1
  letI : Limits.PreservesFiniteColimits E.obj := E.property.2
  letI : E.obj.Additive := ExactFunctor.additive E
  let R := ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  let K := ModuleCat.single0 M
  (tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app M ≫
    R.map (shiftedSectionsUnit S (tilde M)) ≫
    (dualizingGlobalSectionsFunctor A).map
      (((E.obj.mapDerivedCategorySingleFunctor 0).inv.app M)⟦(2 : ℤ)⟧' ≫
        ((affineDerivedTilde A).commShiftIso (2 : ℤ)).inv.app K)

/-- The normalization equation determines the target comparison uniquely. -/
theorem traceTargetComparison_unique (A : Type u) [CommRing A] (ωA : ModuleCat.{u} A)
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS_affine : ωS = (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
    (e e' : (dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
    (he : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫ e.hom = 𝟙 ωA)
    (he' : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫ e'.hom = 𝟙 ωA) :
    e = e' := by
  apply Iso.ext_inv
  have h := congrArg (fun q ↦ q ≫ e.inv) he
  have h' := congrArg (fun q ↦ q ≫ e'.inv) he'
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] at h h'
  exact h.symm.trans h'

/-- The prescribed local upper-shriek models have quasicoherent cohomology,
and quasicoherence descends along the normalization cover. This property of the
fixed underlying complex does not require identifying an arbitrary tensor on X
with the canonical tensor. -/
theorem normalizedSource_quasicoherent
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (hX : IsLocallyNoetherian X) (ωX : X.Modules)
    [MonoidalCategory (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (N : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧)) :
    Scheme.derivedQuasiCoherentModuleProperty X
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧) := sorry

/-- The derived normalized trace uses the comparison descended from the actual local
normalizations for the specified right adjoint. -/
noncomputable def normalizedModuleTrace
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (hX : IsLocallyNoetherian X) (ωX : X.Modules)
    [MonoidalCategory (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (N : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (a : Scheme.DerivedQCoh.PlusRightAdjoint f) :
    (RingedSpace.moduleDerivedPushforward f.toShHom).obj
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧) ⟶ ωS := by
  letI : IsLocallyNoetherian X := hX
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := ⟨⟩
  let W : Scheme.DerivedQCoh X := ⟨_,
    normalizedSource_quasicoherent A f hX ωX HS ωS hωS HX N⟩
  let V := Scheme.ModuleDerived.PseudoCoherent.quasicoherentObject ωS hωS.pseudoCoherent
  let e := @asIso _ _ _ _
    (Scheme.DerivedQCoh.NormalizedComparison.hom f HS HX W V hωS N a)
    (Scheme.DerivedQCoh.NormalizedComparison.hom_isIso f HS HX W V hωS N a)
  exact ((Scheme.DerivedQCoh.pushforwardCohomologyIn f).map e.inv ≫
    a.adjunction.counit.app V).hom

/-- The trace on sections for actual normalization data. The base complex is anchored to
`ωA[2]`; the target identification is required to invert the specified affine sections unit.
Thus changing it by an automorphism while keeping the normalization fixed is impossible. -/
noncomputable def normalizedTraceOnSections
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (hX : IsLocallyNoetherian X) (ωX : X.Modules) (ωA : ModuleCat.{u} A)
    [MonoidalCategory (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    (hωS_affine : ωS = (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (N : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (a : Scheme.DerivedQCoh.PlusRightAdjoint f)
    (targetComparison : (dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
    (targetComparison_normalized : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫
        targetComparison.hom = 𝟙 ωA) :
    Scheme.Hom.globalSectionsMod f ωX ⟶ ωA :=
  traceSourceUnit A f ωX ≫
    (dualizingGlobalSectionsFunctor A).map
      (normalizedModuleTrace A f hX ωX HS ωS hωS HX N a) ≫ targetComparison.hom

/-- The normalized dualizing trace from global sections on `X` to the base dualizing module. -/
noncomputable def dualizingTrace
    (A : Type u) [CommRing A] [IsDomain A] [IsRationalSingularity A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsModification f]
    (h_normal : X.isNormal) (h_locallyNoetherian : IsLocallyNoetherian X)
    (ωX : X.Modules) (hωX : @Scheme.IsDualizingModule X h_locallyNoetherian ωX)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (HA : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (ωA : ModuleCat.{u} A) (hωA : ModuleCat.IsDualizingModule ωA)
    [MonoidalCategory
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    (hωS_affine : ωS =
      (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (h_relative : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (a : Scheme.DerivedQCoh.PlusRightAdjoint f)
    (targetComparison : (dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
    (targetComparison_normalized : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫
        targetComparison.hom = 𝟙 ωA) :
    Scheme.Hom.globalSectionsMod f ωX ⟶ ωA :=
  normalizedTraceOnSections A f h_locallyNoetherian ωX ωA HS ωS hωS hωS_affine
    HX h_relative a targetComparison targetComparison_normalized

/-- The normalized trace is an isomorphism for a rational singularity. -/
theorem dualizingTrace_isIso
    (A : Type u) [CommRing A] [IsDomain A] [IsRationalSingularity A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsModification f]
    (h_normal : X.isNormal) (h_locallyNoetherian : IsLocallyNoetherian X)
    (ωX : X.Modules) (hωX : @Scheme.IsDualizingModule X h_locallyNoetherian ωX)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (HA : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (ωA : ModuleCat.{u} A) (hωA : ModuleCat.IsDualizingModule ωA)
    [MonoidalCategory
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    (hωS_affine : ωS =
      (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (h_relative : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (a : Scheme.DerivedQCoh.PlusRightAdjoint f)
    (targetComparison : (dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
    (targetComparison_normalized : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫
        targetComparison.hom = 𝟙 ωA) :
    IsIso (dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
      ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized) := sorry

/-- The adjunction mate of an explicitly supplied inverse to the normalized trace.
The two inverse laws characterize the Stacks map uniquely.  The inverse is input data:
this definition does not extract it from the admitted theorem `dualizingTrace_isIso`.
See `canonicalDualizingPullbackMap_existsUnique` for the source-facing existence statement. -/
noncomputable def canonicalDualizingPullbackMap
    (A : Type u) [CommRing A] [IsDomain A] [IsRationalSingularity A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsModification f]
    (h_normal : X.isNormal) (h_locallyNoetherian : IsLocallyNoetherian X)
    (ωX : X.Modules) (hωX : @Scheme.IsDualizingModule X h_locallyNoetherian ωX)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (HA : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (ωA : ModuleCat.{u} A) (hωA : ModuleCat.IsDualizingModule ωA)
    [MonoidalCategory
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    (hωS_affine : ωS =
      (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (h_relative : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (a : Scheme.DerivedQCoh.PlusRightAdjoint f)
    (targetComparison : (dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
    (targetComparison_normalized : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫
        targetComparison.hom = 𝟙 ωA)
    (traceInverse : ωA ⟶ Scheme.Hom.globalSectionsMod f ωX)
    (traceInverse_hom_id : traceInverse ≫
      (dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
        ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized) = 𝟙 ωA)
    (hom_traceInverse_id :
      (dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
        ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized) ≫ traceInverse =
        𝟙 (Scheme.Hom.globalSectionsMod f ωX)) :
    (Scheme.Modules.pullback f).obj (AlgebraicGeometry.tilde ωA) ⟶ ωX :=
  (Scheme.Modules.pullbackTildeHomEquiv f ωA ωX).symm traceInverse

/-- The adjunction mate of the constructed map is exactly the supplied inverse trace. -/
theorem canonicalDualizingPullbackMap_spec
    (A : Type u) [CommRing A] [IsDomain A] [IsRationalSingularity A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsModification f]
    (h_normal : X.isNormal) (h_locallyNoetherian : IsLocallyNoetherian X)
    (ωX : X.Modules) (hωX : @Scheme.IsDualizingModule X h_locallyNoetherian ωX)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (HA : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (ωA : ModuleCat.{u} A) (hωA : ModuleCat.IsDualizingModule ωA)
    [MonoidalCategory
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    (hωS_affine : ωS =
      (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (h_relative : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (a : Scheme.DerivedQCoh.PlusRightAdjoint f)
    (targetComparison : (dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
    (targetComparison_normalized : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫
        targetComparison.hom = 𝟙 ωA)
    (traceInverse : ωA ⟶ Scheme.Hom.globalSectionsMod f ωX)
    (traceInverse_hom_id : traceInverse ≫
      (dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
        ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized) = 𝟙 ωA)
    (hom_traceInverse_id :
      (dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
        ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized) ≫ traceInverse =
        𝟙 (Scheme.Hom.globalSectionsMod f ωX)) :
    (Scheme.Modules.pullbackTildeHomEquiv f ωA ωX)
      (canonicalDualizingPullbackMap A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA
        HS ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized
        traceInverse traceInverse_hom_id hom_traceInverse_id) = traceInverse :=
  (Scheme.Modules.pullbackTildeHomEquiv f ωA ωX).apply_symm_apply traceInverse

/-- Stacks, Tag 0BBU: there is a unique pullback map whose adjunction mate is a
two-sided inverse of the normalized trace.  This is a proposition, so the still-admitted
trace-isomorphism theorem is not used to manufacture data for a definition. -/
theorem canonicalDualizingPullbackMap_existsUnique
    (A : Type u) [CommRing A] [IsDomain A] [IsRationalSingularity A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsModification f]
    (h_normal : X.isNormal) (h_locallyNoetherian : IsLocallyNoetherian X)
    (ωX : X.Modules) (hωX : @Scheme.IsDualizingModule X h_locallyNoetherian ωX)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (HA : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (ωA : ModuleCat.{u} A) (hωA : ModuleCat.IsDualizingModule ωA)
    [MonoidalCategory
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hωS : ωS.IsDualizingComplex HS)
    (hωS_affine : ωS =
      (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (h_relative : RelativeData f HS HX ωS hωS
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (a : Scheme.DerivedQCoh.PlusRightAdjoint f)
    (targetComparison : (dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
    (targetComparison_normalized : traceTargetUnit A ωA ≫
      (dualizingGlobalSectionsFunctor A).map (eqToHom hωS_affine.symm) ≫
        targetComparison.hom = 𝟙 ωA) :
    ∃! φ : (Scheme.Modules.pullback f).obj (AlgebraicGeometry.tilde ωA) ⟶ ωX,
      (Scheme.Modules.pullbackTildeHomEquiv f ωA ωX) φ ≫
          (dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
            ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized) = 𝟙 ωA ∧
        (dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
          ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized) ≫
          (Scheme.Modules.pullbackTildeHomEquiv f ωA ωX) φ =
            𝟙 (Scheme.Hom.globalSectionsMod f ωX) := by
  let τ := dualizingTrace A f h_normal h_locallyNoetherian ωX hωX HA ωA hωA HS
        ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized
  let E := Scheme.Modules.pullbackTildeHomEquiv f ωA ωX
  letI : IsIso τ := dualizingTrace_isIso A f h_normal h_locallyNoetherian ωX hωX HA
    ωA hωA HS ωS hωS hωS_affine HX h_relative a targetComparison targetComparison_normalized
  change ∃! φ, E φ ≫ τ = 𝟙 ωA ∧ τ ≫ E φ = 𝟙 _
  refine ⟨E.symm (inv τ), ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]
    exact ⟨IsIso.inv_hom_id τ, IsIso.hom_inv_id τ⟩
  · intro φ hφ
    apply E.injective
    rw [Equiv.apply_symm_apply]
    calc
      E φ = E φ ≫ (τ ≫ inv τ) := by rw [IsIso.hom_inv_id, Category.comp_id]
      _ = (E φ ≫ τ) ≫ inv τ := (Category.assoc _ _ _).symm
      _ = inv τ := by rw [hφ.1, Category.id_comp]

end IsRationalSingularity
