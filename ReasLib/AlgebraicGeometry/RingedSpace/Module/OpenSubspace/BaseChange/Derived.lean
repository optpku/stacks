module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.RightIso

/-!
# Derived base change for restriction to an open

The comparison is the right-derived extension of the specified ordinary mate.
Its maps use the actual K-injective models and their augmentation maps. Only
the inverse of this fixed comparison uses the invertibility certificate below.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace ComplexShape

noncomputable section
universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier)

attribute [local instance] OpenSubspace.Restriction.additive
  OpenSubspace.Restriction.preservesFiniteLimits
  OpenSubspace.Restriction.preservesFiniteColimits

/-- Compare the specified K-injective model with the public total derived image.
Both universal structures come with their actual augmentation maps. -/
def pushforwardModelIso :
    Functor.KInjectiveModel.derived (RingedSpace.Hom.pushforward f) ≅
      moduleDerivedPushforward f := by
  letI hNative : (moduleDerivedPushforward f).IsRightDerivedFunctor
      (moduleDerivedPushforward.unit f)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) :=
    Functor.RightDerived.KInjective.isRightDerived (RingedSpace.Hom.pushforward f)
  exact @Functor.KInjectiveModel.isoOfModel
    X.Modules _ _ _ Y.Modules _ _ _ _ (RingedSpace.Hom.pushforward f) _
    (moduleDerivedPushforward f) (moduleDerivedPushforward.unit f) hNative

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exact postcomposition preserves the actual K-injective augmentation. -/
theorem modelPostcompose_unit_app {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier)
    (B : CochainComplex X.Modules ℤ) :
    (moduleRestrictionToOpenDerived Y V).map
        ((Functor.KInjectiveModel.unit (RingedSpace.Hom.pushforward f)).app B) ≫
        (Functor.KInjectiveModel.postcomposeIso (RingedSpace.Hom.pushforward f)
          (moduleRestrictionToOpen Y V)).hom.app (DerivedCategory.Q.obj B) =
      (moduleRestrictionToOpenDerivedFactors Y V
        (((RingedSpace.Hom.pushforward f).mapHomologicalComplex (up ℤ)).obj B)).hom ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso
            (Iso.refl (RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V))
            (up ℤ)).hom.app B) ≫
        (Functor.KInjectiveModel.unit
          (RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V)).app B := by
  let η := (CochainComplex.KInjectiveResolution.Construction.augmentation X.Modules).app B
  let c := Functor.mapHomologicalComplexCompIso
    (Iso.refl (RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V)) (up ℤ)
  have he := (moduleRestrictionToOpen Y V).mapDerivedCategoryFactors.hom.naturality
    (((RingedSpace.Hom.pushforward f).mapHomologicalComplex (up ℤ)).map η)
  have hc := congrArg DerivedCategory.Q.map (c.hom.naturality η)
  simp only [Functor.comp_map, Functor.map_comp] at he hc
  simp only [Functor.KInjectiveModel.postcomposeIso, Localization.liftNatIso,
    Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso, Iso.refl_hom,
    Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
    Functor.KInjectiveModel.postcomposeOnCochains, NatIso.ofComponents_hom_app,
    Functor.KInjectiveModel.postcomposeOnInput, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.KInjectiveModel.unit, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  dsimp only [Functor.KInjectiveModel.ordinaryCochain, Functor.comp_map]
  erw [Iso.map_inv_hom_id_assoc
    ((Functor.KInjectiveModel.fac (RingedSpace.Hom.pushforward f)).app B)
    (moduleRestrictionToOpenDerived Y V), reassoc_of% he, reassoc_of% hc]
  rfl

/-- Restrict a complex, then apply the specified augmentation for the direct image
along the restricted morphism. The remaining maps are exact-restriction factors. -/
def restrictedUnit :
    Functor.KInjectiveModel.ordinaryCochain
        (moduleRestrictionToOpen X (preimageOpen f V) ⋙
          RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V)) ⟶
      DerivedCategory.Q ⋙ (moduleRestrictionToOpenDerived X (preimageOpen f V) ⋙
        Functor.KInjectiveModel.derived
          (RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V))) :=
  Functor.whiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (moduleRestrictionToOpen X (preimageOpen f V) ⋙
          RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V))) (up ℤ)).inv
      DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft
      ((moduleRestrictionToOpen X (preimageOpen f V)).mapHomologicalComplex (up ℤ))
      (Functor.KInjectiveModel.unit
        (RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V))) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (moduleRestrictionToOpen X (preimageOpen f V)).mapDerivedCategoryFactors.inv
      (Functor.KInjectiveModel.derived
        (RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V))) ≫
    (Functor.associator _ _ _).hom

/-- Derive a supplied ordinary comparison by the actual K-injective extension
formula, with exact restriction as postcomposition on the source. -/
def deriveComparison
    (α : RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V ⟶
      moduleRestrictionToOpen X (preimageOpen f V) ⋙
        RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V)) :
    moduleDerivedPushforward f ⋙ moduleRestrictionToOpenDerived Y V ⟶
      moduleRestrictionToOpenDerived X (preimageOpen f V) ⋙
        moduleDerivedPushforward (restrictedMorphismToOpen f V) :=
  (Functor.isoWhiskerRight (pushforwardModelIso f)
      (moduleRestrictionToOpenDerived Y V)).inv ≫
    (Functor.KInjectiveModel.postcomposeIso (RingedSpace.Hom.pushforward f)
      (moduleRestrictionToOpen Y V)).hom ≫
    Functor.KInjectiveModel.extensionDesc
      (RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V)
      (moduleRestrictionToOpenDerived X (preimageOpen f V) ⋙
        Functor.KInjectiveModel.derived
          (RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V)))
      (Functor.whiskerRight (NatTrans.mapHomologicalComplex α (up ℤ))
        DerivedCategory.Q ≫ restrictedUnit f V) ≫
    (Functor.isoWhiskerLeft (moduleRestrictionToOpenDerived X (preimageOpen f V))
      (pushforwardModelIso (restrictedMorphismToOpen f V))).hom

/-- The specified derived mate: derive the ordinary canonical mate, retaining
the K-injective extension maps rather than selecting a comparison isomorphism. -/
def derivedCanonicalComparison :
    moduleDerivedPushforward f ⋙ moduleRestrictionToOpenDerived Y V ⟶
      moduleRestrictionToOpenDerived X (preimageOpen f V) ⋙
        moduleDerivedPushforward (restrictedMorphismToOpen f V) :=
  deriveComparison f V (canonicalComparison f V)

set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed derived base-change comparison retains the actual public
right-derived augmentations on both sides of the open square. -/
theorem derivedCanonicalComparison_augmentation (B : CochainComplex X.Modules ℤ) :
    (moduleRestrictionToOpenDerived Y V).map ((moduleDerivedPushforward.unit f).app B) ≫
        (derivedCanonicalComparison f V).app (DerivedCategory.Q.obj B) ≫
        (moduleDerivedPushforward (restrictedMorphismToOpen f V)).map
          (moduleRestrictionToOpenDerivedFactors X (preimageOpen f V) B).hom =
      (moduleRestrictionToOpenDerivedFactors Y V
        (((RingedSpace.Hom.pushforward f).mapHomologicalComplex (up ℤ)).obj B)).hom ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (canonicalComparison f V) (up ℤ)).app B) ≫
        (moduleDerivedPushforward.unit (restrictedMorphismToOpen f V)).app
          ((moduleRestrictionComplexToOpen X (preimageOpen f V)).obj B) := by
  let g := restrictedMorphismToOpen f V
  let W := preimageOpen f V
  let T := moduleRestrictionToOpenDerived X W
  let RG := Functor.KInjectiveModel.derived (RingedSpace.Hom.pushforward g)
  let β := Functor.whiskerRight
    (NatTrans.mapHomologicalComplex (canonicalComparison f V) (up ℤ)) DerivedCategory.Q ≫
      restrictedUnit f V
  have hp := DerivedAdjunction.pushforwardModelIso_unit_app f B
  change (Functor.KInjectiveModel.unit (RingedSpace.Hom.pushforward f)).app B ≫
    (pushforwardModelIso f).hom.app (DerivedCategory.Q.obj B) = _ at hp
  have hγ := congr_app
    (Functor.KInjectiveModel.extensionDesc_fac
      (RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V) (T ⋙ RG) β) B
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hγ
  rw [← hp, Functor.map_comp]
  dsimp only [derivedCanonicalComparison, deriveComparison, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  simp only [Category.assoc]
  erw [Iso.map_hom_inv_id_assoc
    ((pushforwardModelIso f).app (DerivedCategory.Q.obj B))
    (moduleRestrictionToOpenDerived Y V),
    reassoc_of% modelPostcompose_unit_app f V B,
    reassoc_of% hγ]
  have hs :
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V))
        (up ℤ)).hom.app B = 𝟙 _ := by
    ext n
    rfl
  have ht :
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (moduleRestrictionToOpen X W ⋙ RingedSpace.Hom.pushforward g))
        (up ℤ)).inv.app B = 𝟙 _ := by
    ext n
    rfl
  have hp' := DerivedAdjunction.pushforwardModelIso_unit_app g
    ((moduleRestrictionComplexToOpen X W).obj B)
  change (Functor.KInjectiveModel.unit (RingedSpace.Hom.pushforward g)).app
      ((moduleRestrictionComplexToOpen X W).obj B) ≫
      (pushforwardModelIso g).hom.app
        (DerivedCategory.Q.obj ((moduleRestrictionComplexToOpen X W).obj B)) = _ at hp'
  have hψ := (pushforwardModelIso g).hom.naturality
    (moduleRestrictionToOpenDerivedFactors X W B).inv
  dsimp only [β, restrictedUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app]
  simp only [hs, Category.assoc]
  erw [ht, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  erw [reassoc_of% hψ,
    Iso.map_inv_hom_id (moduleRestrictionToOpenDerivedFactors X W B)
      (moduleDerivedPushforward g), Category.comp_id, hp']

/-- The literal sectionwise base-change map derives to the specified mate. -/
theorem derive_baseChangeIso_hom :
    deriveComparison f V (baseChangeIso f V).hom = derivedCanonicalComparison f V := by
  rw [baseChangeIso_hom_eq_comparison]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified direct-image augmentation is invertible on a K-injective input.
Indeed its augmentation is a quasi-isomorphism between K-injective complexes,
hence a homotopy equivalence preserved by the additive direct-image functor. -/
theorem pushforwardModelUnit_isIso (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    IsIso ((Functor.KInjectiveModel.unit (RingedSpace.Hom.pushforward f)).app I) := by
  let η : I ⟶
      (CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj I :=
    (CochainComplex.KInjectiveResolution.Construction.augmentation X.Modules).app I
  letI : QuasiIso η :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso X.Modules I
  letI : ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff η).mp inferInstance
  letI : QuasiIso (((RingedSpace.Hom.pushforward f).mapHomologicalComplex (up ℤ)).map η) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨(RingedSpace.Hom.pushforward f).mapHomotopyEquiv e,
        congrArg ((RingedSpace.Hom.pushforward f).mapHomologicalComplex _).map he⟩
  dsimp only [Functor.KInjectiveModel.unit, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
    Functor.KInjectiveModel.ordinaryCochain, Functor.comp_map]
  change IsIso (𝟙 _ ≫ DerivedCategory.Q.map
    (((RingedSpace.Hom.pushforward f).mapHomologicalComplex (up ℤ)).map η) ≫ _)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a K-injective input still computes the derived direct image.
All other factors of the restricted unit are exact-restriction isomorphisms. -/
theorem restrictedUnit_isIso (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    IsIso ((restrictedUnit f V).app I) := by
  letI := moduleRestrictionToOpen_isKInjective (preimageOpen f V) I
  letI := pushforwardModelUnit_isIso (restrictedMorphismToOpen f V)
    (((moduleRestrictionToOpen X (preimageOpen f V)).mapHomologicalComplex (up ℤ)).obj I)
  simp only [restrictedUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The fixed derived mate is invertible: on each specified K-injective replacement,
the ordinary base-change isomorphism and the restricted augmentation are invertible. -/
theorem derivedCanonicalComparison_isIso :
    IsIso (derivedCanonicalComparison f V) := by
  let G := moduleRestrictionToOpenDerived X (preimageOpen f V) ⋙
    Functor.KInjectiveModel.derived
      (RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V))
  let β := Functor.whiskerRight
    (NatTrans.mapHomologicalComplex (canonicalComparison f V) (up ℤ))
    DerivedCategory.Q ≫ restrictedUnit f V
  have hβ (I : CochainComplex X.Modules ℤ) [I.IsKInjective] : IsIso (β.app I) := by
    letI := restrictedUnit_isIso f V I
    simp only [β, NatTrans.comp_app, Functor.whiskerRight_app]
    rw [← baseChangeIso_hom_eq_comparison]
    change IsIso (DerivedCategory.Q.map
      ((NatIso.mapHomologicalComplex (baseChangeIso f V) (up ℤ)).hom.app I) ≫ _)
    infer_instance
  let γ := Functor.KInjectiveModel.extensionDesc
    (RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V) G β
  haveI : IsIso γ := by
    apply (NatTrans.isIso_iff_isIso_app γ).mpr
    intro E
    rw [← NatTrans.isIso_app_iff_of_iso γ (DerivedCategory.Q.objObjPreimageIso E)]
    let K := DerivedCategory.Q.objPreimage E
    letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules K
    letI := hβ ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj K)
    change IsIso (γ.app (DerivedCategory.Q.obj K))
    dsimp only [γ, Functor.KInjectiveModel.extensionDesc]
    simp only [Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso,
      Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]
    dsimp only [Functor.KInjectiveModel.extensionDescOnCochains,
      Functor.KInjectiveModel.extensionDescOnInput]
    infer_instance
  change IsIso ((Functor.isoWhiskerRight (pushforwardModelIso f)
    (moduleRestrictionToOpenDerived Y V)).inv ≫
    (Functor.KInjectiveModel.postcomposeIso (RingedSpace.Hom.pushforward f)
      (moduleRestrictionToOpen Y V)).hom ≫ γ ≫
    (Functor.isoWhiskerLeft (moduleRestrictionToOpenDerived X (preimageOpen f V))
      (pushforwardModelIso (restrictedMorphismToOpen f V))).hom)
  infer_instance

/-- The unique inverse of the specified derived mate, whose invertibility is proved
on K-injective replacements. No object or arbitrary comparison is selected from an
existence theorem. -/
def derivedBaseChangeIso :
    moduleDerivedPushforward f ⋙ moduleRestrictionToOpenDerived Y V ≅
      moduleRestrictionToOpenDerived X (preimageOpen f V) ⋙
        moduleDerivedPushforward (restrictedMorphismToOpen f V) := by
  letI := derivedCanonicalComparison_isIso f V
  exact asIso (derivedCanonicalComparison f V)

/-- The forward map is the designated derived mate. -/
@[simp] theorem derivedBaseChangeIso_hom :
    (derivedBaseChangeIso f V).hom = derivedCanonicalComparison f V := rfl

/-- Restriction of the actual K-injective open direct image. The source uses
the open-pushforward owner, and the target uses the induced open immersion
over the inverse-image open in `U`. -/
def derivedOpenBaseChangeIso (U V : Opens X.carrier) :
    modulePushforwardFromOpenDerived U ⋙ moduleRestrictionToOpenDerived X V ≅
      moduleRestrictionToOpenDerived (X.restrict U.isOpenEmbedding)
          (preimageOpen (X.ofRestrict U.isOpenEmbedding) V) ⋙
        moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict U.isOpenEmbedding) V) :=
  Functor.isoWhiskerRight (OpenSubspace.Pushforward.derivedPushforwardIso X U)
      (moduleRestrictionToOpenDerived X V) ≪≫
    derivedBaseChangeIso (X.ofRestrict U.isOpenEmbedding) V

/-- The open-direct-image specialization still has the specified mate as its
forward map, after the canonical model comparison. -/
@[simp] theorem derivedOpenBaseChangeIso_hom (U V : Opens X.carrier) :
    (derivedOpenBaseChangeIso U V).hom =
      (Functor.isoWhiskerRight (OpenSubspace.Pushforward.derivedPushforwardIso X U)
        (moduleRestrictionToOpenDerived X V)).hom ≫
          derivedCanonicalComparison (X.ofRestrict U.isOpenEmbedding) V := rfl

/-- The given ordinary pullback square applied degreewise, with the canonical
comparisons between composites and degreewise functors on both sides. -/
def cochainPullbackSquare :
    moduleRestrictionComplexToOpen Y V ⋙
        (RingedSpace.Hom.pullback (restrictedMorphismToOpen f V)).mapHomologicalComplex (up ℤ) ≅
      (RingedSpace.Hom.pullback f).mapHomologicalComplex (up ℤ) ⋙
        moduleRestrictionComplexToOpen X (preimageOpen f V) :=
  Functor.mapHomologicalComplexCompIso (canonicalPullbackSquare f V) (up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl (RingedSpace.Hom.pullback f ⋙
        moduleRestrictionToOpen X (preimageOpen f V))) (up ℤ)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary mate equation is retained degree by degree. The unit here
is the adjunction unit, rather than a K-injective augmentation. -/
theorem cochain_unit_comparison (A : CochainComplex Y.Modules ℤ) :
    (moduleRestrictionComplexToOpen Y V).map
        ((DerivedAdjunction.cochainAdjunction f).unit.app A) ≫
        (NatTrans.mapHomologicalComplex (canonicalComparison f V) (up ℤ)).app
          (((RingedSpace.Hom.pullback f).mapHomologicalComplex (up ℤ)).obj A) =
      (DerivedAdjunction.cochainAdjunction (restrictedMorphismToOpen f V)).unit.app
          ((moduleRestrictionComplexToOpen Y V).obj A) ≫
        ((RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V)).mapHomologicalComplex
          (up ℤ)).map ((cochainPullbackSquare f V).hom.app A) := by
  apply HomologicalComplex.hom_ext
  intro n
  simpa [cochainPullbackSquare, Functor.mapHomologicalComplexCompIso,
    DerivedAdjunction.cochainAdjunction, Adjunction.mapHomologicalComplexAdjunction,
    canonicalComparison] using
    (unit_mateEquiv (RingedSpace.Hom.pullbackPushforwardAdjunction f)
      (RingedSpace.Hom.pullbackPushforwardAdjunction (restrictedMorphismToOpen f V))
      (canonicalPullbackSquare f V).hom (A.X n))

section ExactPullback

variable [Limits.PreservesFiniteLimits (RingedSpace.Hom.pullback f)]
  [Limits.PreservesFiniteColimits (RingedSpace.Hom.pullback f)]

/-- The exact-model computation of the specified total inverse image. Both
arrows come from native exact localization and its canonical comparison. -/
def exactPullbackCochainIso :
    DerivedCategory.Q ⋙ modulePullbackDerived f ≅
      (RingedSpace.Hom.pullback f).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft DerivedCategory.Q (modulePullbackDerivedExactIso f).symm ≪≫
    (RingedSpace.Hom.pullback f).mapDerivedCategoryFactors

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The exact-model computation has the actual left-derived counit as its
forward map. -/
theorem exactPullbackCochainIso_hom_app (A : CochainComplex Y.Modules ℤ) :
    (exactPullbackCochainIso f).hom.app A =
      (Functor.LeftDerived.Homotopy.cochainCounit (RingedSpace.Hom.pullback f)).app A := by
  rw [DerivedAdjunction.pullbackCochainCounit_app]
  apply (cancel_epi
    ((modulePullbackDerivedExactIso f).hom.app (DerivedCategory.Q.obj A))).mp
  simp only [exactPullbackCochainIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    Iso.hom_inv_id_app_assoc]
  exact (DerivedAdjunction.pullbackExactIso_computation f A).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the actual global adjunction unit with the exact
pullback computation and the public direct-image augmentation. -/
theorem unit_exactPullbackCochainIso_app (A : CochainComplex Y.Modules ℤ) :
    (moduleDerivedAdjunction f).unit.app (DerivedCategory.Q.obj A) ≫
        (moduleDerivedPushforward f).map ((exactPullbackCochainIso f).hom.app A) =
      DerivedCategory.Q.map ((DerivedAdjunction.cochainAdjunction f).unit.app A) ≫
        (moduleDerivedPushforward.unit f).app
          (((RingedSpace.Hom.pullback f).mapHomologicalComplex (up ℤ)).obj A) := by
  change (DerivedAdjunction.unit f).app (DerivedCategory.Q.obj A) ≫ _ = _
  rw [DerivedAdjunction.unit_app_Q, exactPullbackCochainIso_hom_app,
    DerivedAdjunction.pullbackCochainCounit_app]
  exact DerivedAdjunction.unitOnCochain_augmentation f A

/-- Compute iterated inverse image through the original ordinary pullback
square, using the exactness of global inverse image on the target side. -/
def pullbackSquareTargetComputationIso :
    DerivedCategory.Q ⋙
        (modulePullbackDerived f ⋙
          moduleRestrictionToOpenDerived X (preimageOpen f V)) ≅
      ((RingedSpace.Hom.pullback f).mapHomologicalComplex (up ℤ) ⋙
        moduleRestrictionComplexToOpen X (preimageOpen f V)) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (exactPullbackCochainIso f)
      (moduleRestrictionToOpenDerived X (preimageOpen f V)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      ((RingedSpace.Hom.pullback f).mapHomologicalComplex (up ℤ))
      (moduleRestrictionToOpen X (preimageOpen f V)).mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem pullbackSquareTargetComputationIso_hom_app (A : CochainComplex Y.Modules ℤ) :
    (pullbackSquareTargetComputationIso f V).hom.app A =
      (moduleRestrictionToOpenDerived X (preimageOpen f V)).map
          ((exactPullbackCochainIso f).hom.app A) ≫
        (moduleRestrictionToOpenDerivedFactors X (preimageOpen f V)
          (((RingedSpace.Hom.pullback f).mapHomologicalComplex (up ℤ)).obj A)).hom := by
  simp [pullbackSquareTargetComputationIso]
  rfl

/-- The canonical restriction-composition comparison before descent. It uses
only the ordinary pullback square, the local left-derived counit, and exact
restriction computations; no base-change mate or adjunction unit defines it. -/
def derivedPullbackSquareOnCochains :
    DerivedCategory.Q ⋙
        (moduleRestrictionToOpenDerived Y V ⋙
          modulePullbackDerived (restrictedMorphismToOpen f V)) ⟶
      DerivedCategory.Q ⋙
        (modulePullbackDerived f ⋙
          moduleRestrictionToOpenDerived X (preimageOpen f V)) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (moduleRestrictionToOpen Y V).mapDerivedCategoryFactors.hom
      (modulePullbackDerived (restrictedMorphismToOpen f V)) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (moduleRestrictionComplexToOpen Y V)
      (Functor.LeftDerived.Homotopy.cochainCounit
        (RingedSpace.Hom.pullback (restrictedMorphismToOpen f V))) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (cochainPullbackSquare f V).hom
      DerivedCategory.Q ≫
    (pullbackSquareTargetComputationIso f V).inv

/-- Descend the specified restriction-composition comparison. In particular,
its definition is independent of `derivedCanonicalComparison`. -/
def derivedPullbackSquare :
    moduleRestrictionToOpenDerived Y V ⋙
        modulePullbackDerived (restrictedMorphismToOpen f V) ⟶
      modulePullbackDerived f ⋙ moduleRestrictionToOpenDerived X (preimageOpen f V) :=
  Localization.liftNatTrans (DerivedCategory.Q (C := Y.Modules))
    (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    _ _ _ _ (derivedPullbackSquareOnCochains f V)

@[simp]
theorem derivedPullbackSquare_app_Q (A : CochainComplex Y.Modules ℤ) :
    (derivedPullbackSquare f V).app (DerivedCategory.Q.obj A) =
      (derivedPullbackSquareOnCochains f V).app A := by
  simp [derivedPullbackSquare, Localization.liftNatTrans_app]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction-composition comparison is computed by the local
left-derived counit and the original cochain square. -/
theorem derivedPullbackSquare_computation (A : CochainComplex Y.Modules ℤ) :
    (derivedPullbackSquare f V).app (DerivedCategory.Q.obj A) ≫
        (pullbackSquareTargetComputationIso f V).hom.app A =
      (modulePullbackDerived (restrictedMorphismToOpen f V)).map
          (moduleRestrictionToOpenDerivedFactors Y V A).hom ≫
        (Functor.LeftDerived.Homotopy.cochainCounit
          (RingedSpace.Hom.pullback (restrictedMorphismToOpen f V))).app
            ((moduleRestrictionComplexToOpen Y V).obj A) ≫
        DerivedCategory.Q.map ((cochainPullbackSquare f V).hom.app A) := by
  rw [derivedPullbackSquare_app_Q]
  simp [derivedPullbackSquareOnCochains, Category.assoc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a localized complex, restriction of the specified global unit followed
by the specified base-change mate is the local adjunction unit transported
through the canonical restriction-composition comparison. -/
theorem derivedCanonicalComparison_unit_app_Q (A : CochainComplex Y.Modules ℤ) :
    (moduleRestrictionToOpenDerived Y V).map
        ((moduleDerivedAdjunction f).unit.app (DerivedCategory.Q.obj A)) ≫
        (derivedCanonicalComparison f V).app
          ((modulePullbackDerived f).obj (DerivedCategory.Q.obj A)) =
      (moduleDerivedAdjunction (restrictedMorphismToOpen f V)).unit.app
          ((moduleRestrictionToOpenDerived Y V).obj (DerivedCategory.Q.obj A)) ≫
        (moduleDerivedPushforward (restrictedMorphismToOpen f V)).map
          ((derivedPullbackSquare f V).app (DerivedCategory.Q.obj A)) := by
  let g := restrictedMorphismToOpen f V
  let R := moduleDerivedPushforward g
  let S := moduleRestrictionToOpenDerived Y V
  let a := (moduleRestrictionToOpenDerivedFactors Y V A).hom
  let d := (exactPullbackCochainIso f).hom.app A
  let c := (cochainPullbackSquare f V).hom.app A
  let K := (pullbackSquareTargetComputationIso f V).hom.app A
  let M := a ≫
    DerivedCategory.Q.map ((DerivedAdjunction.cochainAdjunction g).unit.app
      ((moduleRestrictionComplexToOpen Y V).obj A)) ≫
    (moduleDerivedPushforward.unit g).app
      (((RingedSpace.Hom.pullback g).mapHomologicalComplex (up ℤ)).obj
        ((moduleRestrictionComplexToOpen Y V).obj A)) ≫ R.map (DerivedCategory.Q.map c)
  have hr :
      (moduleDerivedAdjunction g).unit.app (S.obj (DerivedCategory.Q.obj A)) ≫
        R.map ((derivedPullbackSquare f V).app (DerivedCategory.Q.obj A)) ≫ R.map K = M := by
    rw [← R.map_comp, derivedPullbackSquare_computation]
    simp only [Functor.map_comp]
    rw [← reassoc_of% ((moduleDerivedAdjunction g).unit.naturality a),
      moduleDerivedAdjunction_unit_cochainCounit_app_assoc]
  have hl :
      S.map ((moduleDerivedAdjunction f).unit.app (DerivedCategory.Q.obj A)) ≫
        (derivedCanonicalComparison f V).app
          ((modulePullbackDerived f).obj (DerivedCategory.Q.obj A)) ≫ R.map K = M := by
    have he := (moduleRestrictionToOpen Y V).mapDerivedCategoryFactors.hom.naturality
      ((DerivedAdjunction.cochainAdjunction f).unit.app A)
    have hu := congrArg DerivedCategory.Q.map (cochain_unit_comparison f V A)
    have hb := (moduleDerivedPushforward.unit g).naturality c
    simp only [Functor.comp_map, Functor.map_comp] at he hu hb
    dsimp only [K]
    rw [pullbackSquareTargetComputationIso_hom_app]
    simp only [Functor.map_comp]
    rw [← reassoc_of% ((derivedCanonicalComparison f V).naturality d),
      ← Category.assoc (S.map ((moduleDerivedAdjunction f).unit.app
        (DerivedCategory.Q.obj A))), ← S.map_comp,
      unit_exactPullbackCochainIso_app]
    simp only [Functor.map_comp, Category.assoc]
    rw [derivedCanonicalComparison_augmentation]
    erw [reassoc_of% he, reassoc_of% hu, hb]
    rfl
  apply (cancel_mono (R.map K)).mp
  simpa only [Category.assoc] using hl.trans hr.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical open-base-change map is compatible with the specified
adjunction units on every unbounded derived object. -/
theorem derivedCanonicalComparison_unit (E : ModuleDerived Y) :
    (moduleRestrictionToOpenDerived Y V).map ((moduleDerivedAdjunction f).unit.app E) ≫
        (derivedCanonicalComparison f V).app ((modulePullbackDerived f).obj E) =
      (moduleDerivedAdjunction (restrictedMorphismToOpen f V)).unit.app
          ((moduleRestrictionToOpenDerived Y V).obj E) ≫
        (moduleDerivedPushforward (restrictedMorphismToOpen f V)).map
          ((derivedPullbackSquare f V).app E) := by
  let g := restrictedMorphismToOpen f V
  let S := moduleRestrictionToOpenDerived Y V
  let R := moduleDerivedPushforward g
  let e := DerivedCategory.Q.objObjPreimageIso E
  have hu := congrArg S.map ((moduleDerivedAdjunction f).unit.naturality e.hom)
  have hb := (derivedCanonicalComparison f V).naturality
    ((modulePullbackDerived f).map e.hom)
  have hl := (moduleDerivedAdjunction g).unit.naturality (S.map e.hom)
  have hc := congrArg R.map ((derivedPullbackSquare f V).naturality e.hom)
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at hu hb hl hc
  apply (cancel_epi (S.map e.hom)).mp
  erw [reassoc_of% hu, hb,
    reassoc_of% (derivedCanonicalComparison_unit_app_Q f V (DerivedCategory.Q.objPreimage E)),
    reassoc_of% hl, hc]

end ExactPullback

/-- For the square of two opens of an arbitrary ringed space, the restricted
ambient unit is the local unit transported by the specified comparisons.
There are no finiteness or nonemptiness hypotheses on either open. -/
theorem derivedOpenCanonicalComparison_unit (X : RingedSpace.{u})
    (U V : Opens X.carrier) (E : ModuleDerived X) :
    (moduleRestrictionToOpenDerived X V).map
        ((moduleDerivedAdjunction (X.ofRestrict U.isOpenEmbedding)).unit.app E) ≫
        (derivedCanonicalComparison (X.ofRestrict U.isOpenEmbedding) V).app
          ((modulePullbackDerived (X.ofRestrict U.isOpenEmbedding)).obj E) =
      (moduleDerivedAdjunction
        (restrictedMorphismToOpen (X.ofRestrict U.isOpenEmbedding) V)).unit.app
          ((moduleRestrictionToOpenDerived X V).obj E) ≫
        (moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict U.isOpenEmbedding) V)).map
          ((derivedPullbackSquare (X.ofRestrict U.isOpenEmbedding) V).app E) :=
  derivedCanonicalComparison_unit (X.ofRestrict U.isOpenEmbedding) V E

/-! The literal intersection and the inverse-image open have different carriers.
The following comparisons retain the actual open immersions on both sides. -/

/-- The range of the iterated open immersion is the actual intersection. -/
theorem intersectionPreimage_range (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    Set.range (X.ofRestrict (U ⊓ V).isOpenEmbedding).hom.base =
      Set.range (((X.restrict V.isOpenEmbedding).ofRestrict
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U).isOpenEmbedding).hom ≫
          (X.ofRestrict V.isOpenEmbedding).hom).base := by
  change Set.range (fun x : ↥(U ⊓ V) ↦ (x.1 : X)) =
    Set.range (fun x : preimageOpen (X.ofRestrict V.isOpenEmbedding) U ↦ (x.1.1 : X))
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨⟨y.1, y.2.2⟩, y.2.1⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1.1, y.2, y.1.2⟩, rfl⟩

/-- The specified open-immersion lift from the actual intersection to the
inverse-image open. Both directions are open-immersion lifts, not chosen objects. -/
def intersectionPreimageIso (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    X.restrict (U ⊓ V).isOpenEmbedding ≅
      (X.restrict V.isOpenEmbedding).restrict
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U).isOpenEmbedding :=
  SheafedSpace.isoMk (PresheafedSpace.IsOpenImmersion.isoOfRangeEq
    (X.ofRestrict (U ⊓ V).isOpenEmbedding).hom
    (((X.restrict V.isOpenEmbedding).ofRestrict
      (preimageOpen (X.ofRestrict V.isOpenEmbedding) U).isOpenEmbedding).hom ≫
        (X.ofRestrict V.isOpenEmbedding).hom)
    (intersectionPreimage_range X U V))

/-- The comparison lies over the original ambient open immersion. -/
@[reassoc]
theorem intersectionPreimageIso_fac (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    (intersectionPreimageIso X U V).hom ≫
        (X.restrict V.isOpenEmbedding).ofRestrict
          (preimageOpen (X.ofRestrict V.isOpenEmbedding) U).isOpenEmbedding ≫
        X.ofRestrict V.isOpenEmbedding = X.ofRestrict (U ⊓ V).isOpenEmbedding := by
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_fac _ _
    (le_of_eq (intersectionPreimage_range X U V))

/-- The `V` leg is exactly the existing inclusion of nested opens. -/
@[reassoc]
theorem intersectionPreimageIso_to_right (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    (intersectionPreimageIso X U V).hom ≫
        (X.restrict V.isOpenEmbedding).ofRestrict
          (preimageOpen (X.ofRestrict V.isOpenEmbedding) U).isOpenEmbedding =
      restrictedMorphismBetweenOpens X (inf_le_right : U ⊓ V ≤ V) := by
  apply (cancel_mono (X.ofRestrict V.isOpenEmbedding)).mp
  rw [Category.assoc, intersectionPreimageIso_fac, restrictedMorphismBetweenOpens_fac]

/-- The `U` leg is the original restricted morphism in the base-change square. -/
@[reassoc]
theorem intersectionPreimageIso_to_left (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    (intersectionPreimageIso X U V).hom ≫
        restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U =
      restrictedMorphismBetweenOpens X (inf_le_left : U ⊓ V ≤ U) := by
  apply (cancel_mono (X.ofRestrict U.isOpenEmbedding)).mp
  rw [Category.assoc, restrictedMorphismToOpen_fac,
    intersectionPreimageIso_fac, restrictedMorphismBetweenOpens_fac]

/-- Pullback along a specified space isomorphism, with inverse pullback along
its displayed inverse and the ordinary pullback compositors as the two laws. -/
def isoPullbackEquivalence {A B : RingedSpace.{u}} (e : A ≅ B) :
    B.Modules ≌ A.Modules :=
  CategoryTheory.Equivalence.mk (RingedSpace.Hom.pullback e.hom) (RingedSpace.Hom.pullback e.inv)
    ((RingedSpace.Hom.pullbackIdIso B).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.inv_hom_id.symm) ≪≫
        RingedSpace.Hom.pullbackCompIso e.inv e.hom)
    ((RingedSpace.Hom.pullbackCompIso e.hom e.inv).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.hom_inv_id) ≪≫
        RingedSpace.Hom.pullbackIdIso A)

/-- The specified pullback is exact because the displayed inverse makes it
an equivalence; this does not select an adjoint from an existence statement. -/
def isoPullbackExact {A B : RingedSpace.{u}} (e : A ≅ B) :
    B.Modules ⥤ₑ A.Modules := by
  let a := (isoPullbackEquivalence e).symm.toAdjunction
  haveI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0}
      (RingedSpace.Hom.pullback e.hom) := a.rightAdjoint_preservesLimits
  refine ⟨RingedSpace.Hom.pullback e.hom, ?_⟩
  constructor
  · change CategoryTheory.Limits.PreservesFiniteLimits (RingedSpace.Hom.pullback e.hom)
    exact CategoryTheory.Limits.PreservesLimitsOfSize.preservesFiniteLimits _
  · change CategoryTheory.Limits.PreservesFiniteColimits (RingedSpace.Hom.pullback e.hom)
    infer_instance

/-- Transport the two explicit inverse pullbacks to derived categories using
the native exact-functor identity and composition comparisons. -/
def isoPullbackDerivedEquivalence {A B : RingedSpace.{u}} (e : A ≅ B) :
    ModuleDerived B ≌ ModuleDerived A :=
  let F := isoPullbackExact e
  let G := isoPullbackExact e.symm
  let η : ExactFunctor.id B.Modules ≅ F.comp G :=
    ObjectProperty.isoMk _ (isoPullbackEquivalence e).unitIso
  let ε : G.comp F ≅ ExactFunctor.id A.Modules :=
    ObjectProperty.isoMk _ (isoPullbackEquivalence e).counitIso
  CategoryTheory.Equivalence.mk F.mapDerivedCategory G.mapDerivedCategory
    ((ExactFunctor.MapDerivedCategory.idFunctorIso B.Modules).symm ≪≫
      ExactFunctor.MapDerivedCategory.mapIso η ≪≫
        ExactFunctor.MapDerivedCategory.compFunctorIso F G)
    ((ExactFunctor.MapDerivedCategory.compFunctorIso G F).symm ≪≫
      ExactFunctor.MapDerivedCategory.mapIso ε ≪≫
        ExactFunctor.MapDerivedCategory.idFunctorIso A.Modules)

/-- Derived transport along the specified isomorphism of intersection models.
The inverse is induced by the displayed inverse open-immersion lift. -/
def intersectionPreimageDerivedEquivalence (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    moduleDerivedOnOpen (X.restrict V.isOpenEmbedding)
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U) ≌
      moduleDerivedOnOpen X (U ⊓ V) :=
  isoPullbackDerivedEquivalence (intersectionPreimageIso X U V)

/-- Restriction through the preimage open, transported along the actual space
isomorphism, is the existing `derivedBetween` on the actual intersection. -/
def intersectionPreimageRestrictionIso (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    moduleRestrictionToOpenDerived (X.restrict V.isOpenEmbedding)
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U) ⋙
        (intersectionPreimageDerivedEquivalence X U V).functor ≅
      OpenSubspace.Restriction.derivedBetween X (inf_le_right : U ⊓ V ≤ V) :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
    (OpenSubspace.Restriction.exact (X.restrict V.isOpenEmbedding)
      (preimageOpen (X.ofRestrict V.isOpenEmbedding) U))
    (isoPullbackExact (intersectionPreimageIso X U V))).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso (ObjectProperty.isoMk _
      ((RingedSpace.Hom.pullbackCompIso (intersectionPreimageIso X U V).hom
        ((X.restrict V.isOpenEmbedding).ofRestrict
          (preimageOpen (X.ofRestrict V.isOpenEmbedding) U).isOpenEmbedding)).symm ≪≫
        eqToIso (congrArg RingedSpace.Hom.pullback
          (intersectionPreimageIso_to_right X U V))))

/-- The same fixed comparison in the preimage-open category, before pushing
forward along the restricted morphism of the base-change square. -/
def intersectionPreimageRestrictionObjIso (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (B : moduleDerivedOnOpen X V) :
    (moduleRestrictionToOpenDerived (X.restrict V.isOpenEmbedding)
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).obj B ≅
      (intersectionPreimageDerivedEquivalence X U V).inverse.obj
        ((OpenSubspace.Restriction.derivedBetween X inf_le_right).obj B) :=
  (intersectionPreimageDerivedEquivalence X U V).unitIso.app _ ≪≫
    (intersectionPreimageDerivedEquivalence X U V).inverse.mapIso
      ((intersectionPreimageRestrictionIso X U V).app B)

/-- The preimage-open comparison is composed with the existing ambient
restriction compositor, so that its normalization is fixed by `derivedCompIso`. -/
def intersectionPreimageCompIso (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    (moduleRestrictionToOpenDerived X V ⋙
      moduleRestrictionToOpenDerived (X.restrict V.isOpenEmbedding)
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)) ⋙
        (intersectionPreimageDerivedEquivalence X U V).functor ≅
      moduleRestrictionToOpenDerived X (U ⊓ V) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (moduleRestrictionToOpenDerived X V)
      (intersectionPreimageRestrictionIso X U V) ≪≫
    OpenSubspace.Restriction.derivedCompIso X inf_le_right

/-- Identify direct image from the actual intersection with the iterated
direct image from its preimage-open model, using the specified adjunctions. -/
def intersectionPreimagePushforwardIso (X : RingedSpace.{u}) (U V : Opens X.carrier) :
    modulePushforwardFromOpenDerived (U ⊓ V) ≅
      ((intersectionPreimageDerivedEquivalence X U V).inverse ⋙
        modulePushforwardFromOpenDerived
          (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)) ⋙
        modulePushforwardFromOpenDerived V :=
  Adjunction.rightAdjointIsoOfLeftIso (intersectionPreimageCompIso X U V).symm
    (OpenSubspace.Pushforward.derivedAdjunction X (U ⊓ V))
    (((OpenSubspace.Pushforward.derivedAdjunction X V).comp
      (OpenSubspace.Pushforward.derivedAdjunction (X.restrict V.isOpenEmbedding)
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U))).comp
      (intersectionPreimageDerivedEquivalence X U V).toAdjunction)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The open-owner base-change comparison retains the actual forward
augmentation, with no change of the mate's normalization. -/
theorem derivedOpenBaseChangeIso_augmentation (X : RingedSpace.{u})
    (U V : Opens X.carrier) (B : CochainComplex (openSubspaceModuleCategory X V) ℤ) :
    (moduleRestrictionToOpenDerived X U).map
        (OpenSubspace.Pushforward.forwardAugmentation X V B) ≫
        (derivedOpenBaseChangeIso V U).hom.app (DerivedCategory.Q.obj B) ≫
        (moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).map
            (moduleRestrictionToOpenDerivedFactors (X.restrict V.isOpenEmbedding)
              (preimageOpen (X.ofRestrict V.isOpenEmbedding) U) B).hom =
      (moduleRestrictionToOpenDerivedFactors X U
        (((modulePushforwardFromOpen V).mapHomologicalComplex (up ℤ)).obj B)).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (canonicalComparison (X.ofRestrict V.isOpenEmbedding) U) (up ℤ)).app B) ≫
        (moduleDerivedPushforward.unit
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).app
            ((moduleRestrictionComplexToOpen (X.restrict V.isOpenEmbedding)
              (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).obj B) := by
  have hp := DerivedAdjunction.pushforwardModelIso_unit_app
    (X.ofRestrict V.isOpenEmbedding) B
  change OpenSubspace.Pushforward.forwardAugmentation X V B ≫
    (OpenSubspace.Pushforward.derivedPushforwardIso X V).hom.app
      (DerivedCategory.Q.obj B) = _ at hp
  rw [derivedOpenBaseChangeIso_hom]
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, ← Category.assoc]
  rw [← Functor.map_comp, hp]
  simpa only [Category.assoc] using
    derivedCanonicalComparison_augmentation (X.ofRestrict V.isOpenEmbedding) U B

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The same fixed open-owner comparison transports the actual open unit.
This is the unit rule for the two opens, with exact restriction compared to
total pullback by its designated comparison. -/
theorem derivedOpenBaseChangeIso_unit (X : RingedSpace.{u})
    (U V : Opens X.carrier) (E : ModuleDerived X) :
    (moduleRestrictionToOpenDerived X U).map
        ((OpenSubspace.Pushforward.derivedAdjunction X V).unit.app E) ≫
        (derivedOpenBaseChangeIso V U).hom.app
          ((moduleRestrictionToOpenDerived X V).obj E) ≫
        (moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).map
            ((moduleRestrictionToOpenDerived (X.restrict V.isOpenEmbedding)
              (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).map
                ((OpenSubspace.Restriction.derivedPullbackComparison X V).app E)) =
      (moduleDerivedAdjunction
        (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).unit.app
          ((moduleRestrictionToOpenDerived X U).obj E) ≫
        (moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).map
            ((derivedPullbackSquare (X.ofRestrict V.isOpenEmbedding) U).app E) := by
  have hn := (derivedCanonicalComparison (X.ofRestrict V.isOpenEmbedding) U).naturality
    ((OpenSubspace.Restriction.derivedPullbackComparison X V).app E)
  have hu := congr_app (OpenSubspace.Pushforward.derivedAdjunction_unit_compatibility X V) E
  dsimp only [Functor.comp_map] at hn
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hu
  rw [derivedOpenBaseChangeIso_hom]
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.assoc]
  rw [← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  rw [Category.assoc, hu]
  exact derivedOpenCanonicalComparison_unit X V U E

end AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange
