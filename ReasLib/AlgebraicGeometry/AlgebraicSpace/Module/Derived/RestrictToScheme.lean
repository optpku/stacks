module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Grothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure

/-! # Right-derived restriction to a represented scheme

Restriction is the direct image from the étale ringed topos to the Zariski ringed topos.
It is computed on an actual unbounded K-injective replacement in the original module universe.
The functor is restricted to complexes with quasi-coherent cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}}

/-- Restriction followed by the actual identity-on-data ringed-space presentation is additive. -/
instance instAdditive_restrictToScheme_toRingedSpace (U : Over S) :
    (Modules.restrictToScheme U ⋙ Scheme.Modules.toRingedSpace U.left).Additive := sorry

namespace SchemeRestriction

/-- Additivity uses the same actual composite functor under its local canonical spelling. -/
instance ordinary_additive (U : Over S) : (ordinary U).Additive :=
  instAdditive_restrictToScheme_toRingedSpace U

/-- The inverse image is additive through its actual module adjunction. -/
instance epsilonStar_additive (U : Over S) : (epsilonStar U).Additive := sorry

/-- Étale-to-Zariski inverse image is exact. This topology-change morphism is flat. -/
instance epsilonStar_preservesFiniteLimits (U : Over S) :
    PreservesFiniteLimits (epsilonStar U) := sorry

/-- The specified inverse image is a left adjoint and preserves finite colimits. -/
instance epsilonStar_preservesFiniteColimits (U : Over S) :
    PreservesFiniteColimits (epsilonStar U) :=
  @PreservesColimits.preservesFiniteColimits _ _ _ _ (epsilonStar U)
    ((adjunction U).leftAdjoint_preservesColimits)

/-- The finite-free comparison is the coproduct comparison of the actual inverse image
and its specified coefficient map; it keeps the original basis type and universe. -/
def epsilonStarFreeIso (U : Over S) (I : Type u) [Finite I] :
    (epsilonStar U).obj
        (SheafOfModules.free (R := U.left.toRingedSpace.ringCatSheaf) I) ≅
      SheafOfModules.free (R := structureSheaf (ofOver U)) I :=
  (SheafOfModules.mapFreeIso (epsilonStar U) I (epsilonStarUnitIso U).symm).symm

/-- Each basis inclusion is carried to the same basis inclusion, through the specified
coefficient comparison. -/
@[reassoc (attr := simp)]
theorem epsilonStarFreeIso_ι (U : Over S) (I : Type u) [Finite I] (i : I) :
    (epsilonStar U).map (SheafOfModules.ιFree i) ≫ (epsilonStarFreeIso U I).hom =
      epsilonStarUnitHom U ≫ SheafOfModules.ιFree i :=
  SheafOfModules.map_ιFree_mapFreeIso_inv (epsilonStar U) I (epsilonStarUnitIso U).symm i

@[simp]
theorem epsilonStarFreeIso_ι_eq (U : Over S) (I : Type u) [Finite I] (i : I) :
    (epsilonStar U).map (SheafOfModules.ιFree i) ≫ (epsilonStarFreeIso U I).hom =
      epsilonStarUnitHom U ≫ SheafOfModules.ιFree i :=
  epsilonStarFreeIso_ι U I i

/- The topology-change inverse image is the actual extension functor, so finite-free
retracts are transported along its canonical coefficient comparison. -/
theorem epsilonStar_finiteFreeRetract (U : Over S)
    (M : U.left.toRingedSpace.Modules)
    (hM : SheafOfModules.finiteFreeRetractModuleProperty U.left.toRingedSpace.ringCatSheaf M) :
    SheafOfModules.finiteFreeRetractModuleProperty (structureSheaf (ofOver U))
      ((epsilonStar U).obj M) := by
  obtain ⟨I, hI, ⟨r⟩⟩ := (SheafOfModules.finiteFreeRetractModuleProperty_iff M).mp hM
  letI := hI
  exact SheafOfModules.finiteFreeRetractModuleProperty_of_retract_free
    ((r.map (epsilonStar U)).trans (Retract.ofIso (epsilonStarFreeIso U I)))

/- The same comparison transports bounded termwise finite-free models. -/
theorem epsilonStar_isStrictlyPerfect (U : Over S)
    (E : CochainComplex U.left.toRingedSpace.Modules ℤ)
    (hE : SheafOfModules.CochainComplex.IsStrictlyPerfect E) :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) := by
  obtain ⟨a, b, ha, hb⟩ := hE.bounded
  letI := ha
  letI := hb
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
  · exact ⟨a, b, inferInstance, inferInstance⟩
  · intro i
    exact epsilonStar_finiteFreeRetract U (E.X i) (hE.term_retractClosure i)

/-- A strictly perfect Zariski complex gives a strictly perfect model on every literal
slice of its actual topology-change inverse image. -/
theorem epsilonStar_isStrictlyPerfect_restriction (U : Over S)
    (W : smallEtaleSite (ofOver U)) (E : CochainComplex U.left.toRingedSpace.Modules ℤ)
    (hE : SheafOfModules.CochainComplex.IsStrictlyPerfect E) :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (((SheafOfModules.Localization.restriction (structureSheaf (ofOver U)) W).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) :=
  AlgebraicSpace.CochainComplex.isStrictlyPerfect_restriction W _
    (epsilonStar_isStrictlyPerfect U E hE)

/-- Exact topology change carries any cochain quasi-isomorphism to a quasi-isomorphism;
no termwise quasi-coherence of a replacement is required. -/
theorem epsilonStar_quasiIso (U : Over S)
    {A B : CochainComplex U.left.toRingedSpace.Modules ℤ} (f : A ⟶ B) [QuasiIso f] :
    QuasiIso (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  infer_instance

/-- Exact inverse image descends by the native exact-functor localization construction. -/
def epsilonStarDerived (U : Over S) :
    RingedSpace.ModuleDerived U.left.toRingedSpace ⥤ ModuleDerived (ofOver U) :=
  (epsilonStar U).mapDerivedCategory

/-- Exact topology change preserves perfectness for arbitrary ambient derived objects,
including those specified by Zariski local strictly perfect models. -/
theorem epsilonStarDerived_perfect_forward (U : Over S)
    (A : RingedSpace.ModuleDerived U.left.toRingedSpace)
    (hA : RingedSpace.ModuleDerived.IsPerfect A) :
    AlgebraicSpace.ModuleDerived.IsPerfect ((epsilonStarDerived U).obj A) := sorry

/-- Perfectness of the topology-change inverse image descends to Zariski perfectness;
no quasi-coherence hypothesis on the input or on the terms of a model is required. -/
theorem epsilonStarDerived_perfect_reflect (U : Over S)
    (A : RingedSpace.ModuleDerived U.left.toRingedSpace)
    (hA : AlgebraicSpace.ModuleDerived.IsPerfect ((epsilonStarDerived U).obj A)) :
    RingedSpace.ModuleDerived.IsPerfect A := sorry

/-- The étale-to-Zariski topology change detects perfectness on the entire derived category. -/
theorem epsilonStarDerived_isPerfect_iff (U : Over S)
    (A : RingedSpace.ModuleDerived U.left.toRingedSpace) :
    AlgebraicSpace.ModuleDerived.IsPerfect ((epsilonStarDerived U).obj A) ↔
      RingedSpace.ModuleDerived.IsPerfect A :=
  ⟨epsilonStarDerived_perfect_reflect U A, epsilonStarDerived_perfect_forward U A⟩

/-- The actual unbounded right-derived restriction uses the shared K-injective model factory. -/
def derived (U : Over S) :
    ModuleDerived (ofOver U) ⥤ RingedSpace.ModuleDerived U.left.toRingedSpace :=
  Functor.KInjectiveModel.derived.{u} (ordinary U)

/-- The unit cochain map first uses the actual inverse-image/direct-image unit, then applies
ordinary direct image to the specified K-injective augmentation of the inverse image. -/
def unitOnCochains (U : Over S) (A : CochainComplex U.left.toRingedSpace.Modules ℤ) :
    A ⟶ ((ordinary U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.KInjectiveResolution.Construction.replacement.{u} (ofOver U).Modules).obj
        (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A)) :=
  (Functor.mapHomologicalComplexIdIso U.left.toRingedSpace.Modules
      (ComplexShape.up ℤ)).inv.app A ≫
    (NatTrans.mapHomologicalComplex (adjunction U).unit (ComplexShape.up ℤ)).app A ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (epsilonStar U ⋙ ordinary U))
      (ComplexShape.up ℤ)).inv.app A ≫
    ((ordinary U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
        (ofOver U).Modules).app
          (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A))

/-- The adjunction unit is a quasi-isomorphism for complexes with quasi-coherent cohomology. -/
theorem unitOnCochains_quasiIso (U : Over S)
    (A : CochainComplex U.left.toRingedSpace.Modules ℤ)
    (hA : Scheme.derivedQuasiCoherentModuleProperty U.left (DerivedCategory.Q.obj A)) :
    QuasiIso (unitOnCochains U A) := sorry

/-- The counit cochain map is the actual underived counit on the specified K-injective model. -/
def counitOnCochains (U : Over S) (E : CochainComplex (ofOver U).Modules ℤ) :
    ((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((ordinary U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
          (ofOver U).Modules).obj E)) ⟶
      (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
        (ofOver U).Modules).obj E :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (ordinary U ⋙ epsilonStar U))
      (ComplexShape.up ℤ)).hom.app
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
          (ofOver U).Modules).obj E) ≫
    (NatTrans.mapHomologicalComplex (adjunction U).counit (ComplexShape.up ℤ)).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
        (ofOver U).Modules).obj E) ≫
    (Functor.mapHomologicalComplexIdIso (ofOver U).Modules (ComplexShape.up ℤ)).hom.app
      ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
        (ofOver U).Modules).obj E)

/-- On a complex with quasi-coherent cohomology, the actual model counit induces the original
quasi-coherent sheaves on cohomology. -/
theorem counitOnCochains_quasiIso (U : Over S) (E : CochainComplex (ofOver U).Modules ℤ)
    (hE : derivedQuasiCoherentModuleProperty (ofOver U) (DerivedCategory.Q.obj E)) :
    QuasiIso (counitOnCochains U E) := sorry

/-- The unit isomorphism localizes the displayed cochain unit; its reverse is the formal
quasi-isomorphism inverse, followed by the native model and exact-functor comparisons. -/
def unitOnInput (U : Over S) (A : CochainComplex U.left.toRingedSpace.Modules ℤ)
    (hA : Scheme.derivedQuasiCoherentModuleProperty U.left (DerivedCategory.Q.obj A)) :
    DerivedCategory.Q.obj A ≅
      (epsilonStarDerived U ⋙ derived U).obj (DerivedCategory.Q.obj A) :=
  Localization.isoOfHom (DerivedCategory.Q (C := U.left.toRingedSpace.Modules))
      (HomologicalComplex.quasiIso U.left.toRingedSpace.Modules (ComplexShape.up ℤ))
      (unitOnCochains U A) (unitOnCochains_quasiIso U A hA) ≪≫
    ((Functor.KInjectiveModel.fac (ordinary U)).app
      (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A)).symm ≪≫
    (derived U).mapIso ((epsilonStar U).mapDerivedCategoryFactors.app A).symm

/-- The counit isomorphism uses the actual underived counit at the K-injective model and
reverses the specified original-input augmentation. -/
def counitOnInput (U : Over S) (E : CochainComplex (ofOver U).Modules ℤ)
    (hE : derivedQuasiCoherentModuleProperty (ofOver U) (DerivedCategory.Q.obj E)) :
    (derived U ⋙ epsilonStarDerived U).obj (DerivedCategory.Q.obj E) ≅
      DerivedCategory.Q.obj E :=
  (epsilonStarDerived U).mapIso ((Functor.KInjectiveModel.fac (ordinary U)).app E) ≪≫
    (epsilonStar U).mapDerivedCategoryFactors.app
      (((ordinary U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
          (ofOver U).Modules).obj E)) ≪≫
    Localization.isoOfHom (DerivedCategory.Q (C := (ofOver U).Modules))
      (HomologicalComplex.quasiIso (ofOver U).Modules (ComplexShape.up ℤ))
      (counitOnCochains U E) (counitOnCochains_quasiIso U E hE) ≪≫
    (Functor.KInjectiveModel.inputAugmentationIso E).symm

/-- Exact inverse image preserves quasi-coherent cohomology. -/
theorem epsilonStarDerived_mapsTo (U : Over S) :
    Scheme.derivedQuasiCoherentModuleProperty U.left ≤
      (derivedQuasiCoherentModuleProperty (ofOver U)).inverseImage (epsilonStarDerived U) := sorry

/-- Derived direct image along the étale-to-Zariski morphism preserves quasi-coherent cohomology. -/
theorem derived_mapsTo (U : Over S) :
    derivedQuasiCoherentModuleProperty (ofOver U) ≤
      (Scheme.derivedQuasiCoherentModuleProperty U.left).inverseImage (derived U) := sorry

end SchemeRestriction

/-- Right-derived restriction from the small étale site to the Zariski site on
complexes with quasi-coherent cohomology. -/
def spaceToSchemeDerived (U : Over S) : DerivedQCoh (ofOver U) ⥤ Scheme.DerivedQCoh U.left :=
  ObjectProperty.FullSubcategory.restrict (SchemeRestriction.derived U)
    (SchemeRestriction.derived_mapsTo U)

/-- Forgetting quasi-coherence retains the actual unbounded right-derived direct image. -/
def spaceToSchemeDerivedInclusionIso (U : Over S) :
    spaceToSchemeDerived U ⋙ Scheme.DerivedQCoh.inclusion U.left ≅
      inclusion (ofOver U) ⋙ SchemeRestriction.derived U :=
  ObjectProperty.FullSubcategory.restrict.compιIso (SchemeRestriction.derived U)
    (SchemeRestriction.derived_mapsTo U)

/-- Exact inverse image from the Zariski site to the small étale site on complexes
with quasi-coherent cohomology. -/
def schemeToSpaceDerived (U : Over S) : Scheme.DerivedQCoh U.left ⥤ DerivedQCoh (ofOver U) :=
  ObjectProperty.FullSubcategory.restrict (SchemeRestriction.epsilonStarDerived U)
    (SchemeRestriction.epsilonStarDerived_mapsTo U)

/-- The specified inverse image preserves and reflects intrinsic perfectness on
quasi-coherent derived objects, by the ambient topology-change criterion. -/
theorem schemeToSpaceDerived_isPerfect_iff (U : Over S) (A : Scheme.DerivedQCoh U.left) :
    AlgebraicSpace.ModuleDerived.IsPerfect ((schemeToSpaceDerived U).obj A).obj ↔
      RingedSpace.ModuleDerived.IsPerfect A.obj :=
  SchemeRestriction.epsilonStarDerived_isPerfect_iff U A.obj

/-- The unit on a derived quasi-coherent object transports only through the native derived
localization's specified cochain representative. -/
def schemeRestrictionUnitComponent (U : Over S) (A : Scheme.DerivedQCoh U.left) :
    A ≅ (schemeToSpaceDerived U ⋙ spaceToSchemeDerived U).obj A :=
  ObjectProperty.isoMk _
    ((DerivedCategory.Q.objObjPreimageIso A.obj).symm ≪≫
      SchemeRestriction.unitOnInput U (DerivedCategory.Q.objPreimage A.obj)
        ((Scheme.derivedQuasiCoherentModuleProperty U.left).prop_of_iso
          (DerivedCategory.Q.objObjPreimageIso A.obj).symm A.property) ≪≫
      (SchemeRestriction.epsilonStarDerived U ⋙ SchemeRestriction.derived U).mapIso
        (DerivedCategory.Q.objObjPreimageIso A.obj))

/-- The actual localized unit is natural, independently of the localization's representatives. -/
theorem schemeRestrictionUnitComponent_naturality (U : Over S)
    {A B : Scheme.DerivedQCoh U.left} (a : A ⟶ B) :
    a ≫ (schemeRestrictionUnitComponent U B).hom =
      (schemeRestrictionUnitComponent U A).hom ≫
        (schemeToSpaceDerived U ⋙ spaceToSchemeDerived U).map a := sorry

/-- The counit transports the actual model counit and augmentation through the native derived
localization's cochain representative. -/
def schemeRestrictionCounitComponent (U : Over S) (E : DerivedQCoh (ofOver U)) :
    (spaceToSchemeDerived U ⋙ schemeToSpaceDerived U).obj E ≅ E :=
  ObjectProperty.isoMk _
    ((SchemeRestriction.derived U ⋙ SchemeRestriction.epsilonStarDerived U).mapIso
        (DerivedCategory.Q.objObjPreimageIso E.obj).symm ≪≫
      SchemeRestriction.counitOnInput U (DerivedCategory.Q.objPreimage E.obj)
        ((derivedQuasiCoherentModuleProperty (ofOver U)).prop_of_iso
          (DerivedCategory.Q.objObjPreimageIso E.obj).symm E.property) ≪≫
      DerivedCategory.Q.objObjPreimageIso E.obj)

/-- The specified right-derived restriction preserves and reflects perfectness, by
ambient topology change and the underlying isomorphism of its specified counit. -/
theorem spaceToSchemeDerived_isPerfect_iff (U : Over S) (E : DerivedQCoh (ofOver U)) :
    RingedSpace.ModuleDerived.IsPerfect ((spaceToSchemeDerived U).obj E).obj ↔
      AlgebraicSpace.ModuleDerived.IsPerfect E.obj := by
  have hε := SchemeRestriction.epsilonStarDerived_isPerfect_iff U
    ((spaceToSchemeDerived U).obj E).obj
  have hc := AlgebraicSpace.ModuleDerived.isPerfect_iff_of_iso
    ((inclusion (ofOver U)).mapIso (schemeRestrictionCounitComponent U E))
  exact hε.symm.trans hc

/-- The actual localized counit is natural on the full derived quasi-coherent category. -/
theorem schemeRestrictionCounitComponent_naturality (U : Over S)
    {E F : DerivedQCoh (ofOver U)} (a : E ⟶ F) :
    (spaceToSchemeDerived U ⋙ schemeToSpaceDerived U).map a ≫
        (schemeRestrictionCounitComponent U F).hom =
      (schemeRestrictionCounitComponent U E).hom ≫ a := sorry

/-- Exact inverse image and the constructed right-derived restriction are inverse equivalences.
Both directions and the unit/counit maps are the displayed native cochain-localization data. -/
def schemeRestrictionEquivalence (U : Over S) :
    Scheme.DerivedQCoh U.left ≌ DerivedQCoh (ofOver U) where
  functor := schemeToSpaceDerived U
  inverse := spaceToSchemeDerived U
  unitIso := NatIso.ofComponents (schemeRestrictionUnitComponent U)
    (fun a ↦ schemeRestrictionUnitComponent_naturality U a)
  counitIso := NatIso.ofComponents (schemeRestrictionCounitComponent U)
    (fun a ↦ schemeRestrictionCounitComponent_naturality U a)
  functor_unitIso_comp := sorry

/-- The specified topology-change functor reflects isomorphisms of quasi-coherent
derived objects, through its already constructed unit and counit. -/
theorem schemeToSpaceDerived_isIso_iff (U : Over S)
    {A B : Scheme.DerivedQCoh U.left} (f : A ⟶ B) :
    IsIso ((schemeToSpaceDerived U).map f) ↔ IsIso f := by
  letI : (schemeToSpaceDerived U).IsEquivalence :=
    (schemeRestrictionEquivalence U).isEquivalence_functor
  exact ⟨fun _ ↦ isIso_of_reflects_iso f (schemeToSpaceDerived U), fun _ ↦ by infer_instance⟩

namespace SchemeRestriction

/-- Exact topology change reflects isomorphisms between ambient derived objects with
quasi-coherent cohomology. The hypotheses concern cohomology, not the terms of a model. -/
theorem epsilonStarDerived_isIso_iff (U : Over S)
    {A B : RingedSpace.ModuleDerived U.left.toRingedSpace} (f : A ⟶ B)
    (hA : Scheme.derivedQuasiCoherentModuleProperty U.left A)
    (hB : Scheme.derivedQuasiCoherentModuleProperty U.left B) :
    IsIso ((epsilonStarDerived U).map f) ↔ IsIso f := by
  let f' : (⟨A, hA⟩ : Scheme.DerivedQCoh U.left) ⟶ ⟨B, hB⟩ :=
    ObjectProperty.homMk f
  constructor
  · intro h
    haveI : IsIso ((schemeToSpaceDerived U).map f') :=
      (ObjectProperty.isIso_hom_iff ((schemeToSpaceDerived U).map f')).mp h
    haveI : IsIso f' := (schemeToSpaceDerived_isIso_iff U f').mp inferInstance
    exact (ObjectProperty.isIso_hom_iff f').mpr inferInstance
  · intro h
    letI := h
    infer_instance

/-- For a given morphism of complexes with quasi-coherent cohomology, the actual
inverse image both preserves and reflects the quasi-isomorphism property. -/
theorem epsilonStar_quasiIso_iff (U : Over S)
    {A B : CochainComplex U.left.toRingedSpace.Modules ℤ} (f : A ⟶ B)
    (hA : Scheme.derivedQuasiCoherentModuleProperty U.left (DerivedCategory.Q.obj A))
    (hB : Scheme.derivedQuasiCoherentModuleProperty U.left (DerivedCategory.Q.obj B)) :
    QuasiIso (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).map f) ↔
      QuasiIso f := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,
    ← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (NatIso.isIso_map_iff (epsilonStar U).mapDerivedCategoryFactors f).symm.trans
    (epsilonStarDerived_isIso_iff U (DerivedCategory.Q.map f) hA hB)

end SchemeRestriction

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
