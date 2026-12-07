module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.SmallCarrierUniverseLift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.SmallInjectiveResolution
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.HigherDirectImage.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank

/-!
# Higher direct images of associated modules on small sites

This module compares small-site higher direct images of associated modules with
the associated modules of scheme-theoretic higher direct images.
-/

@[expose] public section

open CategoryTheory SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

open HigherDirectImageComparison

/-- The canonical higher-direct-image comparison: first commute exact ε_S*
with Hⁱ, then take Hⁱ of B2's specified derived base-change mate.
No qcqs hypothesis is needed to construct this morphism. -/
def higherDirectImageComparison (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    comparisonSource σ f ⟨F, inferInstance⟩ i ⟶
      comparisonTarget σ f ⟨F, inferInstance⟩ i :=
  (epsilonCohomologyIso σ S
    ((smallDerivedPushforward .zariski f).obj
      (singleModule .zariski T (associated .zariski T ⟨F, inferInstance⟩))) i).hom ≫
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ S)) (i : ℤ)).map
        ((derivedMate σ f).app
          (singleModule .zariski T (associated .zariski T ⟨F, inferInstance⟩)))

/-- Naturality of the fixed higher comparison for every quasi-coherent
module morphism; no qcqs assumption is needed for the comparison map. -/
theorem higherDirectImageComparison_naturality (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) {F G : Scheme.QCoh T} (a : F ⟶ G) (i : ℕ) :
    (epsilon σ S).modulePullback.map
      ((DerivedCategory.homologyFunctor _ (i : ℤ)).map
        ((smallDerivedPushforward .zariski f).map
          ((DerivedCategory.singleFunctor _ 0).map (associatedMap .zariski T a)))) ≫
      higherDirectImageComparison σ f G.obj i =
    higherDirectImageComparison σ f F.obj i ≫
      (DerivedCategory.homologyFunctor _ (i : ℤ)).map
        ((smallDerivedPushforward σ f).map
          ((epsilonDerivedPullback σ T).map
            ((DerivedCategory.singleFunctor _ 0).map (associatedMap .zariski T a)))) := by
  let b := (DerivedCategory.singleFunctor _ 0).map (associatedMap .zariski T a)
  let H := DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ S)) (i : ℤ)
  dsimp only [higherDirectImageComparison]
  erw [← Category.assoc, epsilonCohomologyIso_naturality]
  change (epsilonCohomologyIso σ S _ i).hom ≫
      H.map ((epsilonDerivedPullback σ S).map ((smallDerivedPushforward .zariski f).map b)) ≫
        H.map ((derivedMate σ f).app _) =
    ((epsilonCohomologyIso σ S _ i).hom ≫ H.map ((derivedMate σ f).app _)) ≫
      H.map ((smallDerivedPushforward σ f).map ((epsilonDerivedPullback σ T).map b))
  simp only [Category.assoc, ← H.map_comp]
  have h := (derivedMate σ f).naturality b
  dsimp only [Functor.comp_map] at h
  erw [← h]
  rfl

/-- 071N: for qcqs f and quasi-coherent F the specified canonical comparison
is invertible, for either small standard topology. -/
theorem higherDirectImageComparison_isIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIso (higherDirectImageComparison σ f F i) := sorry

/-- The zero-degree comparison in B1's associated-module coordinates.
Every coordinate change is a specified adjunction or single-complex map;
the last inverse is the unique inverse of `pushforwardZeroComparison`. -/
def higherDirectImageComparisonZeroOnAssociated (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) :
    associated σ S ((Scheme.QCoh.pushforward f).obj F) ⟶
      (smallMap σ f).modulePushforward.obj (associated σ T F) := by
  letI := pushforwardZeroComparison_isIso σ f (associated σ T F)
  exact (associatedPullbackIso σ S ((Scheme.QCoh.pushforward f).obj F)).inv ≫
    (epsilon σ S).modulePullback.map
      (b1Comparison .zariski f F ≫
        pushforwardZeroComparison .zariski f (associated .zariski T F)) ≫
      higherDirectImageComparison σ f F.obj 0 ≫
        (DerivedCategory.homologyFunctor
          (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ S)) (0 : ℤ)).map
            ((smallDerivedPushforward σ f).map
              (epsilonSingleAssociatedComparison σ T F)) ≫
          inv (pushforwardZeroComparison σ f (associated σ T F))

/-- H⁰ of the canonical higher comparison is exactly B1's specified map,
after the displayed canonical coordinate changes. -/
theorem higherDirectImageComparison_zero_eq_b1Comparison (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) :
    higherDirectImageComparisonZeroOnAssociated σ f F = b1Comparison σ f F := sorry

/-- The specified higher comparison in supplied injective-resolution
coordinates. Its middle arrow is the actual `higherDirectImageComparison`. -/
def higherDirectImageComparisonOnResolutions (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F))
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :=
  (comparisonSourceResolutionIso σ f F I i).hom ≫
    higherDirectImageComparison σ f F.obj i ≫
    (comparisonTargetResolutionIso σ f F J i).hom

/-- The coordinate computation formula exposes all three specified maps. -/
@[simp] theorem higherDirectImageComparisonOnResolutions_eq (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F))
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    higherDirectImageComparisonOnResolutions σ f F I J i =
      (comparisonSourceResolutionIso σ f F I i).hom ≫
        higherDirectImageComparison σ f F.obj i ≫
        (comparisonTargetResolutionIso σ f F J i).hom := rfl

/-- The canonical comparison remains invertible in these resolution coordinates. -/
theorem higherDirectImageComparisonOnResolutions_isIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F))
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    IsIso (higherDirectImageComparisonOnResolutions σ f F I J i) := by
  letI := higherDirectImageComparison_isIso σ f F.obj i
  dsimp only [higherDirectImageComparisonOnResolutions]
  infer_instance

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The descended associated input is the carrier lift on the original
coefficient sheaf. Both arrows are identity functions on lifted sections. -/
def lowerAssociatedCarrierIso (σ : SmallStandardTopology) (T : Scheme.{u})
    (F : Scheme.QCoh T) :
    (lowerCoefficients σ T).obj (associated σ T F) ≅
      smallCarrierUniverseLift σ T F.obj := by
  cases σ
  · exact {
      hom := { val := {
        app U := by
          let A := ((lowerCoefficients .zariski T).obj (associated .zariski T F)).val.obj U
          let B := (smallCarrierUniverseLift .zariski T F.obj).val.obj U
          exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
            A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
              toFun := fun x ↦ x
              map_add' := by intros; rfl
              map_smul' := by intros; rfl }
        naturality := by intros; ext x; rfl } }
      inv := { val := {
        app U := by
          let A := (smallCarrierUniverseLift .zariski T F.obj).val.obj U
          let B := ((lowerCoefficients .zariski T).obj (associated .zariski T F)).val.obj U
          exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
            A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
              toFun := fun x ↦ x
              map_add' := by intros; rfl
              map_smul' := by intros; rfl }
        naturality := by intros; ext x; rfl } }
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl }

  · exact {
      hom := { val := {
        app U := by
          let A := ((lowerCoefficients .etale T).obj (associated .etale T F)).val.obj U
          let B := (smallCarrierUniverseLift .etale T F.obj).val.obj U
          exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
            A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
              toFun := fun x ↦ x
              map_add' := by intros; rfl
              map_smul' := by intros; rfl }
        naturality := by intros; ext x; rfl } }
      inv := { val := {
        app U := by
          let A := (smallCarrierUniverseLift .etale T F.obj).val.obj U
          let B := ((lowerCoefficients .etale T).obj (associated .etale T F)).val.obj U
          exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
            A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
              toFun := fun x ↦ x
              map_add' := by intros; rfl
              map_smul' := by intros; rfl }
        naturality := by intros; ext x; rfl } }
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl }

/-- Computation on a section for the small zariski site. -/
@[simp] theorem lowerAssociatedCarrierIso_hom_apply_zariski
    (T : Scheme.{u}) (F : Scheme.QCoh T) (U : (SmallStandardTopology.zariski.site T)ᵒᵖ)
    (x : ((lowerCoefficients .zariski T).obj (associated .zariski T F)).val.obj U) :
    (lowerAssociatedCarrierIso .zariski T F).hom.val.app U x = x := rfl

/-- Computation on a section for the small etale site. -/
@[simp] theorem lowerAssociatedCarrierIso_hom_apply_etale
    (T : Scheme.{u}) (F : Scheme.QCoh T) (U : (SmallStandardTopology.etale.site T)ᵒᵖ)
    (x : ((lowerCoefficients .etale T).obj (associated .etale T F)).val.obj U) :
    (lowerAssociatedCarrierIso .etale T F).hom.val.app U x = x := rfl

/-- The target coordinates after descending coefficients land in the actual
homology of the descended direct-image complex. -/
def comparisonTargetLoweredResolutionIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    (lowerCoefficients σ S).obj (comparisonTarget σ f F i) ≅
      (((lowerCoefficients σ S).mapHomologicalComplex _).obj
        ((smallPushforwardComplex σ f).obj J.cochainComplex)).homology (i : ℤ) :=
  (lowerCoefficients σ S).mapIso (comparisonTargetResolutionIso σ f F J i) ≪≫
    lowerCoefficientsHomologyIso σ S
      ((smallPushforwardComplex σ f).obj J.cochainComplex) (i : ℤ)

/-- The displayed target map descends the specified resolution comparison,
then applies the canonical homology comparison for coefficient descent. -/
@[simp] theorem comparisonTargetLoweredResolutionIso_hom (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    (comparisonTargetLoweredResolutionIso σ f F J i).hom =
      (lowerCoefficients σ S).map (comparisonTargetResolutionIso σ f F J i).hom ≫
        (lowerCoefficientsHomologyIso σ S
          ((smallPushforwardComplex σ f).obj J.cochainComplex) (i : ℤ)).hom := rfl

/-- The fixed higher comparison in descended resolution coordinates. Its
middle arrow is coefficient descent of `higherDirectImageComparison`. -/
def higherDirectImageComparisonOnLoweredResolutions (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F))
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :=
  (lowerCoefficients σ S).map (comparisonSourceResolutionIso σ f F I i).hom ≫
    (lowerCoefficients σ S).map (higherDirectImageComparison σ f F.obj i) ≫
      (comparisonTargetLoweredResolutionIso σ f F J i).hom

/-- The calculation rule retains the actual higher comparison as middle map. -/
@[simp] theorem higherDirectImageComparisonOnLoweredResolutions_eq
    (σ : SmallStandardTopology) {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F))
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    higherDirectImageComparisonOnLoweredResolutions σ f F I J i =
      (lowerCoefficients σ S).map (comparisonSourceResolutionIso σ f F I i).hom ≫
        (lowerCoefficients σ S).map (higherDirectImageComparison σ f F.obj i) ≫
          (comparisonTargetLoweredResolutionIso σ f F J i).hom := rfl

/-- For qcqs morphisms the descended comparison is invertible. -/
theorem higherDirectImageComparisonOnLoweredResolutions_isIso
    (σ : SmallStandardTopology) {T S : Scheme.{u}} (f : T ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F))
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    IsIso (higherDirectImageComparisonOnLoweredResolutions σ f F I J i) := by
  letI := higherDirectImageComparison_isIso σ f F.obj i
  dsimp only [higherDirectImageComparisonOnLoweredResolutions]
  infer_instance

/-- The legacy higher direct image, uniformly in the two small topologies. -/
abbrev smallHigherDirectImage (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    SheafOfModules.{u + 1} (smallStructureSheaf σ S) := by
  cases σ
  · exact AlgebraicGeometry.Scheme.Zariski.Small.higherDirectImageModule f
      (smallCarrierUniverseLift .zariski T F) i
  · exact AlgebraicGeometry.Scheme.Etale.Small.higherDirectImageModule f
      (smallCarrierUniverseLift .etale T F) i

/-- The uniform original-coefficient expression has the exact legacy endpoint.
Each topology branch is the identity; this makes the case distinction explicit
when the topology parameter is still abstract. -/
def originalSmallHigherDirectImageIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    ((originalPushforward σ f).rightDerived i).obj (smallCarrierUniverseLift σ T F) ≅
      smallHigherDirectImage σ f F i := by
  cases σ <;> exact Iso.refl _

/-- Canonical target coordinates in the precise legacy carrier and coefficient
universe. The supplied resolution is descended degreewise; its actual direct
image is compared before converting integer homology to `rightDerived`. -/
def comparisonTargetSmallHigherDirectImageIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    (lowerCoefficients σ S).obj (comparisonTarget σ f F i) ≅
      smallHigherDirectImage σ f F.obj i :=
  comparisonTargetLoweredResolutionIso σ f F J i ≪≫
    loweredResolutionLegacyIso σ f J i ≪≫
    ((originalPushforward σ f).rightDerived i).mapIso (lowerAssociatedCarrierIso σ T F) ≪≫
    originalSmallHigherDirectImageIso σ f F.obj i

/-! The two endpoint coordinates can now be assembled into the actual legacy
comparison.  This is kept as an `Iso` so downstream users get both the
specified morphism and its inverse without choosing an arbitrary witness from
`IsIsomorphic`. -/

/-- The canonical comparison in the native legacy coordinates.  Its source is
the usual scheme higher direct image (with the small carrier lift), and its
target is the original small-site right-derived higher direct image. -/
def higherDirectImageComparisonLegacyIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj)
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    smallCarrierUniverseLift σ S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i) ≅
      smallHigherDirectImage σ f F.obj i := by
  letI := higherDirectImageComparison_isIso σ f F.obj i
  exact (comparisonSourceNativeCarrierIso σ f F I i).symm ≪≫
    (lowerCoefficients σ S).mapIso
      (asIso (higherDirectImageComparison σ f F.obj i)) ≪≫
    comparisonTargetSmallHigherDirectImageIso σ f F J i

/-- The displayed legacy morphism is exactly the conjugate of the fixed
`higherDirectImageComparison`; no proposition-level witness is used to define
this map. -/
def higherDirectImageComparisonLegacy (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj)
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    smallCarrierUniverseLift σ S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i) ⟶
      smallHigherDirectImage σ f F.obj i :=
  (higherDirectImageComparisonLegacyIso σ f F I J i).hom

@[simp] theorem higherDirectImageComparisonLegacy_eq
    (σ : SmallStandardTopology) {T S : Scheme.{u}} (f : T ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (F : Scheme.QCoh T)
    (I : InjectiveResolution F.obj) (J : InjectiveResolution (associated σ T F))
    (i : ℕ) :
    higherDirectImageComparisonLegacy σ f F I J i =
      (comparisonSourceNativeCarrierIso σ f F I i).inv ≫
        (lowerCoefficients σ S).map (higherDirectImageComparison σ f F.obj i) ≫
        (comparisonTargetSmallHigherDirectImageIso σ f F J i).hom := by
  simp only [higherDirectImageComparisonLegacy, higherDirectImageComparisonLegacyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom]

theorem higherDirectImageComparisonLegacy_isIso
    (σ : SmallStandardTopology) {T S : Scheme.{u}} (f : T ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (F : Scheme.QCoh T)
    (I : InjectiveResolution F.obj) (J : InjectiveResolution (associated σ T F))
    (i : ℕ) : IsIso (higherDirectImageComparisonLegacy σ f F I J i) := by
  change IsIso (higherDirectImageComparisonLegacyIso σ f F I J i).hom
  infer_instance

/-- The hom formula displays the two resolution coordinates and the derived
image of the identity-section comparison on the associated input. -/
@[simp] theorem comparisonTargetSmallHigherDirectImageIso_hom (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (J : InjectiveResolution (associated σ T F)) (i : ℕ) :
    (comparisonTargetSmallHigherDirectImageIso σ f F J i).hom =
      (comparisonTargetLoweredResolutionIso σ f F J i).hom ≫
        (loweredResolutionLegacyIso σ f J i).hom ≫
        ((originalPushforward σ f).rightDerived i).map
          (lowerAssociatedCarrierIso σ T F).hom ≫
        (originalSmallHigherDirectImageIso σ f F.obj i).hom := by
  simp only [comparisonTargetSmallHigherDirectImageIso, Iso.trans_hom,
    Functor.mapIso_hom]

set_option backward.isDefEq.respectTransparency false in
/-- Target resolution coordinates transfer along a map of resolutions of the
same input. This follows from naturality of the specified derived unit. -/
theorem comparisonTargetLoweredResolutionIso_transfer (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (J K : InjectiveResolution (associated σ T F))
    (φ : InjectiveResolution.Hom J K (𝟙 (associated σ T F))) (i : ℕ) :
    (comparisonTargetLoweredResolutionIso σ f F J i).hom ≫
        HomologicalComplex.homologyMap
          (((lowerCoefficients σ S).mapHomologicalComplex _).map
            ((smallPushforwardComplex σ f).map φ.hom')) (i : ℤ) =
      (comparisonTargetLoweredResolutionIso σ f F K i).hom := by
  let L := lowerCoefficients σ S
  letI := resolutionCohomologyComparison_isIso σ f J i
  letI := resolutionCohomologyComparison_isIso σ f K i
  have hn := resolutionCohomologyComparison_naturality σ f (𝟙 _) J K
    φ.hom' φ.ι'_comp_hom' i
  erw [(DerivedCategory.singleFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)) 0).map_id,
    (smallDerivedPushforward σ f).map_id,
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ S)) (i : ℤ)).map_id,
    Category.comp_id] at hn
  have he : inv (resolutionCohomologyComparison σ f J i) ≫
      HomologicalComplex.homologyMap ((smallPushforwardComplex σ f).map φ.hom') (i : ℤ) =
        inv (resolutionCohomologyComparison σ f K i) := by
    apply (cancel_mono (resolutionCohomologyComparison σ f K i)).1
    simp only [Category.assoc, hn, IsIso.inv_hom_id]
  have ht : (comparisonTargetResolutionIso σ f F J i).hom ≫
      HomologicalComplex.homologyMap ((smallPushforwardComplex σ f).map φ.hom') (i : ℤ) =
        (comparisonTargetResolutionIso σ f F K i).hom := by
    simp only [comparisonTargetResolutionIso_hom, Category.assoc, he]
  simp only [comparisonTargetLoweredResolutionIso_hom, Category.assoc]
  rw [← lowerCoefficientsHomologyIso_naturality σ S
    ((smallPushforwardComplex σ f).map φ.hom') (i : ℤ)]
  rw [← L.map_comp_assoc, ht]

/-- A representative may be transferred to any other supplied resolution
without changing the resulting legacy target morphism. -/
theorem comparisonTargetSmallHigherDirectImageIso_transfer (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (J K : InjectiveResolution (associated σ T F))
    (φ : InjectiveResolution.Hom J K (𝟙 (associated σ T F))) (i : ℕ) :
    (comparisonTargetLoweredResolutionIso σ f F J i).hom ≫
        HomologicalComplex.homologyMap
          (((lowerCoefficients σ S).mapHomologicalComplex _).map
            ((smallPushforwardComplex σ f).map φ.hom')) (i : ℤ) ≫
        (loweredResolutionLegacyIso σ f K i).hom ≫
        ((originalPushforward σ f).rightDerived i).map
          (lowerAssociatedCarrierIso σ T F).hom ≫
        (originalSmallHigherDirectImageIso σ f F.obj i).hom =
      (comparisonTargetSmallHigherDirectImageIso σ f F J i).hom := by
  rw [reassoc_of% loweredResolutionLegacyIso_transfer σ f (𝟙 _) J K φ i]
  erw [(lowerCoefficients σ T).map_id, ((originalPushforward σ f).rightDerived i).map_id]
  simp only [Category.id_comp, comparisonTargetSmallHigherDirectImageIso_hom]

/-- The canonical target isomorphism is independent of the supplied resolution. -/
theorem comparisonTargetSmallHigherDirectImageIso_independent (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) (F : Scheme.QCoh T)
    (J K : InjectiveResolution (associated σ T F)) (i : ℕ) :
    comparisonTargetSmallHigherDirectImageIso σ f F J i =
      comparisonTargetSmallHigherDirectImageIso σ f F K i := by
  let φ : InjectiveResolution.Hom J K (𝟙 (associated σ T F)) := {
    hom := InjectiveResolution.desc (𝟙 _) K J
    ι_f_zero_comp_hom_f_zero := by
      simpa using InjectiveResolution.desc_commutes_zero (𝟙 _) K J }
  apply Iso.ext
  rw [← comparisonTargetSmallHigherDirectImageIso_transfer σ f F J K φ i,
    ← Category.assoc, ← Category.assoc,
    comparisonTargetLoweredResolutionIso_transfer σ f F J K φ i]
  simpa only [Category.assoc] using
    (comparisonTargetSmallHigherDirectImageIso_hom σ f F K i).symm

/-- At matching original coefficients and native carrier universe, reuse the
existing étale carrier-resolution comparison. This also exposes compatibility
with native-carrier higher direct images without conflating the two universes. -/
def comparisonTargetEtaleCarrierIsoResolution {T S : Scheme.{u}} (f : T ⟶ S)
    [HasInjectiveResolutions (RingedSite.ModuleCat.{u} (Etale.Small.ringedSite T))]
    (F : Scheme.QCoh T) (J : InjectiveResolution (associated .etale T F))
    (I : InjectiveResolution (small .etale T F.obj)) (i : ℕ) :
    (lowerCoefficients .etale S).obj (comparisonTarget .etale f F i) ≅
      (Etale.Small.ModuleUniverseComparison.carrierLift S).obj
        (((Etale.Small.ringedHom f).modulePushforward.{u}.rightDerived i).obj
          (small .etale T F.obj)) :=
  comparisonTargetSmallHigherDirectImageIso .etale f F J i ≪≫
    (Etale.Small.ModuleUniverseComparison.associatedCarrierHigherDirectImageIsoResolution
      f F.obj I i).symm

/-- Source presentation: Zariski-site cohomology computes the usual scheme
higher direct image, and exact ε-pullback gives its associated module.
This is a proposition about the fixed objects, not chosen coordinate data. -/
theorem higherDirectImageComparison_source_isomorphic (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      ((lowerCoefficients σ S).obj (comparisonSource σ f ⟨F, inferInstance⟩ i))
      (smallCarrierUniverseLift σ S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F i)) := by
  exact ⟨comparisonSourceNativeCarrierIso σ f ⟨F, inferInstance⟩ (injectiveResolution F) i⟩

/-- Target presentation: exact ε-pullback on an associated module and the
right-derived direct image agree with the classical injective-resolution
higher direct image after forgetting the coefficient lift. -/
theorem higherDirectImageComparison_target_isomorphic (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      ((lowerCoefficients σ S).obj (comparisonTarget σ f ⟨F, inferInstance⟩ i))
      (smallHigherDirectImage σ f F i) := by
  letI := liftedCoefficients_hasInjectiveResolutions σ T
  exact ⟨comparisonTargetSmallHigherDirectImageIso σ f ⟨F, inferInstance⟩
    (injectiveResolution (associated σ T ⟨F, inferInstance⟩)) i⟩

/-- Forgetting the canonical comparison's coordinates gives the legacy
existence statement. Isomorphisms in the presentation propositions are
eliminated only into this proposition; they do not define any library data. -/
theorem higherDirectImage_isomorphic_small (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic (smallHigherDirectImage σ f F i)
      (smallCarrierUniverseLift σ S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F i)) := by
  letI := higherDirectImageComparison_isIso σ f F i
  obtain ⟨eS⟩ := higherDirectImageComparison_source_isomorphic σ f F i
  obtain ⟨eT⟩ := higherDirectImageComparison_target_isomorphic σ f F i
  exact ⟨eT.symm ≪≫ ((lowerCoefficients σ S).mapIso
    (asIso (higherDirectImageComparison σ f F i))).symm ≪≫ eS⟩

/-- For a quasi-compact and quasi-separated scheme morphism, higher direct image
on the small Zariski site preserves the associated-module comparison. -/
theorem higherDirectImage_isomorphic_smallZariski
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      (AlgebraicGeometry.Scheme.Zariski.Small.higherDirectImageModule f
        (smallCarrierUniverseLift .zariski T F) i)
      (smallCarrierUniverseLift .zariski S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F i)) :=
  higherDirectImage_isomorphic_small .zariski f F i

/-- For a quasi-compact and quasi-separated scheme morphism, higher direct image
on the small étale site preserves the associated-module comparison. -/
theorem higherDirectImage_isomorphic_smallEtale
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : T.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      (AlgebraicGeometry.Scheme.Etale.Small.higherDirectImageModule f
        (smallCarrierUniverseLift .etale T F) i)
      (smallCarrierUniverseLift .etale S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F i)) :=
  higherDirectImage_isomorphic_small .etale f F i

/-! The associated-module comparison preserves the fixed-rank predicate.  The
statement is deliberately kept at the level of a proposition: the comparison
isomorphism is used only to transport local generators, and no isomorphism is
stored as data by this declaration. -/

theorem associated_rank_iff
    {T S : Scheme.{u}} (f : T ⟶ S)
    [QuasiCompact f] [QuasiSeparated f]
    (F : T.Modules) [F.IsQuasicoherent] (i g : ℕ) :
    IsFiniteLocallyFreeOfRank g
        (AssociatedModule.small .etale S
          (RingedSpace.Hom.higherDirectImageModule f.toShHom F i)) ↔
      IsFiniteLocallyFreeOfRank g
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F i) := by
  let G : Scheme.QCoh S :=
    ⟨RingedSpace.Hom.higherDirectImageModule f.toShHom F i, inferInstance⟩
  exact (finiteLocallyFreeOfRank_small_iff S G g).symm

end AlgebraicGeometry.Scheme.AssociatedModule
