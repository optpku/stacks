module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.UniverseComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.SmallGenerator
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Injective resolutions on canonical small scheme sites

This module records canonical injective-resolution facts and explicit higher
direct images for module sheaves on the small Zariski and small étale sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SmallResolutionComparison

open CategoryTheory.Limits

section Extension

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- Zero extension commutes with an additive functor: at a supported degree
this is the identity, and at an unsupported degree it is `mapZeroObject`. -/
def extensionComponent (K : HomologicalComplex C c) : (n : Option ι) →
    HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) n ≅
      F.obj (HomologicalComplex.extend.X K n)
  | some _ => Iso.refl _
  | none => (F.mapZeroObject).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual degreewise comparison, retaining the zero terms. -/
def mapExtensionIso (K : HomologicalComplex C c) (e : c.Embedding c') :
    ((F.mapHomologicalComplex c).obj K).extend e ≅
      (F.mapHomologicalComplex c').obj (K.extend e) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ extensionComponent F K (e.r n))
    (fun n m _ ↦ by
      symm
      change HomologicalComplex.extend.d ((F.mapHomologicalComplex c).obj K)
          (e.r n) (e.r m) ≫ (extensionComponent F K (e.r m)).hom =
        (extensionComponent F K (e.r n)).hom ≫
          F.map (HomologicalComplex.extend.d K (e.r n) (e.r m))
      cases hn : e.r n <;> cases hm : e.r m <;>
        simp [extensionComponent, HomologicalComplex.extend.d,
          HomologicalComplex.extend.X, Functor.mapHomologicalComplex])

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the inverse zero-extension square, on actual chain maps. -/
theorem mapExtensionIso_inv_naturality {K L : HomologicalComplex C c}
    (φ : K ⟶ L) (e : c.Embedding c') :
    (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e) ≫
        (mapExtensionIso F L e).inv =
      (mapExtensionIso F K e).inv ≫
        HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e := by
  ext n
  change F.map (HomologicalComplex.extend.mapX φ (e.r n)) ≫
      (extensionComponent F L (e.r n)).inv =
    (extensionComponent F K (e.r n)).inv ≫
      HomologicalComplex.extend.mapX ((F.mapHomologicalComplex c).map φ) (e.r n)
  cases hn : e.r n <;>
    simp [extensionComponent, HomologicalComplex.extend.mapX,
      HomologicalComplex.extend.X, Functor.mapHomologicalComplex]

end Extension

variable {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [HasInjectiveResolutions C]
  (F : C ⥤ D) [F.Additive]

/-- Integer homology of the direct image of a supplied resolution computes
its natural-degree right derived functor. No resolution is selected here. -/
def resolutionRightDerivedIntIso {M : C} (I : InjectiveResolution M) (i : ℕ) :
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).homology
      (i : ℤ)) ≅ (F.rightDerived i).obj M :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (i : ℤ)).mapIso
      (mapExtensionIso F I.cocomplex ComplexShape.embeddingUpNat).symm ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j := i) rfl ≪≫
    (I.isoRightDerivedObj F i).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of integer resolution coordinates, for every supplied map of
resolutions. Its last factor is the ordinary natural-degree derived map. -/
theorem resolutionRightDerivedIntIso_transfer {M N : C} (a : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N)
    (φ : InjectiveResolution.Hom I J a) (i : ℕ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom') (i : ℤ) ≫
        (resolutionRightDerivedIntIso F J i).hom =
      (resolutionRightDerivedIntIso F I i).hom ≫ (F.rightDerived i).map a := by
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (i : ℤ)
  have he := congrArg H.map
    (mapExtensionIso_inv_naturality F φ.hom ComplexShape.embeddingUpNat)
  simp only [Functor.map_comp] at he
  have hn := HomologicalComplex.extendHomologyIso_hom_naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)
    ComplexShape.embeddingUpNat (j := i) rfl
  have hr := I.isoRightDerivedObj_inv_naturality a J φ.hom
    (by simpa using φ.ι_f_zero_comp_hom_f_zero) F i
  simp only [resolutionRightDerivedIntIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  erw [reassoc_of% he, reassoc_of% hn, ← hr]

end AlgebraicGeometry.Scheme.SmallResolutionComparison

namespace AlgebraicGeometry.Scheme.Zariski.Small

/-- Module sheaves on the small Zariski site admit injective resolutions in the
carrier universe used by ringed-site derived images. -/
theorem moduleCatHasInjectiveResolutions (S : Scheme.{u}) :
    HasInjectiveResolutions
      (RingedSite.ModuleCat.{u + 1} (ringedSite S)) := by
  let e := SheafOfModules.CoefficientLift.equivalence.{u + 1, u, u, u + 1}
    (structureSheaf S)
  letI := SheafOfModules.LargeSite.enoughInjectives S.smallZariskiTopology
    (SheafOfModules.CoefficientLift.ring.{u + 1, u, u, u + 1} (structureSheaf S))
  letI := EnoughInjectives.of_equivalence e.functor
  infer_instance

/-- The degree-`i` higher direct image of a module sheaf along the small
Zariski-site morphism induced by a scheme morphism. -/
noncomputable def higherDirectImageModule {S T : Scheme.{u}} (f : T ⟶ S)
    (ℱ : RingedSite.ModuleCat.{u + 1} (ringedSite T)) (i : ℕ) :
    RingedSite.ModuleCat.{u + 1} (ringedSite S) :=
  @RingedSite.Hom.higherDirectImageModule
    (ringedSite T) (ringedSite S) (ringedHom f)
    inferInstance inferInstance (moduleCatHasInjectiveResolutions T) ℱ i

end AlgebraicGeometry.Scheme.Zariski.Small

namespace AlgebraicGeometry.Scheme.Etale.Small

/-- Transport the proved large-site Grothendieck certificate along the
coefficient equivalence, keeping the section universe fixed at `u + 1`. -/
theorem moduleCatIsGrothendieckAbelian (S : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1}
      (RingedSite.ModuleCat.{u + 1} (ringedSite S)) := by
  let e := SheafOfModules.CoefficientLift.equivalence.{u + 1, u, u, u + 1}
    (structureSheaf S)
  letI := SheafOfModules.LargeSite.grothendieck S.smallEtaleTopology
    (SheafOfModules.CoefficientLift.ring.{u + 1, u, u, u + 1} (structureSheaf S))
  exact IsGrothendieckAbelian.of_equivalence e.symm

/-- Module sheaves on the small étale site admit injective resolutions in the
carrier universe used by ringed-site derived images. -/
theorem moduleCatHasInjectiveResolutions (S : Scheme.{u}) :
    HasInjectiveResolutions
      (RingedSite.ModuleCat.{u + 1} (ringedSite S)) := by
  let e := SheafOfModules.CoefficientLift.equivalence.{u + 1, u, u, u + 1}
    (structureSheaf S)
  letI := SheafOfModules.LargeSite.enoughInjectives S.smallEtaleTopology
    (SheafOfModules.CoefficientLift.ring.{u + 1, u, u, u + 1} (structureSheaf S))
  letI := EnoughInjectives.of_equivalence e.functor
  infer_instance

/-- The degree-`i` higher direct image of a module sheaf along the small
étale-site morphism induced by a scheme morphism. -/
noncomputable def higherDirectImageModule {S T : Scheme.{u}} (f : T ⟶ S)
    (ℱ : RingedSite.ModuleCat.{u + 1} (ringedSite T)) (i : ℕ) :
    RingedSite.ModuleCat.{u + 1} (ringedSite S) :=
  @RingedSite.Hom.higherDirectImageModule
    (ringedSite T) (ringedSite S) (ringedHom f)
    inferInstance inferInstance (moduleCatHasInjectiveResolutions T) ℱ i

/-- The actual derived map in the same carrier universe as `higherDirectImageModule`. -/
def higherDirectImageModuleMap {S T : Scheme.{u}} (f : T ⟶ S)
    {M N : RingedSite.ModuleCat.{u + 1} (ringedSite T)} (a : M ⟶ N) (i : ℕ) :
    higherDirectImageModule f M i ⟶ higherDirectImageModule f N i := by
  letI := moduleCatHasInjectiveResolutions T
  exact ((ringedHom f).modulePushforward.{u + 1}.rightDerived i).map a

namespace ModuleUniverseComparison

attribute [local instance 2000] Abelian.toPreadditive
  Preadditive.preadditiveHasZeroMorphisms

/-- Exactness of the specified carrier lift, including the sheaf cokernel comparison. -/
theorem carrierLift_preservesHomology (T : Scheme.{u}) :
    (carrierLift T).PreservesHomology := by
  change (SheafOfModules.UniverseLift.FixedCoefficients.functor.{u, u, u + 1}
    (structureSheaf T)).PreservesHomology
  exact SheafOfModules.UniverseLift.FixedCoefficients.functor_preservesHomology _

/-- Injectivity is preserved by enlargement of the section universe on the
same small étale site; no injective object is selected by this statement. -/
theorem carrierLift_preservesInjectives (T : Scheme.{u}) :
    (carrierLift T).PreservesInjectiveObjects := by
  change (SheafOfModules.UniverseLift.FixedCoefficients.functor.{u, u, u + 1}
    (structureSheaf T)).PreservesInjectiveObjects
  letI := moduleCatIsGrothendieckAbelian T
  let G := SmallGenerator.generator T (structureSheaf T)
  letI : ∀ X, Small.{u} (G.val.obj X) := fun X =>
    SmallGenerator.generator_small T (structureSheaf T) X
  exact SheafOfModules.UniverseLift.FixedCoefficients.functor_preservesInjectives_of_small_separator
    (structureSheaf T) G
    (SmallGenerator.generator_isSeparator T (structureSheaf T))

attribute [local instance] carrierLift_preservesHomology carrierLift_preservesInjectives

set_option backward.isDefEq.respectTransparency false in
/-- Apply the actual ULift functor to the supplied resolution, degreewise. -/
def carrierLiftResolution (T : Scheme.{u})
    {M : RingedSite.ModuleCat.{u} (ringedSite T)} (I : InjectiveResolution M) :
    InjectiveResolution ((carrierLift T).obj M) where
  cocomplex := ((carrierLift T).mapHomologicalComplex _).obj I.cocomplex
  injective n := (carrierLift T).injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (carrierLift T) _ 0).inv.app M ≫
    ((carrierLift T).mapHomologicalComplex _).map I.ι
  quasiIso := by
    haveI := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι (carrierLift T)
    exact _root_.quasiIso_comp _ _

@[simp] theorem carrierLiftResolution_d_up (T : Scheme.{u})
    {M : RingedSite.ModuleCat.{u} (ringedSite T)} (I : InjectiveResolution M)
    (i j : ℕ) (V : T.Etaleᵒᵖ) (x : (I.cocomplex.X i).val.obj V) :
    (((carrierLiftResolution T I).cocomplex.d i j).val.app V) (ULift.up x) =
      ULift.up ((I.cocomplex.d i j).val.app V x) := rfl

/-- The canonical homology comparison of the explicit carrier-lifted complex. -/
def carrierLiftHomologyIso (T : Scheme.{u})
    (K : CochainComplex (RingedSite.ModuleCat.{u} (ringedSite T)) ℕ) (i : ℕ) :
    (carrierLift T).obj (K.homology i) ≅
      (((carrierLift T).mapHomologicalComplex _).obj K).homology i :=
  ((K.sc i).mapHomologyIso (carrierLift T)).symm

/-- Direct image and carrier enlargement commute by identity on ULift sections. -/
def carrierLiftPushforwardIso {S T : Scheme.{u}} (f : T ⟶ S) :
    (ringedHom f).modulePushforward.{u} ⋙ carrierLift S ≅
      carrierLift T ⋙ (ringedHom f).modulePushforward.{u + 1} :=
  NatIso.ofComponents (fun M ↦ {
    hom := { val := {
      app V := ModuleCat.ofHom
        (X := ((carrierLift S).obj ((ringedHom f).modulePushforward.{u}.obj M)).val.obj V)
        (Y := ((ringedHom f).modulePushforward.{u + 1}.obj ((carrierLift T).obj M)).val.obj V) {
          toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    inv := { val := {
      app V := ModuleCat.ofHom
        (X := ((ringedHom f).modulePushforward.{u + 1}.obj ((carrierLift T).obj M)).val.obj V)
        (Y := ((carrierLift S).obj ((ringedHom f).modulePushforward.{u}.obj M)).val.obj V) {
          toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    hom_inv_id := by ext V x; rfl
    inv_hom_id := by ext V x; rfl }) (by intros; ext V x; rfl)

@[simp] theorem carrierLiftPushforwardIso_hom_up {S T : Scheme.{u}} (f : T ⟶ S)
    (M : RingedSite.ModuleCat.{u} (ringedSite T)) (V : S.Etaleᵒᵖ)
    (x : ((ringedHom f).modulePushforward.{u}.obj M).val.obj V) :
    ((carrierLiftPushforwardIso f).hom.app M).val.app V (ULift.up x) = ULift.up x := rfl

/-- On a given resolution, compare native higher images with the carrier model.
The middle map is homology of the degreewise ULift direct-image square. -/
def carrierHigherDirectImageIsoResolution {S T : Scheme.{u}} (f : T ⟶ S)
    [HasInjectiveResolutions (RingedSite.ModuleCat.{u} (ringedSite T))]
    (M : RingedSite.ModuleCat.{u} (ringedSite T)) (I : InjectiveResolution M) (i : ℕ) :
    (carrierLift S).obj (((ringedHom f).modulePushforward.{u}.rightDerived i).obj M) ≅
      higherDirectImageModule f ((carrierLift T).obj M) i := by
  letI := moduleCatHasInjectiveResolutions T
  exact (carrierLift S).mapIso (I.isoRightDerivedObj (ringedHom f).modulePushforward.{u} i) ≪≫
    carrierLiftHomologyIso S
      (((ringedHom f).modulePushforward.{u}.mapHomologicalComplex _).obj I.cocomplex) i ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) i).mapIso
      ((NatIso.mapHomologicalComplex (carrierLiftPushforwardIso f) _).app I.cocomplex) ≪≫
    ((carrierLiftResolution T I).isoRightDerivedObj
      (ringedHom f).modulePushforward.{u + 1} i).symm

set_option backward.isDefEq.respectTransparency false in
/-- Carrier lifting retains the augmentation square of a supplied chain map. -/
theorem carrierLiftResolution_comm (T : Scheme.{u})
    {M N : RingedSite.ModuleCat.{u} (ringedSite T)} (a : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    (carrierLiftResolution T I).ι.f 0 ≫
        (((carrierLift T).mapHomologicalComplex _).map φ).f 0 =
      (carrierLift T).map a ≫ (carrierLiftResolution T J).ι.f 0 := by
  let E := carrierLift T
  let e := HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.up ℕ) 0
  change (e.inv.app M).f 0 ≫ E.map (I.ι.f 0) ≫ E.map (φ.f 0) =
    E.map a ≫ (e.inv.app N).f 0 ≫ E.map (J.ι.f 0)
  erw [← E.map_comp, comm, E.map_comp]
  have hn := HomologicalComplex.congr_hom (e.inv.naturality a) 0
  change E.map a ≫ (e.inv.app N).f 0 = (e.inv.app M).f 0 ≫ E.map a at hn
  calc
    _ = ((e.inv.app M).f 0 ≫ E.map a) ≫ E.map (J.ι.f 0) :=
      (Category.assoc _ _ _).symm
    _ = (E.map a ≫ (e.inv.app N).f 0) ≫ E.map (J.ι.f 0) :=
      congrArg (fun k ↦ k ≫ E.map (J.ι.f 0)) hn.symm
    _ = _ := Category.assoc _ _ _

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality for any two supplied resolutions.  In particular the comparison
is independent of choosing a different injective resolution of the same module. -/
theorem carrierHigherDirectImageIsoResolution_naturality {S T : Scheme.{u}} (f : T ⟶ S)
    [HasInjectiveResolutions (RingedSite.ModuleCat.{u} (ringedSite T))]
    {M N : RingedSite.ModuleCat.{u} (ringedSite T)} (a : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) (i : ℕ) :
    (carrierLift S).map (((ringedHom f).modulePushforward.{u}.rightDerived i).map a) ≫
        (carrierHigherDirectImageIsoResolution f N J i).hom =
      (carrierHigherDirectImageIsoResolution f M I i).hom ≫
        (higherDirectImageModuleMap f ((carrierLift T).map a) i) := by
  letI := moduleCatHasInjectiveResolutions T
  let F := (ringedHom f).modulePushforward.{u}
  let G := (ringedHom f).modulePushforward.{u + 1}
  let E := carrierLift S
  let H := HomologicalComplex.homologyFunctor
    (RingedSite.ModuleCat.{u + 1} (ringedSite S)) (ComplexShape.up ℕ) i
  let φ := InjectiveResolution.desc a J I
  have comm := InjectiveResolution.desc_commutes_zero a J I
  have hn := I.isoRightDerivedObj_hom_naturality a J φ comm F i
  have he := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ i).map
      ((F.mapHomologicalComplex _).map φ)) E
  have hs := congrArg H.map
    ((NatIso.mapHomologicalComplex (carrierLiftPushforwardIso f) _).hom.naturality φ)
  simp only [Functor.map_comp] at hs
  have hc := (carrierLiftResolution T I).isoRightDerivedObj_inv_naturality
    ((carrierLift T).map a) (carrierLiftResolution T J)
    (((carrierLift T).mapHomologicalComplex _).map φ)
    (carrierLiftResolution_comm T a I J φ comm) G i
  simp only [carrierHigherDirectImageIsoResolution, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, carrierLiftHomologyIso, higherDirectImageModuleMap,
    Category.assoc]
  erw [← E.map_comp_assoc, hn, E.map_comp, Category.assoc,
    reassoc_of% he, reassoc_of% hs, ← hc]
  rfl

/-- The carrier comparison is independent of the supplied resolution. -/
theorem carrierHigherDirectImageIsoResolution_independent {S T : Scheme.{u}} (f : T ⟶ S)
    [HasInjectiveResolutions (RingedSite.ModuleCat.{u} (ringedSite T))]
    (M : RingedSite.ModuleCat.{u} (ringedSite T))
    (I J : InjectiveResolution M) (i : ℕ) :
    carrierHigherDirectImageIsoResolution f M I i =
      carrierHigherDirectImageIsoResolution f M J i := by
  apply Iso.ext
  letI := moduleCatHasInjectiveResolutions T
  have hn := (carrierHigherDirectImageIsoResolution_naturality f (𝟙 M) I J i).symm
  unfold higherDirectImageModuleMap at hn
  erw [(carrierLift T).map_id,
    ((ringedHom f).modulePushforward.{u + 1}.rightDerived i).map_id,
    ((ringedHom f).modulePushforward.{u}.rightDerived i).map_id,
    (carrierLift S).map_id, Category.id_comp, Category.comp_id] at hn
  exact hn

/-- The higher image of an associated module lands in the precise 071N input
model, using the explicit comparison on the coefficient module. -/
def associatedCarrierHigherDirectImageIsoResolution {S T : Scheme.{u}} (f : T ⟶ S)
    [HasInjectiveResolutions (RingedSite.ModuleCat.{u} (ringedSite T))]
    (F : T.Modules) [F.IsQuasicoherent]
    (I : InjectiveResolution (AssociatedModule.small .etale T F)) (i : ℕ) :
    (carrierLift S).obj (((ringedHom f).modulePushforward.{u}.rightDerived i).obj
      (AssociatedModule.small .etale T F)) ≅
      higherDirectImageModule f (AssociatedModule.smallCarrierUniverseLift .etale T F) i := by
  letI := moduleCatHasInjectiveResolutions T
  exact carrierHigherDirectImageIsoResolution f _ I i ≪≫
    ((ringedHom f).modulePushforward.{u + 1}.rightDerived i).mapIso (associatedCarrierIso T F)

end ModuleUniverseComparison

end AlgebraicGeometry.Scheme.Etale.Small
