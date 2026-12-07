module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.ZariskiComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.SmallCarrierUniverseLift
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Zariski.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.SmallInjectiveResolution
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.CompositionIso
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Module.ULift
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# The small-site comparison with the Zariski topos

We present the Zariski topos by the site of open immersions. Section rings
are explicitly universe-lifted, as required by the ringed-topos derived API.
The change of topology is the inclusion of open immersions into étale schemes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule.HigherDirectImageComparison

/-- The existing small sites with their explicitly lifted coefficient rings. -/
abbrev smallRingedSite (σ : SmallStandardTopology) (X : Scheme.{u}) :
    RingedSite.{u + 1, u, u + 1} :=
  match σ with
  | .zariski => Zariski.Small.liftedRingedSite X
  | .etale => Etale.Small.liftedRingedSite X

/-- Universe-lift the structure map of a ringed-site morphism, keeping its
site functor. This is whiskering by the explicit ring universe-lift functor. -/
def liftSiteHom {X Y : RingedSite.{u + 1, u, u}} (f : RingedSite.Hom X Y) :
    RingedSite.Hom
      (RingedSite.ofRingSheaf X.siteTopology
        ((sheafCompose X.siteTopology Site.ringUniverseLift.{u, u + 1}).obj
          X.structureSheaf))
      (RingedSite.ofRingSheaf Y.siteTopology
        ((sheafCompose Y.siteTopology Site.ringUniverseLift.{u, u + 1}).obj
          Y.structureSheaf)) where
  base := f.base
  isMorphismOfSites := f.isMorphismOfSites
  structureSheafMap := ⟨Functor.whiskerRight f.structureSheafMap.hom
    Site.ringUniverseLift.{u, u + 1}⟩

/-- The site presentation of ε: identity in the Zariski case and inclusion
of open immersions in the étale case. -/
def epsilonSiteHom (σ : SmallStandardTopology) (X : Scheme.{u}) :
    RingedSite.Hom (smallRingedSite σ X) (smallRingedSite .zariski X) :=
  match σ with
  | .zariski => RingedSite.Hom.id _
  | .etale => liftSiteHom (SiteRestriction.smallEtaleToZariski X)

/-- The canonical morphism ε_X from the selected small ringed topos to X_Zar,
presented by open immersions. Its structure map is the ring-adjunction mate
of the map on global functions in `epsilonSiteHom`. -/
def epsilon (σ : SmallStandardTopology) (X : Scheme.{u}) :
    RingedSite.ToposHom (smallRingedSite σ X) (smallRingedSite .zariski X) :=
  (epsilonSiteHom σ X).toToposHom

/-- The structure map of the specified Zariski site identity is invertible.
After forgetting the ring structure it is the counit of the identity-site
adjunction; the direct-image identity makes that counit invertible. -/
theorem epsilon_zariski_structureMap_isIso (X : Scheme.{u}) :
    IsIso (epsilon .zariski X).structureMap := by
  let f := epsilon .zariski X
  letI : f.toTopos.pushforward.IsEquivalence :=
    Functor.isEquivalence_of_iso
      (Functor.sheafPushforwardContinuousId (Type (u + 1)) X.smallZariskiTopology).symm
  letI : f.toTopos.inverseImage.IsEquivalence :=
    f.toTopos.adjunction.isEquivalence_left_of_isEquivalence_right
  let F := sheafCompose X.smallZariskiTopology (CategoryTheory.forget RingCat.{u + 1})
  have hmap : F.map f.structureMap = f.toTopos.adjunction.counit.app
      (RingedSite.Hom.underlyingStructureSheaf (smallRingedSite .zariski X)) := by
    dsimp only [F, f, epsilon, epsilonSiteHom, RingedSite.Hom.toToposHom,
      RingedSite.ToposHom.ofDirectImage, RingedSite.ToposHom.Direct.inverseStructureMap,
      RingedSite.ToposHom.Direct.inverseMap]
    simp only [MorphismOfTopoiIn.internalRingAdjunction,
      Functor.mapRingOfFiniteProductsAdjunction, Functor.mapRingAdjunction,
      Adjunction.mkOfHomEquiv_homEquiv]
    ext U x
    change (((f.toTopos.adjunction.homEquiv
      (RingedSite.Hom.underlyingStructureSheaf (smallRingedSite .zariski X))
      (RingedSite.Hom.underlyingStructureSheaf (smallRingedSite .zariski X))).symm
        (𝟙 _)).hom.app U) x = _
    erw [Adjunction.homEquiv_counit]
    let O := RingedSite.Hom.underlyingStructureSheaf (smallRingedSite .zariski X)
    exact congrArg (fun a : f.toTopos.inverseImage.obj O ⟶ O ↦ a.hom.app U x)
      ((congrArg (fun a ↦ a ≫ f.toTopos.adjunction.counit.app O)
        (f.toTopos.inverseImage.map_id O)).trans (Category.id_comp _))
  letI : IsIso f.toTopos.adjunction.counit :=
    Adjunction.counit_isIso_of_R_fully_faithful f.toTopos.adjunction
  letI : IsIso (F.map f.structureMap) := by
    rw [hmap]
    infer_instance
  exact isIso_of_reflects_iso f.structureMap F

/-- Flatness for the actual Zariski identity comparison, including its lifted
coefficient rings. -/
theorem epsilon_zariski_isFlat (X : Scheme.{u}) :
    RingedSite.ToposHom.IsFlat.{u + 1, u, u + 1, u, u + 1} (epsilon .zariski X) := by
  let hRA : (SheafOfModules.restrictScalars.{u + 1}
      (epsilon .zariski X).structureMap).IsRightAdjoint :=
    (SheafOfModules.ChangeOfRings.General.adjunction.{u + 1, u, u + 1, 0}
      (epsilon .zariski X).structureMap).isRightAdjoint
  exact @RingedSite.ToposHom.IsFlat.mk.{u + 1, u, u + 1, u, u + 1}
    (smallRingedSite .zariski X) (smallRingedSite .zariski X)
    inferInstance inferInstance (epsilon .zariski X) hRA
    (@SheafOfModules.ChangeOfRings.extendScalars_exact_of_iso.{u + 1, u, u + 1, u + 1}
    (smallRingedSite .zariski X).carrier (smallRingedSite .zariski X).carrier.str
    (smallRingedSite .zariski X).siteTopology
    ((epsilon .zariski X).toTopos.ringInverseImage.obj
      (smallRingedSite .zariski X).structureSheaf)
    (smallRingedSite .zariski X).structureSheaf
    (RingedSite.Hom.idStructureMapIso (smallRingedSite .zariski X)) hRA)

/-- The affine section maps used in the étale descent argument remain flat
with the explicitly lifted coefficients. The scalar map is the lift of the
actual pullback on functions. -/
theorem epsilon_etale_affineSectionMap_flat {X : Scheme.{u}} (V : X.Etale)
    {U : X.Opens} {W : V.left.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (hWU : W ≤ V.hom ⁻¹ᵁ U) :
    (RingHom.ulift.{u + 1, u + 1} (V.hom.appLE U W hWU).hom).Flat := by
  letI : AlgebraicGeometry.Flat V.hom :=
    ((Etale.iff_flat_and_formallyUnramified (f := V.hom)).mp V.prop).1
  exact RingHom.Flat.ulift_iff.mpr (V.hom.flat_appLE hU hW hWU)

/-- The actual lifted inverse-image structure map is flat. Its source is
identified with the sheafification of the open-image presheaf; the specified
adjunct on affine-image affine objects is flat, and local descent gives exact
scalar extension along this very structure map. -/
theorem epsilon_etale_structureMap_isFlat (X : Scheme.{u}) :
    RingedSite.ToposHom.IsFlat.{u + 1, u, u + 1, u, u + 1} (epsilon .etale X) := by
  let f : RingedSite.Hom (Etale.Small.liftedRingedSite X) (Zariski.Small.liftedRingedSite X) :=
    epsilonSiteHom .etale X
  let G : X.Etale ⥤ X.smallZariskiSite := SiteRestriction.etaleImageToZariski X
  let h : G ⊣ f.base := SiteRestriction.etaleImageSiteAdjunction X
  let A : Sheaf X.smallZariskiTopology RingCat.{u + 1} :=
    (Zariski.Small.liftedRingedSite X).structureSheaf
  let R : Sheaf X.smallEtaleTopology RingCat.{u + 1} :=
    f.toToposHom.toTopos.ringInverseImage.obj A
  let S : Sheaf X.smallEtaleTopology CommRingCat.{u + 1} :=
    Etale.Small.liftedCommRingStructureSheaf X
  let P := SiteRestriction.etaleImageCommRingPresheaf X
  let β := SiteRestriction.etaleImageLiftedRestriction X
  let ι : (P ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj :=
    RingedSite.Hom.ringInverseImagePresheafUnit f G h A
  let γ : R ⟶ Sheaf.ringSheafOfComm.{u + 1, u + 1, u} S := by
    change f.toToposHom.toTopos.ringInverseImage.obj
      (Zariski.Small.liftedRingedSite X).structureSheaf ⟶
        (Etale.Small.liftedRingedSite X).structureSheaf
    exact f.toToposHom.structureMap
  have hcanonical :
      ((h.op.whiskerLeft (C := RingCat.{u + 1})).homEquiv _ _).symm f.structureSheafMap.hom =
        Functor.whiskerRight β (forget₂ CommRingCat RingCat) := by
    ext V x
    rfl
  have hsquare : ι ≫ γ.hom = Functor.whiskerRight β (forget₂ CommRingCat RingCat) :=
    (RingedSite.Hom.ringInverseImagePresheafUnit_comp_structureMap f G h).trans hcanonical
  letI : (Etale.Small.liftedRingedSite X).siteTopology.WEqualsLocallyBijective RingCat.{u + 1} :=
    inferInstanceAs (X.smallEtaleTopology.WEqualsLocallyBijective RingCat.{u + 1})
  letI : Presheaf.IsLocallyInjective X.smallEtaleTopology ι :=
    RingedSite.Hom.ringInverseImagePresheafUnit_isLocallyInjective f G h A
  letI : Presheaf.IsLocallySurjective X.smallEtaleTopology ι :=
    RingedSite.Hom.ringInverseImagePresheafUnit_isLocallySurjective f G h A
  let hRA : (SheafOfModules.restrictScalars.{u + 1} γ).IsRightAdjoint :=
    (SheafOfModules.ChangeOfRings.General.adjunction.{u + 1, u, u + 1, 0} γ).isRightAdjoint
  letI := hRA
  have he : exactFunctor (SheafOfModules.{u + 1} R)
      (SheafOfModules.{u + 1} (Sheaf.ringSheafOfComm.{u + 1, u + 1, u} S))
      (SheafOfModules.ChangeOfRings.extendScalars γ) :=
    SheafOfModules.ChangeOfRings.extendScalars_exact_of_presheaf_locally_flat.{u + 1, u, u + 1} ι γ β hsquare (by
      intro U
      refine ⟨(fun W _ => IsAffine W.left ∧ IsAffineOpen (SiteRestriction.etaleOpenImage W)),
        SiteRestriction.etale_affineImage_covering X U, ?_⟩
      rintro W g ⟨hW, himage⟩
      letI : IsAffine W.left := hW
      exact SiteRestriction.etaleImageLiftedRestriction_flat X W himage)
  exact @RingedSite.ToposHom.IsFlat.mk.{u + 1, u, u + 1, u, u + 1}
    (Etale.Small.liftedRingedSite X) (Zariski.Small.liftedRingedSite X)
    inferInstance inferInstance f.toToposHom hRA he

/-- The change from the small étale site to the Zariski site is flat; the
Zariski branch is the identity comparison. -/
theorem epsilon_isFlat (σ : SmallStandardTopology) (X : Scheme.{u}) :
    RingedSite.ToposHom.IsFlat.{u + 1, u, u + 1, u, u + 1} (epsilon σ X) := by
  cases σ with
  | zariski => exact epsilon_zariski_isFlat X
  | etale => exact epsilon_etale_structureMap_isFlat X

/-- Exactness identifies derived ε-inverse image with ordinary inverse image
on cohomology. No qcqs hypothesis on a scheme morphism is needed here. -/
theorem epsilon_pullback_exact (σ : SmallStandardTopology) (X : Scheme.{u}) :
    CategoryTheory.exactFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski X))
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ X))
      (epsilon σ X).modulePullback := by
  letI := epsilon_isFlat σ X
  exact RingedSite.ToposHom.IsFlat.pullback_exact (epsilon σ X)

/-- The actual small-site morphism used in the comparison square. -/
def smallMap (σ : SmallStandardTopology) {X S : Scheme.{u}} (f : X ⟶ S) :
    RingedSite.ToposHom (smallRingedSite σ X) (smallRingedSite σ S) := by
  cases σ
  · exact (liftSiteHom (Zariski.Small.ringedHom f)).toToposHom
  · exact (liftSiteHom (Etale.Small.ringedHom f)).toToposHom

/-- Lift both coefficients and module carriers by the explicit `ULift` maps. -/
def liftModulePresheaf {C : Type (u + 1)} [Category.{u} C]
    {R : Cᵒᵖ ⥤ RingCat.{u}} (M : _root_.PresheafOfModules.{u} R) :
    _root_.PresheafOfModules.{u + 1} (R ⋙ Site.ringUniverseLift.{u, u + 1}) where
  obj U := ModuleCat.of (ULift.{u + 1} (R.obj U)) (ULift.{u + 1} (M.obj U))
  map {U V} g := by
    let A := ModuleCat.of (ULift.{u + 1} (R.obj U)) (ULift.{u + 1} (M.obj U))
    let B := (ModuleCat.restrictScalars
      ((R ⋙ Site.ringUniverseLift.{u, u + 1}).map g).hom).obj
        (ModuleCat.of (ULift.{u + 1} (R.obj V)) (ULift.{u + 1} (M.obj V)))
    exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
      A.isAddCommGroup (@ModuleCat.isModule (ULift.{u + 1} (R.obj U)) _ A)
      B.isAddCommGroup
      (@ModuleCat.isModule ((R ⋙ Site.ringUniverseLift.{u, u + 1}).obj U) _ B) {
        toFun := fun x ↦ ULift.up (M.map g x.down)
        map_add' := fun x y ↦ congrArg ULift.up ((M.map g).hom.map_add x.down y.down)
        map_smul' := fun r x ↦ congrArg ULift.up (M.map_smul g r.down x.down) }
  map_id U := by
    ext x
    apply ULift.ext
    change M.map (𝟙 U) x.down = x.down
    simpa using congrArg (fun a ↦ a x.down) (M.map_id U)
  map_comp g h := by
    ext x
    exact congrArg ULift.up (M.map_comp_apply g h x.down)

/-- The explicit lift preserves the sheaf condition. -/
theorem liftModulePresheaf_isSheaf {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} R) :
    Presheaf.IsSheaf J (liftModulePresheaf M.val).presheaf := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget
    (J := J) (P' := (liftModulePresheaf M.val).presheaf)
    (CategoryTheory.forget AddCommGrpCat.{u + 1})).2
  apply (isSheaf_iff_isSheaf_of_type J _).2
  exact Presieve.isSheaf_comp_uliftFunctor J
    ((isSheaf_iff_isSheaf_of_type J _).1
      (Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf
        (CategoryTheory.forget AddCommGrpCat.{u}) M.isSheaf))

/-- The coefficient-and-carrier lift of a module sheaf, without choosing an
object from an equivalence of module categories. -/
def liftModule {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} R) :
    SheafOfModules.{u + 1}
      ((sheafCompose J Site.ringUniverseLift.{u, u + 1}).obj R) :=
  ⟨liftModulePresheaf M.val, liftModulePresheaf_isSheaf M⟩

/-- A module morphism lifts by applying `ULift.up` to its values. -/
def liftModuleHom {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} (g : M ⟶ N) : liftModule M ⟶ liftModule N where
  val := {
    app := fun U ↦ ModuleCat.ofHom {
      toFun := fun x ↦ ULift.up (g.val.app U x.down)
      map_add' := fun x y ↦ congrArg ULift.up ((g.val.app U).hom.map_add x.down y.down)
      map_smul' := fun r x ↦ congrArg ULift.up ((g.val.app U).hom.map_smul r.down x.down) }
    naturality := fun {U V} a ↦ by
      ext x
      exact congrArg ULift.up (_root_.PresheafOfModules.naturality_apply g.val a x.down) }

/-- Lifting a site direct image and restricting a lifted module have identical
underlying section functions. -/
def liftPushforwardUnderlying {A B : RingedSite.{u + 1, u, u}}
    (g : RingedSite.Hom A B) (M : RingedSite.ModuleCat.{u} A) :
    (Sheaf.InternalModule.ToInternal.underlying
      ((sheafCompose B.siteTopology Site.ringUniverseLift.{u, u + 1}).obj
        B.structureSheaf)).obj (liftModule (g.modulePushforward.obj M)) ⟶
      (liftSiteHom g).toToposHom.toTopos.pushforward.obj
        ((Sheaf.InternalModule.ToInternal.underlying
          ((sheafCompose A.siteTopology Site.ringUniverseLift.{u, u + 1}).obj
            A.structureSheaf)).obj (liftModule M)) :=
  ⟨{ app := fun _ ↦ TypeCat.ofHom (fun x ↦ x), naturality := fun _ _ _ ↦ by ext x; rfl }⟩

/-- Transport the identity on lifted sections through the specified direct-image
forgetful comparison. -/
def liftPushforwardMap {A B : RingedSite.{u + 1, u, u}}
    (g : RingedSite.Hom A B) (M : RingedSite.ModuleCat.{u} A) :=
  liftPushforwardUnderlying g M ≫
    (RingedSite.ToposHom.ModulePushforward.forgetIso (liftSiteHom g).toToposHom).inv.app
      (liftModule M)

/-- The lifted restriction identity is linear for the lifted map on functions. -/
theorem liftPushforwardMap_linear {A B : RingedSite.{u + 1, u, u}}
    (g : RingedSite.Hom A B) (M : RingedSite.ModuleCat.{u} A) :
    (∀ U (x y : (liftModule (g.modulePushforward.obj M)).val.obj U),
      Sheaf.InternalModule.underlyingApp _ (liftPushforwardMap g M) U (x + y) =
        Sheaf.InternalModule.underlyingApp _ (liftPushforwardMap g M) U x +
          Sheaf.InternalModule.underlyingApp _ (liftPushforwardMap g M) U y) ∧
    (∀ U (r : ((sheafCompose B.siteTopology Site.ringUniverseLift.{u, u + 1}).obj
        B.structureSheaf).obj.obj U)
        (x : (liftModule (g.modulePushforward.obj M)).val.obj U),
      Sheaf.InternalModule.underlyingApp _ (liftPushforwardMap g M) U (r • x) =
        r • Sheaf.InternalModule.underlyingApp _ (liftPushforwardMap g M) U x) := sorry

/-- The canonical coefficient-lift/direct-image comparison. -/
def liftPushforwardComparison {A B : RingedSite.{u + 1, u, u}}
    (g : RingedSite.Hom A B) (M : RingedSite.ModuleCat.{u} A) :
    liftModule (g.modulePushforward.obj M) ⟶
      (liftSiteHom g).toToposHom.modulePushforward.obj (liftModule M) :=
  Sheaf.InternalModule.homOfUnderlying
    ((sheafCompose B.siteTopology Site.ringUniverseLift.{u, u + 1}).obj B.structureSheaf)
    (M := liftModule (g.modulePushforward.obj M))
    (N := (liftSiteHom g).toToposHom.modulePushforward.obj (liftModule M))
    (liftPushforwardMap g M)
    (liftPushforwardMap_linear g M).1 (liftPushforwardMap_linear g M).2

/-- The associated module on the lifted ringed site still has exactly the
pullback-sections formula, with both rings and modules universe-lifted. -/
def associated (σ : SmallStandardTopology) (X : Scheme.{u}) (F : Scheme.QCoh X) :
    RingedSite.ModuleCat.{u + 1} (smallRingedSite σ X) := by
  cases σ
  · exact liftModule (small .zariski X F.obj)
  · exact liftModule (small .etale X F.obj)

/-- The associated-module map induced by an arbitrary quasi-coherent module
morphism, using the actual pullback-sections functor and coefficient lift. -/
def associatedMap (σ : SmallStandardTopology) (T : Scheme.{u})
    {F G : Scheme.QCoh T} (a : F ⟶ G) : associated σ T F ⟶ associated σ T G := by
  cases σ
  · exact liftModuleHom ⟨(Scheme.Modules.pullbackSectionsFunctor
      (SmallStandardTopology.toOver .zariski T)).map a.hom⟩
  · exact liftModuleHom ⟨(Scheme.Modules.pullbackSectionsFunctor
      (SmallStandardTopology.toOver .etale T)).map a.hom⟩

/-- Restriction of the associated module to open immersions is the same
pullback-sections rule. The map on the underlying sheaves is the identity. -/
def associatedUnitUnderlying (σ : SmallStandardTopology) (X : Scheme.{u})
    (F : Scheme.QCoh X) :
    (Sheaf.InternalModule.ToInternal.underlying
      (smallRingedSite .zariski X).structureSheaf).obj (associated .zariski X F) ⟶
      (epsilon σ X).toTopos.pushforward.obj
        ((Sheaf.InternalModule.ToInternal.underlying
          (smallRingedSite σ X).structureSheaf).obj (associated σ X F)) := by
  cases σ <;> exact 𝟙 _

/-- The underlying identity, transported through the specified forgetful
comparison for module direct image. -/
def associatedUnitMap (σ : SmallStandardTopology) (X : Scheme.{u})
    (F : Scheme.QCoh X) :
    (Sheaf.InternalModule.ToInternal.underlying
      (smallRingedSite .zariski X).structureSheaf).obj (associated .zariski X F) ⟶
      (Sheaf.InternalModule.ToInternal.underlying
        (smallRingedSite .zariski X).structureSheaf).obj
          ((epsilon σ X).modulePushforward.obj (associated σ X F)) :=
  associatedUnitUnderlying σ X F ≫
    (RingedSite.ToposHom.ModulePushforward.forgetIso (epsilon σ X)).inv.app
      (associated σ X F)

/-- The restriction identity is additive and linear for the map on functions. -/
theorem associatedUnitMap_linear (σ : SmallStandardTopology) (X : Scheme.{u})
    (F : Scheme.QCoh X) :
    (∀ U (x y : (associated .zariski X F).val.obj U),
      Sheaf.InternalModule.underlyingApp _ (associatedUnitMap σ X F) U (x + y) =
        Sheaf.InternalModule.underlyingApp _ (associatedUnitMap σ X F) U x +
          Sheaf.InternalModule.underlyingApp _ (associatedUnitMap σ X F) U y) ∧
    (∀ U (r : (smallRingedSite .zariski X).structureSheaf.obj.obj U)
        (x : (associated .zariski X F).val.obj U),
      Sheaf.InternalModule.underlyingApp _ (associatedUnitMap σ X F) U (r • x) =
        r • Sheaf.InternalModule.underlyingApp _ (associatedUnitMap σ X F) U x) := by
  let P := (epsilon σ X).toTopos.pushforward
  letI : Limits.PreservesFiniteProducts P :=
    LeftExactAdjunction.pushforwardPreservesFiniteProducts (epsilon σ X).toTopos
  letI : P.Braided := Functor.Braided.ofChosenFiniteProducts P
  -- The forget comparison has identity section functions; its transported
  -- operations use this product comparison, computed by its projections.
  have hμ (A B : Sheaf (smallRingedSite σ X).siteTopology (Type (u + 1)))
      (U : X.smallZariskiSiteᵒᵖ)
      (z : (MonoidalCategory.tensorObj (P.obj A) (P.obj B)).obj.obj U) :
      ((Functor.LaxMonoidal.μ P A B).hom.app U) z = z := by
    apply Prod.ext
    · exact congrArg (fun k => (k.hom.app U) z) (Functor.Monoidal.μ_fst P A B)
    · exact congrArg (fun k => (k.hom.app U) z) (Functor.Monoidal.μ_snd P A B)
  let A : Sheaf (smallRingedSite σ X).siteTopology (Type (u + 1)) :=
    (Sheaf.InternalModule.ToInternal.underlying
      (smallRingedSite σ X).structureSheaf).obj (associated σ X F)
  let R := RingedSite.Hom.underlyingStructureSheaf (smallRingedSite σ X)
  let d := (epsilon σ X).directStructureMap
  constructor
  · intro U x y
    let add : (associated .zariski X F).val.obj U →
        (associated .zariski X F).val.obj U → (associated .zariski X F).val.obj U :=
      fun a b ↦ a + b
    cases σ <;>
      change add x y = add
        (((Functor.LaxMonoidal.μ P A A).hom.app U) (x, y)).1
        (((Functor.LaxMonoidal.μ P A A).hom.app U) (x, y)).2
    all_goals rw [hμ]
  · intro U r x
    -- Compute the actual lifted coefficient map before the section action.
    have hr := congrArg (fun k => (k.hom.app U) r)
      (RingedSite.Hom.toToposHom_directStructureMap (epsilonSiteHom σ X))
    cases σ <;>
      change ULift.up (r.down • x.down) =
        ULift.up
          ((((Functor.LaxMonoidal.μ P R A).hom.app U)
            ((d.hom.app U) r, x)).1.down •
           (((Functor.LaxMonoidal.μ P R A).hom.app U)
            ((d.hom.app U) r, x)).2.down)
    all_goals rw [hμ]; exact congrArg (fun t => ULift.up (t.down • x.down)) hr.symm


/-- The associated-module unit, with the identity on sections as its data. -/
def associatedUnit (σ : SmallStandardTopology) (X : Scheme.{u}) (F : Scheme.QCoh X) :
    associated .zariski X F ⟶ (epsilon σ X).modulePushforward.obj (associated σ X F) :=
  Sheaf.InternalModule.homOfUnderlying (smallRingedSite .zariski X).structureSheaf
    (M := associated .zariski X F)
    (N := (epsilon σ X).modulePushforward.obj (associated σ X F))
    (associatedUnitMap σ X F)
    (associatedUnitMap_linear σ X F).1 (associatedUnitMap_linear σ X F).2

/-- Restriction of the associated module to Zariski objects is the specified
identity on lifted sections. This does not assert that its adjoint transpose
is invertible: direct image along ε need not reflect isomorphisms. -/
theorem associatedUnit_isIso (σ : SmallStandardTopology) (X : Scheme.{u}) (F : Scheme.QCoh X) :
    IsIso (associatedUnit σ X F) := by
  haveI : IsIso (associatedUnitUnderlying σ X F) := by
    cases σ <;> change IsIso (𝟙 _) <;> infer_instance
  haveI : IsIso (associatedUnitMap σ X F) := by
    dsimp only [associatedUnitMap]
    infer_instance
  haveI h (U : X.smallZariskiSiteᵒᵖ) : IsIso ((associatedUnit σ X F).val.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (ConcreteCategory.isIso_iff_bijective
      ((associatedUnitMap σ X F).hom.app U)).mp inferInstance
  let e := PresheafOfModules.isoMk
    (fun U ↦ asIso ((associatedUnit σ X F).val.app U))
    (fun {_ _} a ↦ (associatedUnit σ X F).val.naturality a)
  haveI : IsIso ((SheafOfModules.forget _).map (associatedUnit σ X F)) := by
    change IsIso e.hom
    infer_instance
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

/-- The specified adjoint of the sections identity is the canonical comparison
ε_X^* F ⟶ Fᵃ, with F represented on the small Zariski site. -/
def associatedPullbackComparison (σ : SmallStandardTopology) (X : Scheme.{u})
    (F : Scheme.QCoh X) :
    (epsilon σ X).modulePullback.obj (associated .zariski X F) ⟶ associated σ X F :=
  ((epsilon σ X).moduleAdjunction.homEquiv _ _).symm (associatedUnit σ X F)

/-- The pullback comparison is characterized by the specified identity on
lifted sections, rather than by an arbitrary isomorphism of its endpoints. -/
@[simp] theorem associatedPullbackComparison_transpose (σ : SmallStandardTopology)
    (X : Scheme.{u}) (F : Scheme.QCoh X) :
    ((epsilon σ X).moduleAdjunction.homEquiv _ _)
      (associatedPullbackComparison σ X F) = associatedUnit σ X F :=
  Equiv.apply_symm_apply _ _

/-- Quasi-coherence makes the specified pullback comparison invertible. -/
theorem associatedPullbackComparison_isIso (σ : SmallStandardTopology) (X : Scheme.{u})
    (F : Scheme.QCoh X) : IsIso (associatedPullbackComparison σ X F) := sorry

/-- The canonical associated-module isomorphism uses only the unique inverse
of the previously specified comparison (D1). -/
def associatedPullbackIso (σ : SmallStandardTopology) (X : Scheme.{u})
    (F : Scheme.QCoh X) :
    (epsilon σ X).modulePullback.obj (associated .zariski X F) ≅ associated σ X F := by
  letI := associatedPullbackComparison_isIso σ X F
  exact asIso (associatedPullbackComparison σ X F)

/-- B1's specified sectionwise base-change morphism in the lifted presentation. -/
def b1Comparison (σ : SmallStandardTopology) {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (F : Scheme.QCoh X) :
    associated σ S ((Scheme.QCoh.pushforward f).obj F) ⟶
      (smallMap σ f).modulePushforward.obj (associated σ X F) := by
  cases σ
  · exact liftModuleHom (smallPushforwardComparison .zariski f F).hom ≫
      liftPushforwardComparison (Zariski.Small.ringedHom f) (small .zariski X F.obj)
  · exact liftModuleHom (smallPushforwardComparison .etale f F).hom ≫
      liftPushforwardComparison (Etale.Small.ringedHom f) (small .etale X F.obj)

/-- On sites, changing topology commutes with fibre-product pullback. Both
composites use the same chosen fibre product and the same projections. -/
def epsilonBaseSquare {X S : Scheme.{u}} (f : X ⟶ S) :
    SiteRestriction.smallZariskiToSmallEtale S ⋙ smallEtalePullback f ≅
      smallZariskiPullback f ⋙ SiteRestriction.smallZariskiToSmallEtale X :=
  Iso.refl _

/-- The direct-image square is restriction along the same fibre-product
functor. No choice of a natural automorphism is involved. -/
def epsilonSquareUnderlying (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) :
    ((epsilon σ X).comp (smallMap .zariski f)).toTopos.pushforward ≅
      ((smallMap σ f).comp (epsilon σ S)).toTopos.pushforward := by
  cases σ <;> exact Iso.refl _

/-- The identity comparison of restrictions respects the maps on functions. -/
theorem epsilonSquare_comm (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) :
    ((epsilon σ X).comp (smallMap .zariski f)).directStructureMap ≫
        (MorphismOfTopoiIn.ringDirectImageNatTrans
          (f := ((epsilon σ X).comp (smallMap .zariski f)).toTopos)
          (g := ((smallMap σ f).comp (epsilon σ S)).toTopos)
          (epsilonSquareUnderlying σ f).hom).app
            (smallRingedSite σ X).structureSheaf =
      ((smallMap σ f).comp (epsilon σ S)).directStructureMap := sorry

/-- The canonical invertible 2-cell ε_X followed by f_Zar equals f_small
followed by ε_S, including its structure-sheaf compatibility. -/
def epsilonSquare (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) :
    RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
      ((epsilon σ X).comp (smallMap .zariski f))
      ((smallMap σ f).comp (epsilon σ S)) where
  homIso := epsilonSquareUnderlying σ f
  comm := epsilonSquare_comm σ f

/-- The ordinary pullback square is the conjugate of the specified direct-image
2-cell under the module adjunctions. -/
def pullbackSquare (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) :
    (epsilon σ S).modulePullback ⋙ (smallMap σ f).modulePullback ≅
      (smallMap .zariski f).modulePullback ⋙ (epsilon σ X).modulePullback :=
  (RingedSite.ToposHom.modulePullbackCompIso (smallMap σ f) (epsilon σ S)).symm ≪≫
    (RingedSite.ToposHom.modulePullbackIsoOfTwoIso (epsilonSquare σ f)).symm ≪≫
      RingedSite.ToposHom.modulePullbackCompIso (epsilon σ X) (smallMap .zariski f)

/-- The underived mate of the same specified square and module adjunctions. -/
def ordinaryMate (σ : SmallStandardTopology) {X S : Scheme.{u}} (f : X ⟶ S) :
    (smallMap .zariski f).modulePushforward ⋙ (epsilon σ S).modulePullback ⟶
      (epsilon σ X).modulePullback ⋙ (smallMap σ f).modulePushforward :=
  CategoryTheory.DerivedBaseChange.map (smallMap .zariski f).moduleAdjunction
    (smallMap σ f).moduleAdjunction (pullbackSquare σ f)

/-- The ordinary mate in the associated-module coordinates of B1. -/
def ordinaryMateOnAssociated (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh X) :
    associated σ S ((Scheme.QCoh.pushforward f).obj F) ⟶
      (smallMap σ f).modulePushforward.obj (associated σ X F) :=
  (associatedPullbackIso σ S ((Scheme.QCoh.pushforward f).obj F)).inv ≫
    (epsilon σ S).modulePullback.map (b1Comparison .zariski f F) ≫
      (ordinaryMate σ f).app (associated .zariski X F) ≫
        (smallMap σ f).modulePushforward.map (associatedPullbackIso σ X F).hom

/-- Zero-degree compatibility: the ordinary mate recovers B1's actual map,
after the specified associated-module and coefficient comparisons. -/
theorem ordinaryMateOnAssociated_eq_b1Comparison (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh X) : ordinaryMateOnAssociated σ f F = b1Comparison σ f F := sorry

/-- Forget only the universe lift of coefficient rings. Module carriers and
all section functions stay unchanged; a scalar r acts through ULift.up r. -/
def lowerModulePresheaf {C : Type (u + 1)} [Category.{u} C]
    {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : _root_.PresheafOfModules.{u + 1}
      (R ⋙ Site.ringUniverseLift.{u, u + 1})) :
    _root_.PresheafOfModules.{u + 1} R where
  obj U := (ModuleCat.restrictScalars
    (ULift.ringEquiv.symm.toRingHom : R.obj U →+* ULift.{u + 1} (R.obj U))).obj
      (M.obj U)
  map {U V} g := by
    let A := (ModuleCat.restrictScalars
      (ULift.ringEquiv.symm.toRingHom : R.obj U →+* ULift.{u + 1} (R.obj U))).obj
        (M.obj U)
    let B := (ModuleCat.restrictScalars (R.map g).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv.symm.toRingHom : R.obj V →+* ULift.{u + 1} (R.obj V))).obj
          (M.obj V))
    exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
      A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
        toFun := fun x ↦ M.map g x
        map_add' := fun x y ↦ (M.map g).hom.map_add x y
        map_smul' := fun r x ↦ M.map_smul g (ULift.up r) x }
  map_id U := by
    ext x
    exact congrArg (fun a ↦ a x) (M.map_id U)
  map_comp g h := by
    ext x
    exact M.map_comp_apply g h x

/-- Coefficient restriction preserves the underlying sheaf, literally. -/
def lowerModule {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u + 1}
      ((sheafCompose J Site.ringUniverseLift.{u, u + 1}).obj R)) :
    SheafOfModules.{u + 1} R :=
  ⟨lowerModulePresheaf M.val, M.isSheaf⟩

/-- The functor forgetting the lift of coefficient rings, with the identity
section functions on morphisms. -/
def lowerModuleFunctor {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{u + 1}
      ((sheafCompose J Site.ringUniverseLift.{u, u + 1}).obj R) ⥤
        SheafOfModules.{u + 1} R where
  obj := lowerModule
  map {M N} g := { val := {
    app := fun U ↦
      let A := (lowerModule M).val.obj U
      let B := (lowerModule N).val.obj U
      @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
        A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
          toFun := fun x ↦ g.val.app U x
          map_add' := fun x y ↦ (g.val.app U).hom.map_add x y
          map_smul' := fun r x ↦ (g.val.app U).hom.map_smul (ULift.up r) x }
    naturality := fun {U V} a ↦ by
      ext x
      exact _root_.PresheafOfModules.naturality_apply g.val a x } }
  map_id M := by
    ext U x
    rfl
  map_comp g h := by
    ext U x
    rfl

/-- Return from B2's lifted coefficient presentation to the coefficient
presentation of the legacy higher-direct-image interface. -/
def lowerCoefficients (τ : SmallStandardTopology) (T : Scheme.{u}) :
    RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T) ⥤
      SheafOfModules.{u + 1} (smallStructureSheaf τ T) := by
  cases τ
  · exact lowerModuleFunctor (smallStructureSheaf .zariski T)
  · exact lowerModuleFunctor (smallStructureSheaf .etale T)

/-- Original-coefficient site direct image, with the same carrier universe
as coefficient descent. -/
abbrev originalPushforward (σ : SmallStandardTopology) {T S : Scheme.{u}} (f : T ⟶ S) :
    SheafOfModules.{u + 1} (smallStructureSheaf σ T) ⥤
      SheafOfModules.{u + 1} (smallStructureSheaf σ S) := by
  cases σ
  · exact (Zariski.Small.ringedHom f).modulePushforward
  · exact (Etale.Small.ringedHom f).modulePushforward

instance originalPushforward_additive (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) : (originalPushforward σ f).Additive := by
  cases σ <;> dsimp only [originalPushforward] <;> infer_instance

/-- The original coefficient category in the legacy interface has resolutions. -/
instance originalCoefficients_hasInjectiveResolutions (σ : SmallStandardTopology)
    (T : Scheme.{u}) : HasInjectiveResolutions
      (SheafOfModules.{u + 1} (smallStructureSheaf σ T)) := by
  cases σ
  · exact Zariski.Small.moduleCatHasInjectiveResolutions T
  · exact Etale.Small.moduleCatHasInjectiveResolutions T

/-- The lifted coefficient category has resolutions in its actual carrier universe. -/
theorem liftedCoefficients_hasInjectiveResolutions (σ : SmallStandardTopology)
    (T : Scheme.{u}) : HasInjectiveResolutions
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)) := by
  letI := SheafOfModules.LargeSite.enoughInjectives
    (smallRingedSite σ T).siteTopology (smallRingedSite σ T).structureSheaf
  infer_instance

/-- Forget original coefficients while retaining the large section universe.
The internal-module forgetful API only allows equal coefficient/carrier universes. -/
abbrev originalUnderlying (σ : SmallStandardTopology) (S : Scheme.{u}) :=
  SheafOfModules.toSheaf.{u + 1} (smallStructureSheaf σ S) ⋙
    sheafCompose (σ.topology S) (CategoryTheory.forget AddCommGrpCat.{u + 1})

/-- The underlying square is the specified topos forgetful comparison.
Coefficient restriction changes no section functions. -/
def lowerPushforwardUnderlyingIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) :
    ((smallMap σ f).modulePushforward ⋙ lowerCoefficients σ S) ⋙
        originalUnderlying σ S ≅
      (lowerCoefficients σ T ⋙ originalPushforward σ f) ⋙ originalUnderlying σ S := by
  cases σ
  · exact RingedSite.ToposHom.ModulePushforward.forgetIso (smallMap .zariski f)
  · exact RingedSite.ToposHom.ModulePushforward.forgetIso (smallMap .etale f)

/-- The same underlying component, with its bundled module codomain retained
so that addition and scalar actions use the original coefficient module. -/
def lowerPushforwardUnderlyingApp (σ : SmallStandardTopology) {T S : Scheme.{u}}
    (f : T ⟶ S) (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T))
    (U : (SmallStandardTopology.site σ S)ᵒᵖ) :
    ((lowerCoefficients σ S).obj ((smallMap σ f).modulePushforward.obj M)).val.obj U →
      ((originalPushforward σ f).obj ((lowerCoefficients σ T).obj M)).val.obj U :=
  ((lowerPushforwardUnderlyingIso σ f).hom.app M).hom.app U

/-- Linearity of the specified forgetful section comparison, with scalars
restricted along the coefficient lift. -/
theorem lowerPushforwardUnderlyingIso_linear (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) :
    (∀ M U (x y : (((smallMap σ f).modulePushforward ⋙
        lowerCoefficients σ S).obj M).val.obj U),
      lowerPushforwardUnderlyingApp σ f M U (x + y) =
      lowerPushforwardUnderlyingApp σ f M U x +
      lowerPushforwardUnderlyingApp σ f M U y) ∧
    (∀ M U (r : (smallStructureSheaf σ S).obj.obj U)
        (x : (((smallMap σ f).modulePushforward ⋙ lowerCoefficients σ S).obj M).val.obj U),
      lowerPushforwardUnderlyingApp σ f M U (r • x) =
      r • lowerPushforwardUnderlyingApp σ f M U x) := by
  sorry

/-- Descent of topos direct image to the original site coefficients. Both
section maps are those of `forgetIso`; no isomorphism is chosen. -/
def lowerPushforwardIso (σ : SmallStandardTopology) {T S : Scheme.{u}} (f : T ⟶ S) :
    (smallMap σ f).modulePushforward ⋙ lowerCoefficients σ S ≅
      lowerCoefficients σ T ⋙ originalPushforward σ f :=
  NatIso.ofComponents (fun M ↦
    (SheafOfModules.fullyFaithfulForget (smallStructureSheaf σ S)).preimageIso
      (PresheafOfModules.isoMk (fun U ↦ LinearEquiv.toModuleIso {
        ((((sheafToPresheaf (σ.topology S) (Type (u + 1))).mapIso
          ((lowerPushforwardUnderlyingIso σ f).app M)).app U).toEquiv) with
        map_add' := (lowerPushforwardUnderlyingIso_linear σ f).1 M U
        map_smul' := (lowerPushforwardUnderlyingIso_linear σ f).2 M U })
        (by
          intro U V a
          ext x
          exact congrArg (fun t ↦ t x)
            (((lowerPushforwardUnderlyingIso σ f).hom.app M).hom.naturality a))))
    (by
      intro M N a
      ext U x
      exact congrArg (fun t ↦ t.hom.app U x)
        ((lowerPushforwardUnderlyingIso σ f).hom.naturality a))

@[simp] theorem lowerPushforwardIso_hom_app (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S)
    (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T))
    (U : (SmallStandardTopology.site σ S)ᵒᵖ)
    (x : ((lowerCoefficients σ S).obj ((smallMap σ f).modulePushforward.obj M)).val.obj U) :
    ((lowerPushforwardIso σ f).hom.app M).val.app U x =
      ((lowerPushforwardUnderlyingIso σ f).hom.app M).hom.app U x := rfl

@[simp] theorem lowerPushforwardIso_inv_app (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S)
    (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T))
    (U : (SmallStandardTopology.site σ S)ᵒᵖ)
    (x : ((originalPushforward σ f).obj ((lowerCoefficients σ T).obj M)).val.obj U) :
    ((lowerPushforwardIso σ f).inv.app M).val.app U x =
      ((lowerPushforwardUnderlyingIso σ f).inv.app M).hom.app U x := rfl

/-- Naturality holds for arbitrary modules on the lifted site. -/
theorem lowerPushforwardIso_naturality (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S)
    {M N : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)} (a : M ⟶ N) :
    (lowerCoefficients σ S).map ((smallMap σ f).modulePushforward.map a) ≫
        (lowerPushforwardIso σ f).hom.app N =
      (lowerPushforwardIso σ f).hom.app M ≫
        (originalPushforward σ f).map ((lowerCoefficients σ T).map a) :=
  (lowerPushforwardIso σ f).hom.naturality a

/-- Inverse coefficient change of a presheaf, by restriction along `down`. -/
def raiseModulePresheaf {C : Type (u + 1)} [Category.{u} C]
    {R : Cᵒᵖ ⥤ RingCat.{u}} (M : _root_.PresheafOfModules.{u + 1} R) :
    _root_.PresheafOfModules.{u + 1} (R ⋙ Site.ringUniverseLift.{u, u + 1}) where
  obj U := (ModuleCat.restrictScalars
    (ULift.ringEquiv.toRingHom : ULift.{u + 1} (R.obj U) →+* R.obj U)).obj (M.obj U)
  map {U V} g := by
    let A := (ModuleCat.restrictScalars
      (ULift.ringEquiv.toRingHom : ULift.{u + 1} (R.obj U) →+* R.obj U)).obj (M.obj U)
    let B := (ModuleCat.restrictScalars
      ((R ⋙ Site.ringUniverseLift.{u, u + 1}).map g).hom).obj
        ((ModuleCat.restrictScalars
          (ULift.ringEquiv.toRingHom : ULift.{u + 1} (R.obj V) →+* R.obj V)).obj (M.obj V))
    exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
      A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
        toFun := fun x ↦ M.map g x
        map_add' := fun x y ↦ (M.map g).hom.map_add x y
        map_smul' := fun r x ↦ M.map_smul g r.down x }
  map_id U := by ext x; exact congrArg (fun a ↦ a x) (M.map_id U)
  map_comp g h := by ext x; exact M.map_comp_apply g h x

/-- The inverse coefficient change keeps sections and restricts scalars along
`ULift.down`. It does not enlarge module carriers. -/
def raiseModuleFunctor {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{u + 1} R ⥤ SheafOfModules.{u + 1}
      ((sheafCompose J Site.ringUniverseLift.{u, u + 1}).obj R) where
  obj M := ⟨raiseModulePresheaf M.val, M.isSheaf⟩
  map {M N} g := { val := {
    app U := by
      let A := (raiseModulePresheaf M.val).obj U
      let B := (raiseModulePresheaf N.val).obj U
      exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
        A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
          toFun := fun x ↦ g.val.app U x
          map_add' := fun x y ↦ (g.val.app U).hom.map_add x y
          map_smul' := fun r x ↦ (g.val.app U).hom.map_smul r.down x }
    naturality := fun a ↦ by
      ext x
      exact _root_.PresheafOfModules.naturality_apply g.val a x } }
  map_id M := by ext U x; rfl
  map_comp g h := by ext U x; rfl

/-- Coefficient descent is an equivalence, with both directions specified by
restriction of scalars and identity functions on sections. -/
def lowerModuleEquivalence {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{u + 1}
      ((sheafCompose J Site.ringUniverseLift.{u, u + 1}).obj R) ≌
        SheafOfModules.{u + 1} R where
  functor := lowerModuleFunctor R
  inverse := raiseModuleFunctor R
  unitIso := NatIso.ofComponents (fun M ↦ {
    hom := { val := {
      app U := by
        let A := M.val.obj U
        let B := ((raiseModuleFunctor R).obj ((lowerModuleFunctor R).obj M)).val.obj U
        exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
          A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
            toFun := fun x ↦ x
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    inv := { val := {
      app U := by
        let A := ((raiseModuleFunctor R).obj ((lowerModuleFunctor R).obj M)).val.obj U
        let B := M.val.obj U
        exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
          A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
            toFun := fun x ↦ x
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    hom_inv_id := by ext U x; rfl
    inv_hom_id := by ext U x; rfl }) (by intros; ext U x; rfl)
  counitIso := NatIso.ofComponents (fun M ↦ {
    hom := { val := {
      app U := by
        let A := ((lowerModuleFunctor R).obj ((raiseModuleFunctor R).obj M)).val.obj U
        let B := M.val.obj U
        exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
          A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
            toFun := fun x ↦ x
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    inv := { val := {
      app U := by
        let A := M.val.obj U
        let B := ((lowerModuleFunctor R).obj ((raiseModuleFunctor R).obj M)).val.obj U
        exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
          A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
            toFun := fun x ↦ x
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
      naturality := by intros; ext x; rfl } }
    hom_inv_id := by ext U x; rfl
    inv_hom_id := by ext U x; rfl }) (by intros; ext U x; rfl)
  functor_unitIso_comp M := by ext U x; rfl

instance lowerCoefficients_additive (τ : SmallStandardTopology) (T : Scheme.{u}) :
    (lowerCoefficients τ T).Additive where
  map_add := by cases τ <;> intros <;> ext U x <;> rfl

/-- Descent of coefficients is exact: its explicit inverse gives an equivalence. -/
theorem lowerCoefficients_preservesHomology (τ : SmallStandardTopology) (T : Scheme.{u}) :
    (lowerCoefficients τ T).PreservesHomology := by
  cases τ
  · let e := lowerModuleEquivalence (smallStructureSheaf .zariski T)
    change e.functor.PreservesHomology
    infer_instance
  · let e := lowerModuleEquivalence (smallStructureSheaf .etale T)
    change e.functor.PreservesHomology
    infer_instance

/-- The explicit coefficient equivalence preserves injective objects. -/
theorem lowerCoefficients_preservesInjectives (τ : SmallStandardTopology) (T : Scheme.{u}) :
    (lowerCoefficients τ T).PreservesInjectiveObjects := by
  cases τ
  · let e := lowerModuleEquivalence (smallStructureSheaf .zariski T)
    change e.functor.PreservesInjectiveObjects
    infer_instance
  · let e := lowerModuleEquivalence (smallStructureSheaf .etale T)
    change e.functor.PreservesInjectiveObjects
    infer_instance

/-- Descend a supplied resolution degreewise. Its augmentation is the actual
image of the supplied augmentation, using the canonical single-complex map. -/
def lowerCoefficientsResolution (τ : SmallStandardTopology) (T : Scheme.{u})
    {M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)}
    (I : InjectiveResolution M) : InjectiveResolution ((lowerCoefficients τ T).obj M) := by
  let L := lowerCoefficients τ T
  letI := lowerCoefficients_preservesHomology τ T
  letI := lowerCoefficients_preservesInjectives τ T
  exact {
    cocomplex := (L.mapHomologicalComplex _).obj I.cocomplex
    injective n := L.injective_obj_of_injective (I.injective n)
    ι := (HomologicalComplex.singleMapHomologicalComplex L _ 0).inv.app M ≫
      (L.mapHomologicalComplex _).map I.ι
    quasiIso := by
      haveI := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι L
      exact _root_.quasiIso_comp _ _ }

set_option backward.isDefEq.respectTransparency false in
/-- Descend an actual morphism of resolutions, retaining its augmentation square. -/
def lowerCoefficientsResolutionHom (σ : SmallStandardTopology) (T : Scheme.{u})
    {M N : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)} {a : M ⟶ N}
    {I : InjectiveResolution M} {J : InjectiveResolution N}
    (φ : InjectiveResolution.Hom I J a) :
    InjectiveResolution.Hom (lowerCoefficientsResolution σ T I)
      (lowerCoefficientsResolution σ T J) ((lowerCoefficients σ T).map a) where
  hom := ((lowerCoefficients σ T).mapHomologicalComplex _).map φ.hom
  ι_f_zero_comp_hom_f_zero := by
    let L := lowerCoefficients σ T
    let e := HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℕ) 0
    have comm : I.ι.f 0 ≫ φ.hom.f 0 = a ≫ J.ι.f 0 := by
      simpa using φ.ι_f_zero_comp_hom_f_zero
    change (e.inv.app M).f 0 ≫ L.map (I.ι.f 0) ≫ L.map (φ.hom.f 0) =
      L.map a ≫ (e.inv.app N).f 0 ≫ L.map (J.ι.f 0)
    erw [← L.map_comp, comm, L.map_comp]
    have hn := HomologicalComplex.congr_hom (e.inv.naturality a) 0
    change L.map a ≫ (e.inv.app N).f 0 = (e.inv.app M).f 0 ≫ L.map a at hn
    calc
      _ = ((e.inv.app M).f 0 ≫ L.map a) ≫ L.map (J.ι.f 0) :=
        (Category.assoc _ _ _).symm
      _ = (L.map a ≫ (e.inv.app N).f 0) ≫ L.map (J.ι.f 0) :=
        congrArg (fun k ↦ k ≫ L.map (J.ι.f 0)) hn.symm
      _ = _ := Category.assoc _ _ _

/-- Homology commutes with the specified coefficient descent, for actual
complexes rather than a choice from an existence statement. -/
def lowerCoefficientsHomologyIso (τ : SmallStandardTopology) (T : Scheme.{u})
    (K : CochainComplex (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) ℤ)
    (i : ℤ) :
    (lowerCoefficients τ T).obj (K.homology i) ≅
      (((lowerCoefficients τ T).mapHomologicalComplex _).obj K).homology i := by
  letI := lowerCoefficients_preservesHomology τ T
  exact ((K.sc i).mapHomologyIso (lowerCoefficients τ T)).symm

/-- Naturality of coefficient descent is the naturality of the actual
short-complex homology comparison. -/
theorem lowerCoefficientsHomologyIso_naturality (τ : SmallStandardTopology) (T : Scheme.{u})
    {K L : CochainComplex (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) ℤ}
    (a : K ⟶ L) (i : ℤ) :
    (lowerCoefficients τ T).map (HomologicalComplex.homologyMap a i) ≫
      (lowerCoefficientsHomologyIso τ T L i).hom =
    (lowerCoefficientsHomologyIso τ T K i).hom ≫
      HomologicalComplex.homologyMap
        (((lowerCoefficients τ T).mapHomologicalComplex _).map a) i := by
  letI := lowerCoefficients_preservesHomology τ T
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ i).map a) (lowerCoefficients τ T)

section Derived

open RingedSite.ToposHom

/-- Cell replacements supply existence for the specified pullback, including
the composite morphism used below. -/
theorem hasPullbackDerived {A B : RingedSite.{u + 1, u, u + 1}}
    [A.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{u + 1})]
    [B.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{u + 1})]
    (g : RingedSite.ToposHom A B) :
    HasModulePullbackDerived g := by
  let M := DerivedPullbackCellModel.pullbackModel g
  letI := M.isLeftDerived
  exact Functor.HasLeftDerivedFunctor.mk' (LF := M.functor) (α := M.counit)

/-- The derived inverse image along ε, using the proved cell-model existence. -/
abbrev epsilonDerivedPullback (σ : SmallStandardTopology) (X : Scheme.{u}) :=
  letI := hasPullbackDerived.{u} (epsilon σ X)
  (epsilon σ X).modulePullbackDerived

/-- The derived inverse image along the small-site map. -/
abbrev smallDerivedPullback (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) :=
  letI := hasPullbackDerived.{u} (smallMap σ f)
  (smallMap σ f).modulePullbackDerived

variable (σ : SmallStandardTopology) {X S : Scheme.{u}} (f : X ⟶ S)

/-- The derived square uses the canonical composition comparisons, constructed
from the derived counits and the cell-model universal extension maps. -/
def derivedPullbackSquare :
    epsilonDerivedPullback σ S ⋙ smallDerivedPullback σ f ≅
      smallDerivedPullback .zariski f ⋙
        epsilonDerivedPullback σ X := by
  letI := hasPullbackDerived.{u} (epsilon σ S)
  letI := hasPullbackDerived.{u} (epsilon σ X)
  letI := hasPullbackDerived.{u} (smallMap σ f)
  letI := hasPullbackDerived.{u} (smallMap .zariski f)
  letI := hasPullbackDerived.{u} ((epsilon σ X).comp (smallMap .zariski f))
  exact DerivedPullbackComposition.compComparisonIso (smallMap σ f) (epsilon σ S)
      ((epsilon σ X).comp (smallMap .zariski f))
      (RingedSite.ToposHom.modulePullbackIsoOfTwoIso (epsilonSquare σ f) ≪≫
        RingedSite.ToposHom.modulePullbackCompIso (smallMap σ f) (epsilon σ S)) ≪≫
    (DerivedPullbackComposition.compComparisonIso (epsilon σ X) (smallMap .zariski f)
      ((epsilon σ X).comp (smallMap .zariski f))
      (RingedSite.ToposHom.modulePullbackCompIso
        (epsilon σ X) (smallMap .zariski f))).symm

/-- K-injective replacements supply the right-derived direct image. -/
theorem hasPushforwardDerived {A B : RingedSite.{u + 1, u, u + 1}}
    [A.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{u + 1})]
    [B.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{u + 1})]
    (g : RingedSite.ToposHom A B) :
    HasModulePushforwardDerived g :=
  modulePushforwardToDerived.hasRightDerived g

/-- The direct-image model uses K-injective existence, with no caller data. -/
abbrev smallDerivedPushforward (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) :=
  letI := hasPushforwardDerived.{u} (smallMap σ f)
  (smallMap σ f).modulePushforwardDerived

/-- The derived adjunction attached to the specified geometric module adjunction. -/
def smallDerivedAdjunction (σ : SmallStandardTopology)
    {X S : Scheme.{u}} (f : X ⟶ S) :
    smallDerivedPullback σ f ⊣ smallDerivedPushforward σ f := by
  letI := hasPullbackDerived.{u} (smallMap σ f)
  letI := hasPushforwardDerived.{u} (smallMap σ f)
  letI := hasModuleDerivedAdjunction_of_isGrothendieckAbelian (smallMap σ f)
  exact (smallMap σ f).moduleDerivedAdjunction

/-- The canonical mate ε_S^* Rf_* ⟶ Rf_small,* ε_X^*.
The inverse images here are left derived; exactness of ε identifies them
with ordinary inverse image when passing to cohomology. -/
def derivedMate :
    smallDerivedPushforward .zariski f ⋙
        epsilonDerivedPullback σ S ⟶
      epsilonDerivedPullback σ X ⋙
        smallDerivedPushforward σ f :=
  CategoryTheory.DerivedBaseChange.map
    (smallDerivedAdjunction .zariski f)
    (smallDerivedAdjunction σ f) (derivedPullbackSquare σ f)

/-- Transposition of the specified mate is the square comparison followed by
the direct-image adjunction counit. -/
theorem derivedMate_spec (K : RingedSite.Hom.ModuleDerived.{u + 1} (smallRingedSite .zariski X)) :
    (((smallDerivedAdjunction σ f).homEquiv _ _).symm
        ((derivedMate σ f).app K)) =
      (derivedPullbackSquare σ f).hom.app
          ((smallDerivedPushforward .zariski f).obj K) ≫
        (epsilonDerivedPullback σ X).map
          ((smallDerivedAdjunction .zariski f).counit.app K) :=
  CategoryTheory.DerivedBaseChange.map_spec
    (smallDerivedAdjunction .zariski f)
    (smallDerivedAdjunction σ f) (derivedPullbackSquare σ f) K

attribute [local instance] RingedSite.ToposHom.modulePullback_additive
  RingedSite.ToposHom.modulePushforward_additive

/-- Degreewise direct image on the homotopy category. -/
abbrev smallPushforwardHomotopy (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S) :=
  (smallMap τ g).modulePushforward.mapHomotopyCategory (ComplexShape.up ℤ)

/-- Apply the ordinary mate degreewise, using the canonical composition
identifications of the homotopy functors. -/
def ordinaryHomotopyMate :
    smallPushforwardHomotopy .zariski f ⋙ (epsilon σ S).modulePullbackHomotopy ⟶
      (epsilon σ X).modulePullbackHomotopy ⋙ smallPushforwardHomotopy σ f := by
  letI := modulePushforward_additive (smallMap .zariski f)
  letI := modulePushforward_additive (smallMap σ f)
  letI := modulePullback_additive (epsilon σ S)
  letI := modulePullback_additive (epsilon σ X)
  exact (Functor.mapHomotopyCategoryCompIso
    (Iso.refl ((smallMap .zariski f).modulePushforward ⋙
      (epsilon σ S).modulePullback)) (ComplexShape.up ℤ)).hom ≫
    (ordinaryMate σ f).mapHomotopyCategory (ComplexShape.up ℤ) ≫
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl ((epsilon σ X).modulePullback ⋙
          (smallMap σ f).modulePushforward)) (ComplexShape.up ℤ)).inv

/-- The specified derived-pullback counit at a homotopy complex. -/
def epsilonDerivedCounit (τ : SmallStandardTopology) (T : Scheme.{u})
    (K : RingedSite.Hom.ModuleHomotopy.{u + 1} (smallRingedSite .zariski T)) :
    (epsilonDerivedPullback τ T).obj
        ((RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T)).obj K) ⟶
      (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ T)).obj
        ((epsilon τ T).modulePullbackHomotopy.obj K) := by
  letI := hasPullbackDerived.{u} (epsilon τ T)
  exact ((modulePullbackToDerived (epsilon τ T)).totalLeftDerivedCounit
    (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T))
    (RingedSite.Hom.ModuleQis.{u + 1} (smallRingedSite .zariski T))).app K

/-- The specified right-derived direct-image unit at a homotopy complex. -/
def smallDerivedUnit (τ : SmallStandardTopology) {T S : Scheme.{u}} (g : T ⟶ S)
    (K : RingedSite.Hom.ModuleHomotopy.{u + 1} (smallRingedSite τ T)) :
    (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ S)).obj
        ((smallPushforwardHomotopy τ g).obj K) ⟶
      (smallDerivedPushforward τ g).obj
        ((RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ T)).obj K) := by
  letI := hasPushforwardDerived.{u} (smallMap τ g)
  exact ((modulePushforwardToDerived (smallMap τ g)).totalRightDerivedUnit
    (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ T))
    (RingedSite.Hom.ModuleQis.{u + 1} (smallRingedSite τ T))).app K

/-- First pass to the right-derived direct image and then take the derived mate. -/
def derivedComparisonPath
    (K : RingedSite.Hom.ModuleHomotopy.{u + 1} (smallRingedSite .zariski X)) :=
  (epsilonDerivedPullback σ S).map (smallDerivedUnit .zariski f K) ≫
    (derivedMate σ f).app
      ((RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski X)).obj K) ≫
      (smallDerivedPushforward σ f).map (epsilonDerivedCounit σ X K)

/-- First use the ordinary mate and then pass to the right-derived direct image. -/
def ordinaryComparisonPath
    (K : RingedSite.Hom.ModuleHomotopy.{u + 1} (smallRingedSite .zariski X)) :=
  epsilonDerivedCounit σ S ((smallPushforwardHomotopy .zariski f).obj K) ≫
    (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite σ S)).map
      ((ordinaryHomotopyMate σ f).app K) ≫
      smallDerivedUnit σ f ((epsilon σ X).modulePullbackHomotopy.obj K)

/-- The derived mate recovers the ordinary mate under the specified derived
units and counits. This gives the comparison needed before taking H⁰. -/
theorem derivedMate_ordinary_compatibility
    (K : RingedSite.Hom.ModuleHomotopy.{u + 1} (smallRingedSite .zariski X)) :
    derivedComparisonPath σ f K = ordinaryComparisonPath σ f K := sorry

/-- On a module in degree zero, H⁰ of the derived comparison is H⁰ of the
ordinary comparison path. The latter uses B1 by
`ordinaryMateOnAssociated_eq_b1Comparison`. -/
theorem derivedMate_zero_compatibility
    (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski X)) :
    (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ S)) (0 : ℤ)).map
      (derivedComparisonPath σ f
        ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj M)) =
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ S)) (0 : ℤ)).map
      (ordinaryComparisonPath σ f
        ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj M)) :=
  congrArg (fun a ↦ (DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ S)) (0 : ℤ)).map a)
      (derivedMate_ordinary_compatibility σ f
        ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj M))

/-- The ordinary inverse image along ε, bundled with its exactness proof. -/
def epsilonExact (τ : SmallStandardTopology) (T : Scheme.{u}) :
    RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski T) ⥤ₑ
      RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T) :=
  ⟨(epsilon τ T).modulePullback, epsilon_pullback_exact τ T⟩

/-- The exact-model comparison is the universal lift of the specified
left-derived counit. In particular it does not select an arbitrary iso. -/
def epsilonExactToDerived (τ : SmallStandardTopology) (T : Scheme.{u}) :
    (epsilonExact τ T).mapDerivedCategory ⟶ epsilonDerivedPullback τ T := by
  letI := hasPullbackDerived.{u} (epsilon τ T)
  let c := (modulePullbackToDerived (epsilon τ T)).totalLeftDerivedCounit
    (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T))
    (RingedSite.Hom.ModuleQis.{u + 1} (smallRingedSite .zariski T))
  exact ExactFunctor.LeftDerived.comparison (epsilonExact τ T)
    (epsilonDerivedPullback τ T) c inferInstance

/-- Exactness makes the specified universal comparison invertible. -/
theorem epsilonExactToDerived_isIso (τ : SmallStandardTopology) (T : Scheme.{u}) :
    IsIso (epsilonExactToDerived τ T) := by
  letI := hasPullbackDerived.{u} (epsilon τ T)
  exact ExactFunctor.LeftDerived.comparison_isIso (epsilonExact τ T)
    (epsilonDerivedPullback τ T) _ inferInstance

/-- ε* commutes with cohomology. The forward map starts with the inverse
of the canonical exact-functor homology comparison, then uses the specified
exact-to-derived map. -/
def epsilonCohomologyIso (τ : SmallStandardTopology) (T : Scheme.{u})
    (K : RingedSite.Hom.ModuleDerived.{u + 1} (smallRingedSite .zariski T)) (i : ℕ) :
    (epsilon τ T).modulePullback.obj
        ((DerivedCategory.homologyFunctor
          (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski T)) (i : ℤ)).obj K) ≅
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) (i : ℤ)).obj
          ((epsilonDerivedPullback τ T).obj K) := by
  letI := epsilonExactToDerived_isIso τ T
  exact ((epsilonExact τ T).homologyIso K (i : ℤ)).symm ≪≫
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) (i : ℤ)).mapIso
        ((asIso (epsilonExactToDerived τ T)).app K)

/-- The specified ε cohomology coordinate change is natural on the entire
derived category, hence on every morphism of associated modules. -/
theorem epsilonCohomologyIso_naturality (τ : SmallStandardTopology) (T : Scheme.{u})
    {K L : RingedSite.Hom.ModuleDerived.{u + 1} (smallRingedSite .zariski T)}
    (a : K ⟶ L) (i : ℕ) :
    (epsilon τ T).modulePullback.map
        ((DerivedCategory.homologyFunctor _ (i : ℤ)).map a) ≫
      (epsilonCohomologyIso τ T L i).hom =
    (epsilonCohomologyIso τ T K i).hom ≫
      (DerivedCategory.homologyFunctor _ (i : ℤ)).map
        ((epsilonDerivedPullback τ T).map a) := by
  let H := DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) (i : ℤ)
  change _ ≫ ((epsilonExact τ T).homologyIso L (i : ℤ)).inv ≫
      H.map ((epsilonExactToDerived τ T).app L) =
    (((epsilonExact τ T).homologyIso K (i : ℤ)).inv ≫
      H.map ((epsilonExactToDerived τ T).app K)) ≫ _
  have hn := ((epsilonExact τ T).homologyFunctorIso (i : ℤ)).inv.naturality a
  dsimp only [Functor.comp_map, epsilonExact] at hn
  erw [← Category.assoc, hn]
  change ((epsilonExact τ T).homologyIso K (i : ℤ)).inv ≫
      H.map ((epsilonExact τ T).mapDerivedCategory.map a) ≫
        H.map ((epsilonExactToDerived τ T).app L) =
    (((epsilonExact τ T).homologyIso K (i : ℤ)).inv ≫
      H.map ((epsilonExactToDerived τ T).app K)) ≫
        H.map ((epsilonDerivedPullback τ T).map a)
  simp only [Category.assoc, ← H.map_comp]
  rw [(epsilonExactToDerived τ T).naturality a]

/-- A module placed in degree zero, in the localization used by B2. -/
abbrev singleModule (τ : SmallStandardTopology) (T : Scheme.{u})
    (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) :=
  (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ T)).obj
    ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj M)

/-- The source ε_S* Hⁱ(Rf_Zar,* F), before passing to associated-module
coordinates. This definition uses the actual right-derived direct image. -/
abbrev comparisonSource (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (g : T ⟶ S) (F : Scheme.QCoh T) (i : ℕ) :=
  (epsilon τ S).modulePullback.obj
    ((DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski S)) (i : ℤ)).obj
        ((smallDerivedPushforward .zariski g).obj
          (singleModule .zariski T (associated .zariski T F))))

/-- The target Hⁱ(Rf_small,* Lε_T* F), before identifying ε_T* F with Fᵃ. -/
abbrev comparisonTarget (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (g : T ⟶ S) (F : Scheme.QCoh T) (i : ℕ) :=
  (DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (i : ℤ)).obj
      ((smallDerivedPushforward τ g).obj
        ((epsilonDerivedPullback τ T).obj
          (singleModule .zariski T (associated .zariski T F))))

/-- Degreewise direct image commutes with the single complex, by the
canonical single-complex comparison (not a selected isomorphism). -/
def pushforwardSingleIso (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (g : T ⟶ S) (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) :
    (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ S)).obj
        ((smallPushforwardHomotopy τ g).obj
          ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj M)) ≅
      singleModule τ S ((smallMap τ g).modulePushforward.obj M) :=
  (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ S)).mapIso
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (smallMap τ g).modulePushforward (ComplexShape.up ℤ) (0 : ℤ)).app M))

/-- The usual direct image maps canonically to H⁰ of its right derived
functor, via the specified right-derived unit. -/
def pushforwardZeroComparison (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (g : T ⟶ S) (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) :
    (smallMap τ g).modulePushforward.obj M ⟶
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (0 : ℤ)).obj
          ((smallDerivedPushforward τ g).obj (singleModule τ T M)) :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (0 : ℤ)).inv.app _ ≫
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (0 : ℤ)).map
        ((pushforwardSingleIso τ g M).inv ≫
          smallDerivedUnit τ g ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj M))

section ZeroComparisonProof

open CategoryTheory.Limits Functor.RightDerived.Homotopy ComplexShape

universe uA vA wA uB vB wB κ

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable (F : A ⥤ B) [F.Additive]

private theorem leftExactMapQuasiIsoAtZero [PreservesFiniteLimits F] {K L : CochainComplex A ℤ}
    [K.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (a : K ⟶ L) [QuasiIsoAt a 0] :
    QuasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a) 0 := by
  letI : F.PreservesLeftHomologyOf (K.sc 0) :=
    F.preservesLeftHomology_of_zero_f (K.sc 0) (by
      change K.d _ 0 = 0
      exact (K.isZero_of_isStrictlyGE 0 _ (by simp [CochainComplex.prev])).eq_of_src _ _)
  letI : F.PreservesLeftHomologyOf (L.sc 0) :=
    F.preservesLeftHomology_of_zero_f (L.sc 0) (by
      change L.d _ 0 = 0
      exact (L.isZero_of_isStrictlyGE 0 _ (by simp [CochainComplex.prev])).eq_of_src _ _)
  haveI : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) 0).map a) :=
    (quasiIsoAt_iff a 0).mp inferInstance
  rw [quasiIsoAt_iff]
  change ShortComplex.QuasiIso (F.mapShortComplex.map
    ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) 0).map a))
  infer_instance

variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [IsGrothendieckAbelian.{κ} A]

private theorem kInjectiveModelUnit_isIso (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((Functor.KInjectiveModel.unit F).app I) := by
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{κ} A
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{κ} A
  letI : (R.obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A I
  let j : I ⟶ R.obj I := η.app I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff j).mp
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A I)
  letI : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map (η.app I)) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  letI : IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map (η.app I)) := by
    change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map (η.app I)))
    infer_instance
  change IsIso (𝟙 _ ≫ (Functor.KInjectiveModel.ordinaryCochain F).map (η.app I) ≫
    (Functor.KInjectiveModel.fac F).inv.app I)
  infer_instance

variable [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso A (up ℤ))]

/-- The actual total-derived cochain unit is invertible on K-injectives. This is proved by
uniqueness against the specified K-injective model, without choosing a computation witness. -/
private theorem kInjectiveCochainUnit_isIso (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((cochainUnit F).app I) := by
  letI hNative : (functor F).IsRightDerivedFunctor (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived F) (DerivedCategory.Qh (C := A))
      (HomotopyCategory.quasiIso A (up ℤ))
  let q := HomotopyCategory.quotient A (up ℤ)
  let T := Functor.KInjectiveModel.derived F
  let α := Functor.KInjectiveModel.Homotopy.unit F
  let e := Functor.rightDerivedUnique (RF := T) (RF' := functor F)
    (α := α) (α'₂ := unit F) (W := HomotopyCategory.quasiIso A (up ℤ))
  letI : IsIso ((Functor.KInjectiveModel.unit F).app I) := kInjectiveModelUnit_isIso F I
  haveI : IsIso (α.app (q.obj I)) := by
    change IsIso ((Functor.KInjectiveModel.Homotopy.unitOnCochains F).app I)
    dsimp only [Functor.KInjectiveModel.Homotopy.unitOnCochains,
      NatTrans.comp_app, Functor.associator_hom_app]
    infer_instance
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac T (functor F) α (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) (𝟙 _)) (q.obj I)
  have he : α.app (q.obj I) ≫ e.hom.app (DerivedCategory.Qh.obj (q.obj I)) =
      (unit F).app (q.obj I) := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using h
  haveI : IsIso ((unit F).app (q.obj I)) := by
    rw [← he]
    infer_instance
  haveI : IsIso ((Functor.whiskerLeft q (unit F)).app I) :=
    inferInstanceAs (IsIso ((unit F).app (q.obj I)))
  dsimp only [cochainUnit, NatTrans.comp_app]
  infer_instance

variable [PreservesFiniteLimits F]

/-- Left exactness identifies H⁰ of the unit on a single module: compare
with an injective resolution and use naturality of the actual unit. -/
private theorem leftExactCochainUnitZero_isIso (M : A) :
    IsIso ((DerivedCategory.homologyFunctor B 0).map
      ((cochainUnit F).app ((CochainComplex.singleFunctor A 0).obj M))) := by
  let I := injectiveResolution M
  let H := DerivedCategory.homologyFunctor B 0
  letI := leftExactMapQuasiIsoAtZero F I.ι'
  letI := kInjectiveCochainUnit_isIso F I.cochainComplex
  haveI : IsIso (H.map (DerivedCategory.Q.map
      ((F.mapHomologicalComplex (up ℤ)).map I.ι'))) := by
    exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors B 0)
      ((F.mapHomologicalComplex (up ℤ)).map I.ι')).mpr (by
        change IsIso (HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (up ℤ)).map I.ι') 0)
        infer_instance)
  have h := congrArg H.map ((cochainUnit F).naturality I.ι')
  simp only [Functor.comp_map, Functor.map_comp] at h
  haveI : IsIso (H.map ((cochainUnit F).app ((CochainComplex.singleFunctor A 0).obj M)) ≫
      H.map ((functor F).map (DerivedCategory.Q.map I.ι'))) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (H.map ((functor F).map (DerivedCategory.Q.map I.ι')))

private theorem leftExactUnitZero_isIso (M : A) :
    IsIso ((DerivedCategory.homologyFunctor B 0).map
      ((unit F).app ((HomotopyCategory.singleFunctor A 0).obj M))) := by
  let C := (CochainComplex.singleFunctor A 0).obj M
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let H := DerivedCategory.homologyFunctor B 0
  let a := (Functor.Homotopy.cochainIso F).inv.app C
  let b := (unit F).app (q.obj C)
  let c := (Functor.associator q DerivedCategory.Qh (functor F)).hom.app C
  let d := (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso A)
    (functor F)).hom.app C
  haveI : IsIso (H.map (a ≫ b ≫ c ≫ d)) := leftExactCochainUnitZero_isIso F M
  rw [H.map_comp, H.map_comp, H.map_comp] at this
  haveI : IsIso (H.map b ≫ H.map c ≫ H.map d) :=
    IsIso.of_isIso_comp_left (H.map a) _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (H.map b) (H.map c ≫ H.map d) inferInstance this

end ZeroComparisonProof

/-- H⁰ of the specified right-derived unit on a module in degree zero is
invertible, since module direct image is a right adjoint and hence left exact. -/
theorem smallDerivedUnit_zero_isIso (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S)
    (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) :
    IsIso ((DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (0 : ℤ)).map
        (smallDerivedUnit τ g ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj M))) := by
  letI := hasPushforwardDerived.{u} (smallMap τ g)
  letI := modulePushforward_additive (smallMap τ g)
  letI := (smallMap τ g).moduleAdjunction.rightAdjoint_preservesLimits
  exact leftExactUnitZero_isIso (smallMap τ g).modulePushforward M

/-- Direct image is left exact, hence its specified degree-zero comparison
is invertible. The theorem is deliberately not a global instance. -/
theorem pushforwardZeroComparison_isIso (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S)
    (M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) :
    IsIso (pushforwardZeroComparison τ g M) := by
  letI := smallDerivedUnit_zero_isIso τ g M
  dsimp only [pushforwardZeroComparison]
  rw [Functor.map_comp]
  infer_instance

/-- The derived ε-pullback of an associated module maps to its associated
module in degree zero: use the derived counit, the single-complex comparison,
and the specified associated-module comparison, in that order. -/
def epsilonSingleAssociatedComparison (τ : SmallStandardTopology)
    (T : Scheme.{u}) (F : Scheme.QCoh T) :
    (epsilonDerivedPullback τ T).obj
        (singleModule .zariski T (associated .zariski T F)) ⟶
      singleModule τ T (associated τ T F) := by
  letI := modulePullback_additive (epsilon τ T)
  exact epsilonDerivedCounit τ T
        ((HomotopyCategory.singleFunctor _ (0 : ℤ)).obj (associated .zariski T F)) ≫
      (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ T)).map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex
            (epsilon τ T).modulePullback (ComplexShape.up ℤ) (0 : ℤ)).hom.app
              (associated .zariski T F))) ≫
      (DerivedCategory.singleFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) (0 : ℤ)).map
          (associatedPullbackComparison τ T F)


/-- Degreewise direct image on cochain complexes, with its canonical
additive structure made explicit for concrete topology branches. -/
abbrev smallPushforwardComplex (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S) :=
  letI := modulePushforward_additive (smallMap τ g)
  (smallMap τ g).modulePushforward.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Apply the natural direct-image square to every degree of an actual
integer complex. This is a complex isomorphism, before taking homology. -/
def smallLowerPushforwardComplexIso (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) :
    (smallPushforwardComplex σ f) ⋙
        (lowerCoefficients σ S).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (lowerCoefficients σ T).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (originalPushforward σ f).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.mapHomologicalComplex (lowerPushforwardIso σ f) _

/-- In every degree the complex comparison is exactly the module comparison. -/
@[simp] theorem smallLowerPushforwardComplexIso_hom_f (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S)
    (K : CochainComplex (RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)) ℤ) (n : ℤ) :
    ((smallLowerPushforwardComplexIso σ f).hom.app K).f n =
      (lowerPushforwardIso σ f).hom.app (K.X n) := rfl

/-- The lowered integer resolution is the integer extension of the actual
lowered natural resolution, using the zero-object comparison in negative degrees. -/
def lowerCoefficientsResolutionIntIso (σ : SmallStandardTopology) (T : Scheme.{u})
    {M : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)}
    (J : InjectiveResolution M) :
    ((lowerCoefficients σ T).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        J.cochainComplex ≅ (lowerCoefficientsResolution σ T J).cochainComplex :=
  (SmallResolutionComparison.mapExtensionIso (lowerCoefficients σ T)
    J.cocomplex ComplexShape.embeddingUpNat).symm

/-- Integer homology after original-coefficient direct image computes the
legacy natural-degree right derived functor on this supplied resolution. -/
def resolutionRightDerivedIntIso (σ : SmallStandardTopology) {T S : Scheme.{u}}
    (f : T ⟶ S) {M : SheafOfModules.{u + 1} (smallStructureSheaf σ T)}
    (J : InjectiveResolution M) (i : ℕ) :
    (((originalPushforward σ f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      J.cochainComplex).homology (i : ℤ) ≅
        ((originalPushforward σ f).rightDerived i).obj M :=
  SmallResolutionComparison.resolutionRightDerivedIntIso (originalPushforward σ f) J i

/-- From the actual descended direct-image complex to the original-coefficient
right derived object, using the supplied descended resolution throughout. -/
def loweredResolutionLegacyIso (σ : SmallStandardTopology) {T S : Scheme.{u}}
    (f : T ⟶ S) {M : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)}
    (J : InjectiveResolution M) (i : ℕ) :
    (((lowerCoefficients σ S).mapHomologicalComplex _).obj
      ((smallPushforwardComplex σ f).obj J.cochainComplex)).homology (i : ℤ) ≅
        ((originalPushforward σ f).rightDerived i).obj ((lowerCoefficients σ T).obj M) :=
  (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (i : ℤ)).mapIso
      ((smallLowerPushforwardComplexIso σ f).app J.cochainComplex) ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (i : ℤ)).mapIso
      (((originalPushforward σ f).mapHomologicalComplex _).mapIso
        (lowerCoefficientsResolutionIntIso σ T J)) ≪≫
    resolutionRightDerivedIntIso σ f (lowerCoefficientsResolution σ T J) i

/-- The representative in legacy coordinates is homology of the degreewise
forgetful square, the zero-extension square, then the resolution computation. -/
@[simp] theorem loweredResolutionLegacyIso_hom (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S)
    {M : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)}
    (J : InjectiveResolution M) (i : ℕ) :
    (loweredResolutionLegacyIso σ f J i).hom =
      HomologicalComplex.homologyMap
        ((smallLowerPushforwardComplexIso σ f).hom.app J.cochainComplex) (i : ℤ) ≫
      HomologicalComplex.homologyMap
        (((originalPushforward σ f).mapHomologicalComplex _).map
          (lowerCoefficientsResolutionIntIso σ T J).hom) (i : ℤ) ≫
      (resolutionRightDerivedIntIso σ f (lowerCoefficientsResolution σ T J) i).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transfer along any augmentation-compatible resolution map. The right-hand
map is the actual right derived map of the descended coefficient morphism. -/
theorem loweredResolutionLegacyIso_transfer (σ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S)
    {M N : RingedSite.ModuleCat.{u + 1} (smallRingedSite σ T)} (a : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N)
    (φ : InjectiveResolution.Hom I J a) (i : ℕ) :
    HomologicalComplex.homologyMap
        (((lowerCoefficients σ S).mapHomologicalComplex _).map
          ((smallPushforwardComplex σ f).map φ.hom')) (i : ℤ) ≫
        (loweredResolutionLegacyIso σ f J i).hom =
      (loweredResolutionLegacyIso σ f I i).hom ≫
        ((originalPushforward σ f).rightDerived i).map ((lowerCoefficients σ T).map a) := by
  let H := HomologicalComplex.homologyFunctor
    (SheafOfModules.{u + 1} (smallStructureSheaf σ S)) (ComplexShape.up ℤ) (i : ℤ)
  let P := (originalPushforward σ f).mapHomologicalComplex (ComplexShape.up ℤ)
  have hs := congrArg H.map
    ((smallLowerPushforwardComplexIso σ f).hom.naturality φ.hom')
  simp only [Functor.map_comp] at hs
  have he := congrArg (fun t ↦ H.map (P.map t))
    (SmallResolutionComparison.mapExtensionIso_inv_naturality
      (lowerCoefficients σ T) φ.hom ComplexShape.embeddingUpNat)
  simp only [Functor.map_comp] at he
  have hr := SmallResolutionComparison.resolutionRightDerivedIntIso_transfer
    (originalPushforward σ f) ((lowerCoefficients σ T).map a)
    (lowerCoefficientsResolution σ T I) (lowerCoefficientsResolution σ T J)
    (lowerCoefficientsResolutionHom σ T φ) i
  simp only [loweredResolutionLegacyIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  erw [reassoc_of% hs, reassoc_of% he, hr] <;> rfl

/-- The specified derived unit computes direct image on a supplied injective
resolution. This concerns this unit, not the existence of some computation iso. -/
theorem smallDerivedUnit_resolution_isIso (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S)
    {M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)}
    (I : InjectiveResolution M) :
    IsIso (smallDerivedUnit τ g
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I.cochainComplex)) := by
  letI := hasPushforwardDerived.{u} (smallMap τ g)
  let F := (smallMap τ g).modulePushforward
  let q := HomotopyCategory.quotient
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) (ComplexShape.up ℤ)
  let a := (Functor.Homotopy.cochainIso F).inv.app I.cochainComplex
  let b := (Functor.RightDerived.Homotopy.unit F).app (q.obj I.cochainComplex)
  let c := (Functor.associator q DerivedCategory.Qh
    (Functor.RightDerived.Homotopy.functor F)).hom.app I.cochainComplex
  let d := (Functor.isoWhiskerRight
    (DerivedCategory.quotientCompQhIso
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)))
    (Functor.RightDerived.Homotopy.functor F)).hom.app I.cochainComplex
  haveI : IsIso (a ≫ b ≫ c ≫ d) :=
    kInjectiveCochainUnit_isIso F I.cochainComplex
  haveI : IsIso (b ≫ c ≫ d) := IsIso.of_isIso_comp_left a _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ b (c ≫ d) inferInstance this

/-- Cohomology of the actual unit on the supplied resolution, followed by
transport back along its augmentation. The inverse here is only the inverse
of the localization of the specified quasi-isomorphism `I.ι'`. -/
def resolutionCohomologyComparison (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S)
    {M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)}
    (I : InjectiveResolution M) (i : ℕ) :
    ((smallPushforwardComplex τ g).obj I.cochainComplex).homology (i : ℤ) ⟶
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (i : ℤ)).obj
        ((smallDerivedPushforward τ g).obj (singleModule τ T M)) :=
  let q := HomotopyCategory.quotient
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) (ComplexShape.up ℤ)
  let L := RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite τ T)
  letI : IsIso (L.map (q.map I.ι')) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T))) I.ι').mpr (by
        infer_instance)
  (DerivedCategory.homologyFunctorFactors
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (i : ℤ)).inv.app _ ≫
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (i : ℤ)).map
      ((Functor.Homotopy.cochainIso (smallMap τ g).modulePushforward).inv.app
          I.cochainComplex ≫
        smallDerivedUnit τ g (q.obj I.cochainComplex) ≫
        (smallDerivedPushforward τ g).map (inv (L.map (q.map I.ι'))))

/-- D1: only the unique inverse of this fixed homology map is used below. -/
theorem resolutionCohomologyComparison_isIso (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S)
    {M : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)}
    (I : InjectiveResolution M) (i : ℕ) :
    IsIso (resolutionCohomologyComparison τ g I i) := by
  letI := smallDerivedUnit_resolution_isIso τ g I
  letI : IsIso ((RingedSite.Hom.moduleLocalization.{u + 1}
      (smallRingedSite τ T)).map
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map I.ι')) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T))) I.ι').mpr (by
        infer_instance)
  dsimp only [resolutionCohomologyComparison]
  infer_instance

/-- Canonical resolution coordinates for the source, with ε-pullback applied
to cohomology of the degreewise direct image. -/
def comparisonSourceResolutionIso (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F)) (i : ℕ) :
    (epsilon τ S).modulePullback.obj
      (((smallPushforwardComplex .zariski g).obj I.cochainComplex).homology (i : ℤ)) ≅
      comparisonSource τ g F i := by
  letI := resolutionCohomologyComparison_isIso .zariski g I i
  exact (epsilon τ S).modulePullback.mapIso
    (asIso (resolutionCohomologyComparison .zariski g I i))

/-- Exact ε-pullback and the specified associated-module map identify the
specified derived input with the associated module in degree zero. -/
theorem epsilonSingleAssociatedComparison_isIso (τ : SmallStandardTopology)
    (T : Scheme.{u}) (F : Scheme.QCoh T) :
    IsIso (epsilonSingleAssociatedComparison τ T F) := by
  letI := hasPullbackDerived.{u} (epsilon τ T)
  letI := epsilonExactToDerived_isIso τ T
  letI := associatedPullbackComparison_isIso τ T F
  let K := (HomotopyCategory.singleFunctor _ (0 : ℤ)).obj (associated .zariski T F)
  let c := (modulePullbackToDerived (epsilon τ T)).totalLeftDerivedCounit
    (RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T))
    (RingedSite.Hom.ModuleQis.{u + 1} (smallRingedSite .zariski T))
  have h := ExactFunctor.LeftDerived.comparison_counit_app
    (epsilonExact τ T) (epsilonDerivedPullback τ T) c inferInstance K
  change (epsilonExactToDerived τ T).app
      ((RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T)).obj K) ≫
      epsilonDerivedCounit τ T K = _ at h
  haveI : IsIso (epsilonDerivedCounit τ T K) := by
    haveI : IsIso ((epsilonExactToDerived τ T).app
        ((RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T)).obj K) ≫
        epsilonDerivedCounit τ T K) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left
      ((epsilonExactToDerived τ T).app
        ((RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T)).obj K)) _
  dsimp only [epsilonSingleAssociatedComparison]
  infer_instance

/-- Canonical target coordinates: first use the specified ε comparison on
the input, then the inverse of the actual resolution cohomology map. -/
def comparisonTargetResolutionIso (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated τ T F)) (i : ℕ) :
    comparisonTarget τ g F i ≅
      ((smallPushforwardComplex τ g).obj I.cochainComplex).homology (i : ℤ) := by
  letI := epsilonSingleAssociatedComparison_isIso τ T F
  letI := resolutionCohomologyComparison_isIso τ g I i
  exact (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (i : ℤ)).mapIso
    ((smallDerivedPushforward τ g).mapIso
      (asIso (epsilonSingleAssociatedComparison τ T F))) ≪≫
    (asIso (resolutionCohomologyComparison τ g I i)).symm

/-- The source coordinate map is ε-pullback of the actual resolution map. -/
@[simp] theorem comparisonSourceResolutionIso_hom (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated .zariski T F)) (i : ℕ) :
    (comparisonSourceResolutionIso τ g F I i).hom =
      (epsilon τ S).modulePullback.map
        (resolutionCohomologyComparison .zariski g I i) := rfl

/-- The target coordinate map uses the specified ε input map and the unique
inverse of the fixed resolution cohomology comparison (D1). -/
@[simp] theorem comparisonTargetResolutionIso_hom (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S) (F : Scheme.QCoh T)
    (I : InjectiveResolution (associated τ T F)) (i : ℕ) :
    (comparisonTargetResolutionIso τ g F I i).hom =
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (i : ℤ)).map
        ((smallDerivedPushforward τ g).map
          (epsilonSingleAssociatedComparison τ T F)) ≫
        (by
          letI := resolutionCohomologyComparison_isIso τ g I i
          exact inv (resolutionCohomologyComparison τ g I i)) := rfl

/-- Resolution coordinates are natural for actual chain maps compatible with
the supplied augmentations. In particular the statement also compares two
resolutions of one module by taking `a` to be its identity. -/
theorem resolutionCohomologyComparison_naturality (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (g : T ⟶ S)
    {M N : RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)} (a : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N)
    (b : I.cochainComplex ⟶ J.cochainComplex)
    (hb : I.ι' ≫ b = (CochainComplex.singleFunctor _ 0).map a ≫ J.ι') (i : ℕ) :
    HomologicalComplex.homologyMap
      ((smallPushforwardComplex τ g).map b) (i : ℤ) ≫
      resolutionCohomologyComparison τ g J i =
    resolutionCohomologyComparison τ g I i ≫
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ S)) (i : ℤ)).map
        ((smallDerivedPushforward τ g).map
          ((DerivedCategory.singleFunctor
            (RingedSite.ModuleCat.{u + 1} (smallRingedSite τ T)) 0).map a)) := sorry

/-- Functorial coefficient-and-carrier lift, with the section functions already
specified by `liftModuleHom`. -/
def coefficientCarrierLift {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{u} R ⥤ SheafOfModules.{u + 1}
      ((sheafCompose J Site.ringUniverseLift.{u, u + 1}).obj R) where
  obj := liftModule
  map := liftModuleHom
  map_id := by intros; ext U x; rfl
  map_comp := by intros; ext U x; rfl

instance coefficientCarrierLift_additive {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    (coefficientCarrierLift R).Additive where
  map_add := by intros; ext U x; rfl

/-- The explicit lift is exact: finite limits are computed on additive
sections, and local surjectivity is preserved by `ULift.up`. -/
theorem coefficientCarrierLift_preservesHomology {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (coefficientCarrierLift R).PreservesHomology := by
  let R' := (sheafCompose J Site.ringUniverseLift.{u, u + 1}).obj R
  let L := coefficientCarrierLift R
  let e : L ⋙ SheafOfModules.toSheaf R' ≅
      SheafOfModules.toSheaf R ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u} :=
    NatIso.ofComponents (fun M ↦
      (fullyFaithfulSheafToPresheaf J _).preimageIso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)))
      (by intro M N a; ext U x; rfl)
  letI := SheafOfModules.UniverseLift.abelianSheafCompose_preservesFiniteLimits (J := J)
  letI := SheafOfModules.UniverseLift.toSheaf_reflectsFiniteLimits R'
  letI := Limits.comp_preservesFiniteLimits (SheafOfModules.toSheaf R)
    (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u})
  letI : Limits.PreservesFiniteLimits (L ⋙ SheafOfModules.toSheaf R') :=
    Limits.preservesFiniteLimits_of_natIso e.symm
  letI : Limits.PreservesFiniteLimits L :=
    Limits.preservesFiniteLimits_of_reflects_of_preserves L (SheafOfModules.toSheaf R')
  letI : L.PreservesEpimorphisms :=
    { preserves := fun a ha ↦ by
        letI := ha
        letI := SheafOfModules.UniverseLift.FixedCoefficients.isLocallySurjective_of_epi R a
        letI : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R').map (L.map a)) :=
          { imageSieve_mem := fun y ↦ by
              apply J.superset_covering _ (Presheaf.imageSieve_mem J
                ((PresheafOfModules.toPresheaf R.obj).map a.val) y.down)
              rintro V i ⟨x, hx⟩
              exact ⟨ULift.up x, congrArg ULift.up hx⟩ }
        exact (SheafOfModules.toSheaf R').epi_of_epi_map
          (Sheaf.epi_of_isLocallySurjective _) }
  exact Functor.preservesHomology_of_preservesEpis_and_kernels L

/-- The coefficient lift commutes with direct image on the specified maps of sections. -/
theorem liftPushforwardComparison_naturality {A B : RingedSite.{u + 1, u, u}}
    (g : RingedSite.Hom A B) {M N : RingedSite.ModuleCat.{u} A} (a : M ⟶ N) :
    liftModuleHom (g.modulePushforward.map a) ≫ liftPushforwardComparison g N =
      liftPushforwardComparison g M ≫
        (liftSiteHom g).toToposHom.modulePushforward.map (liftModuleHom a) := by
  ext U x
  exact congrArg (fun k ↦ k.hom.app U x)
    ((RingedSite.ToposHom.ModulePushforward.forgetIso
      (liftSiteHom g).toToposHom).inv.naturality (liftModuleHom a))

/-- The section identity and the direct-image forgetful isomorphism are invertible. -/
theorem liftPushforwardComparison_isIso {A B : RingedSite.{u + 1, u, u}}
    (g : RingedSite.Hom A B) (M : RingedSite.ModuleCat.{u} A) :
    IsIso (liftPushforwardComparison g M) := by
  haveI : IsIso (liftPushforwardUnderlying g M) := by
    change IsIso (𝟙 _)
    infer_instance
  haveI : IsIso (liftPushforwardMap g M) := by
    dsimp only [liftPushforwardMap]
    infer_instance
  haveI h (U : B.carrierᵒᵖ) : IsIso ((liftPushforwardComparison g M).val.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (ConcreteCategory.isIso_iff_bijective
      ((liftPushforwardMap g M).hom.app U)).mp inferInstance
  let e := PresheafOfModules.isoMk
    (fun U ↦ asIso ((liftPushforwardComparison g M).val.app U))
    (fun {_ _} a ↦ (liftPushforwardComparison g M).val.naturality a)
  haveI : IsIso ((SheafOfModules.forget _).map (liftPushforwardComparison g M)) := by
    change IsIso e.hom
    infer_instance
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

/-- The specified native Zariski presentation with the coefficient and carrier
universes used by the derived ringed-topos API. -/
def nativeZariskiLift (T : Scheme.{u}) :
    T.Modules ⥤ RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski T) :=
  (zariskiModulePushforward T).obj ⋙ coefficientCarrierLift (Zariski.Small.structureSheaf T)

instance nativeZariskiLift_additive (T : Scheme.{u}) : (nativeZariskiLift T).Additive where
  map_add := by intros; ext U x; rfl

-- The concrete Zariski branch needs the additive instance explicitly, as in
-- `smallPushforwardComplex`; keep this instance local to these coordinates.
local instance nativeZariskiPushforward_additive {T S : Scheme.{u}} (f : T ⟶ S) :
    (smallMap .zariski f).modulePushforward.Additive :=
  modulePushforward_additive (smallMap .zariski f)

/-- Exactness of the native presentation and explicit universe lift. This
statement concerns the given functor, not an existence of an exact replacement. -/
theorem nativeZariskiLift_preservesHomology (T : Scheme.{u}) :
    (nativeZariskiLift T).PreservesHomology := by
  letI := (smallZariskiOpenEquivalence T).symm.hasSheafify T.smallZariskiTopology
    (Opens.grothendieckTopology (T : TopCat)) AddCommGrpCat.{u}
  letI := GrothendieckTopology.WEqualsLocallyBijective.transport (A := AddCommGrpCat.{u})
    T.smallZariskiTopology (Opens.grothendieckTopology (T : TopCat))
    (smallZariskiOpenFunctor T) (Functor.IsDenseSubsite.coverPreserving _ _ _)
  let L := coefficientCarrierLift (Zariski.Small.structureSheaf T)
  letI := coefficientCarrierLift_preservesHomology (Zariski.Small.structureSheaf T)
  letI : Limits.PreservesFiniteLimits L := Functor.preservesFiniteLimits_of_preservesHomology L
  letI : Limits.PreservesFiniteColimits L := Functor.preservesFiniteColimits_of_preservesHomology L
  letI := Limits.comp_preservesFiniteLimits (zariskiModulePushforward T).obj L
  letI := Limits.comp_preservesFiniteColimits (zariskiModulePushforward T).obj L
  change ((zariskiModulePushforward T).obj ⋙ L).PreservesHomology
  infer_instance

/-- The lifted open-range presentation is the associated-module input. -/
def nativeZariskiPresentationIso (T : Scheme.{u}) (F : Scheme.QCoh T) :
    (nativeZariskiLift T).obj F.obj ≅ associated .zariski T F :=
  (coefficientCarrierLift (Zariski.Small.structureSheaf T)).mapIso
    (zariskiPresentationIso T F.obj)

/-- Lift the actual native/small-Zariski direct-image map and then use the
specified site-to-topos comparison. Both factors retain their section formulas. -/
def nativeLiftPushforwardComparison {T S : Scheme.{u}} (f : T ⟶ S) (M : T.Modules) :
    (nativeZariskiLift S).obj ((Modules.pushforward f).obj M) ⟶
      (smallMap .zariski f).modulePushforward.obj ((nativeZariskiLift T).obj M) :=
  liftModuleHom (zariskiNativePushforwardComparison f M) ≫
    liftPushforwardComparison (Zariski.Small.ringedHom f)
      ((zariskiModulePushforward T).obj.obj M)

/-- The lifted direct-image square commutes with all coefficient maps. -/
theorem nativeLiftPushforwardComparison_naturality {T S : Scheme.{u}} (f : T ⟶ S)
    {M N : T.Modules} (a : M ⟶ N) :
    (nativeZariskiLift S).map ((Modules.pushforward f).map a) ≫
        nativeLiftPushforwardComparison f N =
      nativeLiftPushforwardComparison f M ≫
        (smallMap .zariski f).modulePushforward.map ((nativeZariskiLift T).map a) := by
  have h := (coefficientCarrierLift (Zariski.Small.structureSheaf S)).congr_map
    (zariskiNativePushforwardComparison_naturality f a)
  simp only [Functor.map_comp] at h
  calc
    _ = liftModuleHom (zariskiNativePushforwardComparison f M) ≫
        (liftModuleHom ((Zariski.Small.ringedHom f).modulePushforward.map
            ((zariskiModulePushforward T).obj.map a)) ≫
          liftPushforwardComparison (Zariski.Small.ringedHom f)
            ((zariskiModulePushforward T).obj.obj N)) := by
      simpa only [nativeZariskiLift, nativeLiftPushforwardComparison, smallMap,
        coefficientCarrierLift, Functor.comp_map, Functor.comp_obj, Category.assoc] using congrArg
        (fun k ↦ k ≫ liftPushforwardComparison (Zariski.Small.ringedHom f)
          ((zariskiModulePushforward T).obj.obj N)) h
    _ = _ := by
      simpa only [nativeZariskiLift, nativeLiftPushforwardComparison, smallMap,
        coefficientCarrierLift, Functor.comp_map, Functor.comp_obj, Category.assoc] using congrArg
        (fun k ↦ liftModuleHom (zariskiNativePushforwardComparison f M) ≫ k)
        (liftPushforwardComparison_naturality (Zariski.Small.ringedHom f)
          ((zariskiModulePushforward T).obj.map a))


/-- D1: invert the fixed lifted section comparison, rather than selecting
an isomorphism between its endpoints. -/
theorem nativeLiftPushforwardComparison_isIso {T S : Scheme.{u}} (f : T ⟶ S)
    (M : T.Modules) : IsIso (nativeLiftPushforwardComparison f M) := by
  letI := zariskiNativePushforwardComparison_isIso f M
  haveI : IsIso (liftModuleHom (zariskiNativePushforwardComparison f M)) :=
    (coefficientCarrierLift (Zariski.Small.structureSheaf S)).map_isIso _
  letI := liftPushforwardComparison_isIso (Zariski.Small.ringedHom f)
    ((zariskiModulePushforward T).obj.obj M)
  dsimp only [nativeLiftPushforwardComparison]
  infer_instance

/-- Natural isomorphism of the specified native/lifted direct-image square. -/
def nativeLiftPushforwardIso {T S : Scheme.{u}} (f : T ⟶ S) :
    Modules.pushforward f ⋙ nativeZariskiLift S ≅
      nativeZariskiLift T ⋙ (smallMap .zariski f).modulePushforward :=
  NatIso.ofComponents (fun M ↦
    @asIso _ _ _ _ (nativeLiftPushforwardComparison f M)
      (nativeLiftPushforwardComparison_isIso f M))
    (fun a ↦ nativeLiftPushforwardComparison_naturality f a)

/-- The complex-level comparison uses precisely the lifted section maps. -/
def nativeLiftPushforwardComplexIso {T S : Scheme.{u}} (f : T ⟶ S) :
    (Modules.pushforward f ⋙ nativeZariskiLift S).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (nativeZariskiLift T ⋙ (smallMap .zariski f).modulePushforward).mapHomologicalComplex
        (ComplexShape.up ℤ) :=
  NatIso.mapHomologicalComplex (nativeLiftPushforwardIso f) (ComplexShape.up ℤ)

@[simp] theorem nativeLiftPushforwardComplexIso_hom_f {T S : Scheme.{u}} (f : T ⟶ S)
    (K : CochainComplex T.Modules ℤ) (n : ℤ) :
    ((nativeLiftPushforwardComplexIso f).hom.app K).f n =
      nativeLiftPushforwardComparison f (K.X n) := rfl

/-- Map the supplied native resolution augmentation into the lifted Zariski
presentation. The source is identified by the explicit presentation map. -/
def nativeZariskiResolutionAugmentation (T : Scheme.{u}) (F : Scheme.QCoh T)
    (I : InjectiveResolution F.obj) :
    (CochainComplex.singleFunctor _ (0 : ℤ)).obj (associated .zariski T F) ⟶
      ((nativeZariskiLift T).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex :=
  (CochainComplex.singleFunctor _ (0 : ℤ)).map (nativeZariskiPresentationIso T F).inv ≫
    (HomologicalComplex.singleMapHomologicalComplex (nativeZariskiLift T)
      (ComplexShape.up ℤ) 0).inv.app F.obj ≫
    ((nativeZariskiLift T).mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι'

/-- The actual augmentation remains a quasi-isomorphism under the exact
native presentation. Inverses below are only its unique localization inverse. -/
theorem nativeZariskiResolutionAugmentation_quasiIso (T : Scheme.{u}) (F : Scheme.QCoh T)
    (I : InjectiveResolution F.obj) : QuasiIso (nativeZariskiResolutionAugmentation T F I) := by
  letI := nativeZariskiLift_preservesHomology T
  haveI := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι' (nativeZariskiLift T)
  dsimp only [nativeZariskiResolutionAugmentation]
  infer_instance

/-- Compare integer homology of the native resolution with the actual derived
unit, using its supplied augmentation. This is the same construction as
`resolutionCohomologyComparison`, without selecting a lifted resolution. -/
def nativeZariskiResolutionCohomologyMap {T S : Scheme.{u}} (f : T ⟶ S)
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    ((smallPushforwardComplex .zariski f).obj
      (((nativeZariskiLift T).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        I.cochainComplex)).homology (i : ℤ) ⟶
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski S)) (i : ℤ)).obj
          ((smallDerivedPushforward .zariski f).obj
            (singleModule .zariski T (associated .zariski T F))) := by
  let C := ((nativeZariskiLift T).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  let q := HomotopyCategory.quotient
    (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski T)) (ComplexShape.up ℤ)
  let L := RingedSite.Hom.moduleLocalization.{u + 1} (smallRingedSite .zariski T)
  let a := nativeZariskiResolutionAugmentation T F I
  letI := nativeZariskiResolutionAugmentation_quasiIso T F I
  letI : IsIso (L.map (q.map a)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski T))) a).mpr (by infer_instance)
  exact (DerivedCategory.homologyFunctorFactors
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski S)) (i : ℤ)).inv.app _ ≫
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski S)) (i : ℤ)).map
      ((Functor.Homotopy.cochainIso (smallMap .zariski f).modulePushforward).inv.app C ≫
        smallDerivedUnit .zariski f (q.obj C) ≫
          (smallDerivedPushforward .zariski f).map (inv (L.map (q.map a))))

/-- The native higher direct image maps canonically to the source cohomology:
use the actual natural/integer resolution comparison, exact homology transport,
the explicit direct-image square, and the actual derived unit. -/
def nativeSourceResolutionComparison {T S : Scheme.{u}} (f : T ⟶ S)
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    (nativeZariskiLift S).obj (RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i) ⟶
      (DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u + 1} (smallRingedSite .zariski S)) (i : ℤ)).obj
          ((smallDerivedPushforward .zariski f).obj
            (singleModule .zariski T (associated .zariski T F))) := by
  let E := nativeZariskiLift S
  letI := nativeZariskiLift_preservesHomology S
  let K := ((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  exact E.map (nativeHigherDirectImageIntIso f F.obj I i).hom ≫
    ((K.sc (i : ℤ)).mapHomologyIso E).inv ≫
    HomologicalComplex.homologyMap
      ((nativeLiftPushforwardComplexIso f).hom.app I.cochainComplex) (i : ℤ) ≫
    nativeZariskiResolutionCohomologyMap f F I i

/-- Homology computation of the specified native source comparison. -/
@[simp] theorem nativeSourceResolutionComparison_eq {T S : Scheme.{u}} (f : T ⟶ S)
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    nativeSourceResolutionComparison f F I i =
      (nativeZariskiLift S).map (nativeHigherDirectImageIntIso f F.obj I i).hom ≫
      (by
        letI := nativeZariskiLift_preservesHomology S
        exact (((((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          I.cochainComplex).sc (i : ℤ)).mapHomologyIso (nativeZariskiLift S)).inv) ≫
      HomologicalComplex.homologyMap
        ((nativeLiftPushforwardComplexIso f).hom.app I.cochainComplex) (i : ℤ) ≫
      nativeZariskiResolutionCohomologyMap f F I i := rfl

/-- D1: only the unique inverse of the above specified map is used in the
source coordinates. The assertion includes the native resolution computation. -/
theorem nativeSourceResolutionComparison_isIso {T S : Scheme.{u}} (f : T ⟶ S)
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    IsIso (nativeSourceResolutionComparison f F I i) := sorry

/-- Canonical source coordinates at the associated native higher direct image.
The qcqs hypotheses are used only for quasi-coherence of that native endpoint. -/
def comparisonSourceNativeIso (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    comparisonSource τ f F i ≅ associated τ S
      ⟨RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i, inferInstance⟩ := by
  let R : Scheme.QCoh S := ⟨RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i, inferInstance⟩
  exact (epsilon τ S).modulePullback.mapIso
      (@asIso _ _ _ _ (nativeSourceResolutionComparison f F I i)
        (nativeSourceResolutionComparison_isIso f F I i)).symm ≪≫
    (epsilon τ S).modulePullback.mapIso (nativeZariskiPresentationIso S R) ≪≫
    associatedPullbackIso τ S R

/-- The coordinate map exposes its three canonical factors. -/
@[simp] theorem comparisonSourceNativeIso_hom (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    (comparisonSourceNativeIso τ f F I i).hom =
      (epsilon τ S).modulePullback.map
        (@inv _ _ _ _ (nativeSourceResolutionComparison f F I i)
          (nativeSourceResolutionComparison_isIso f F I i)) ≫
      (epsilon τ S).modulePullback.map
        (nativeZariskiPresentationIso S
          ⟨RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i, inferInstance⟩).hom ≫
      associatedPullbackComparison τ S
        ⟨RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i, inferInstance⟩ := rfl

/-- The native source comparison is natural, independently of the two supplied
native resolutions. In particular identity coefficients compare any two resolutions. -/
theorem nativeSourceResolutionComparison_naturality {T S : Scheme.{u}} (f : T ⟶ S)
    {F G : Scheme.QCoh T} (a : F ⟶ G)
    (I : InjectiveResolution F.obj) (J : InjectiveResolution G.obj) (i : ℕ) :
    (nativeZariskiLift S).map
        (RingedSpace.Hom.higherDirectImageModuleMap f.toShHom a.hom i) ≫
        nativeSourceResolutionComparison f G J i =
      nativeSourceResolutionComparison f F I i ≫
        (DerivedCategory.homologyFunctor _ (i : ℤ)).map
          ((smallDerivedPushforward .zariski f).map
            ((DerivedCategory.singleFunctor _ 0).map (associatedMap .zariski T a))) := sorry

/-- Descending the coefficient-and-carrier lift is exactly carrier enlargement.
Both maps are identities on lifted sections; the coefficient action is unchanged. -/
def lowerCoefficientCarrierIso {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) (M : SheafOfModules.{u} R) :
    (lowerModuleFunctor R).obj (liftModule M) ≅ SheafOfModules.CarrierUniverseLift.obj R M where
  hom := { val := {
    app U := by
      let A := ((lowerModuleFunctor R).obj (liftModule M)).val.obj U
      let B := (SheafOfModules.CarrierUniverseLift.obj R M).val.obj U
      exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
        A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
          toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
    naturality := by intros; ext x; rfl } }
  inv := { val := {
    app U := by
      let A := (SheafOfModules.CarrierUniverseLift.obj R M).val.obj U
      let B := ((lowerModuleFunctor R).obj (liftModule M)).val.obj U
      exact @ModuleCat.ofHom _ _ (A : Type (u + 1)) (B : Type (u + 1))
        A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
          toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
    naturality := by intros; ext x; rfl } }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

/-- The identity section transport to the legacy associated-module carrier. -/
def associatedLowerCarrierIso (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) :
    (lowerCoefficients τ S).obj (associated τ S F) ≅ smallCarrierUniverseLift τ S F.obj := by
  cases τ
  · exact lowerCoefficientCarrierIso _ (small .zariski S F.obj)
  · exact lowerCoefficientCarrierIso _ (small .etale S F.obj)

/-- Source coordinates at the precise native higher-direct-image endpoint of
`higherDirectImageComparison_source_isomorphic`. This is incremental data;
that legacy proposition is never used to select a witness. -/
def comparisonSourceNativeCarrierIso (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    (lowerCoefficients τ S).obj (comparisonSource τ f F i) ≅
      smallCarrierUniverseLift τ S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i) :=
  (lowerCoefficients τ S).mapIso (comparisonSourceNativeIso τ f F I i) ≪≫
    associatedLowerCarrierIso τ S
      ⟨RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i, inferInstance⟩

/-- The canonical source morphism to the native legacy endpoint. -/
def comparisonSourceNativeCarrierMap (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    (lowerCoefficients τ S).obj (comparisonSource τ f F i) ⟶
      smallCarrierUniverseLift τ S
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i) :=
  (comparisonSourceNativeCarrierIso τ f F I i).hom

/-- Invertibility of the specified source coordinate morphism. -/
theorem comparisonSourceNativeCarrierMap_isIso (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    IsIso (comparisonSourceNativeCarrierMap τ f F I i) := by
  change IsIso (comparisonSourceNativeCarrierIso τ f F I i).hom
  infer_instance

/-- The source map is descent of the displayed cohomological coordinates,
followed by the identity on carrier-lifted sections. -/
@[simp] theorem comparisonSourceNativeCarrierMap_eq (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (I : InjectiveResolution F.obj) (i : ℕ) :
    comparisonSourceNativeCarrierMap τ f F I i =
      (lowerCoefficients τ S).map (comparisonSourceNativeIso τ f F I i).hom ≫
        (associatedLowerCarrierIso τ S
          ⟨RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i, inferInstance⟩).hom := rfl

/-- Coefficient maps on the native legacy endpoint are the actual native
higher direct image maps, followed by pullback sections and carrier lift. -/
def nativeHigherDirectImageCarrierMap (τ : SmallStandardTopology) {T S : Scheme.{u}}
    (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {F G : Scheme.QCoh T} (a : F ⟶ G) (i : ℕ) :
    smallCarrierUniverseLift τ S (RingedSpace.Hom.higherDirectImageModule f.toShHom F.obj i) ⟶
      smallCarrierUniverseLift τ S (RingedSpace.Hom.higherDirectImageModule f.toShHom G.obj i) :=
  (SheafOfModules.CarrierUniverseLift.functor (smallStructureSheaf τ S)).map
    (⟨(Modules.pullbackSectionsFunctor (SmallStandardTopology.toOver τ S)).map
      (RingedSpace.Hom.higherDirectImageModuleMap f.toShHom a.hom i)⟩)

/-- Naturality at the native endpoint, with no condition on the chosen pair
of native resolutions. The identity case gives resolution independence. -/
theorem comparisonSourceNativeCarrierMap_naturality (τ : SmallStandardTopology)
    {T S : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {F G : Scheme.QCoh T} (a : F ⟶ G)
    (I : InjectiveResolution F.obj) (J : InjectiveResolution G.obj) (i : ℕ) :
    (lowerCoefficients τ S).map ((epsilon τ S).modulePullback.map
      ((DerivedCategory.homologyFunctor _ (i : ℤ)).map
        ((smallDerivedPushforward .zariski f).map
          ((DerivedCategory.singleFunctor _ 0).map (associatedMap .zariski T a))))) ≫
        comparisonSourceNativeCarrierMap τ f G J i =
      comparisonSourceNativeCarrierMap τ f F I i ≫ nativeHigherDirectImageCarrierMap τ f a i := sorry

end Derived

end AlgebraicGeometry.Scheme.AssociatedModule.HigherDirectImageComparison
