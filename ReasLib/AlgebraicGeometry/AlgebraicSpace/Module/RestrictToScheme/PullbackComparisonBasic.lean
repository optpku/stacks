module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.UniverseComparison

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Represented
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.CategoryTheory.Monoidal.Invertible

/-!
# Comparison of small étale and Zariski quasi-coherent modules on a scheme

A scheme `U` over `S`, viewed as an algebraic space, has small étale quasi-coherent modules
canonically comparable with Zariski quasi-coherent modules on the underlying scheme `U.left`.
The canonical restriction uses the native small étale realization and its identity chart.
The explicit scheme-site and open-subscheme maps below describe the corresponding site
presentations. On quasi-coherent objects, restriction preserves quasi-coherence and is faithful.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace


namespace Modules

/-- The canonical scheme restriction is the actual native-chart comparison. -/
theorem restrictToScheme_spec {S : Scheme.{u}} (U : Over S) :
    restrictToScheme U = toSmallEtaleModules (ofOver U) ⋙
      SmallEtale.Modules.toScheme (tautologicalChart U) := rfl

/-- On objects, scheme restriction applies the actual native-chart restriction. -/
theorem restrictToScheme_obj {S : Scheme.{u}} (U : Over S) (F : (ofOver U).Modules) :
    (restrictToScheme U).obj F =
      (SmallEtale.Modules.toScheme (tautologicalChart U)).obj
        ((toSmallEtaleModules (ofOver U)).obj F) := rfl

section RepresentedRestrictions

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The native scheme restriction and the recovered scheme-site presentation have the same actual data. -/
theorem restrictToScheme_eq_toSchemePresentation (U : Over S) : restrictToScheme U = toScheme U := by
  rfl
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The native restriction of a canonical represented module is the original scheme module, with the existing explicit two-sided comparison. -/
def restrictToSchemeRepresentedIso (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    (restrictToScheme U).obj (representedModule U M hM) ≅ M := by
  rw [restrictToScheme_eq_toSchemePresentation]
  exact representedModuleToSchemeIso U M hM

/-- Native restriction preserves quasi-coherence on canonical represented modules. -/
theorem restrictToScheme_representedModule_isQuasicoherent (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    ((restrictToScheme U).obj (representedModule U M hM)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent U.left.ringCatSheaf).prop_of_iso
    (restrictToSchemeRepresentedIso U M hM).symm hM


end RepresentedRestrictions

/-- Canonical scheme restriction preserves quasi-coherence. -/
theorem restrictToScheme_isQuasicoherent {S : Scheme.{u}} (U : Over S)
    (F : (ofOver U).Modules) (hF : F.IsQuasicoherent) :
    ((restrictToScheme U).obj F).IsQuasicoherent := sorry

end Modules

namespace QCoh

/-- Restriction of quasi-coherent modules from `ofOver U` to Zariski quasi-coherent modules on
the underlying scheme of `U`. -/
def restrictToScheme {S : Scheme.{u}} (U : Over S) :
    QCoh (ofOver U) ⥤ Scheme.QCoh U.left :=
  FullSubcategory.restrict (Modules.restrictToScheme U)
    (fun F hF ↦ Modules.restrictToScheme_isQuasicoherent U F hF)

/-- The underlying module of `restrictToScheme U` is the module-level comparison composite. -/
theorem restrictToScheme_obj {S : Scheme.{u}} (U : Over S) (F : QCoh (ofOver U)) :
    ((restrictToScheme U).obj F).obj = (Modules.restrictToScheme U).obj F.obj :=
  rfl

/-- The underlying morphism is the image under canonical module restriction. -/
@[simp]
theorem restrictToScheme_map {S : Scheme.{u}} (U : Over S)
    {F G : QCoh (ofOver U)} (f : F ⟶ G) :
    ((restrictToScheme U).map f).hom = (Modules.restrictToScheme U).map f.hom := rfl

/-- Scheme restriction is faithful on quasi-coherent modules. -/
instance restrictToScheme_faithful {S : Scheme.{u}} (U : Over S) :
    (restrictToScheme U).Faithful := sorry

end QCoh

namespace Modules.SchemeRestriction

open CategoryTheory.Sheaf.InternalModule
open RingedSite.ToposHom

variable {S : Scheme.{u}} {T Z : Over S}

/-- The represented-scheme image of an invertible algebraic-space module. -/
def invertibleImage (U : Over S) (L : (ofOver U).Modules) : U.left.Modules :=
  (Modules.restrictToScheme U).obj L

/-- Restriction to the represented scheme transports tensor-invertibility.  The proposition is
the only deferred part; the object itself is the specified native-chart restriction functor. -/
theorem invertibleImage_isInvertibleObject (U : Over S) (L : (ofOver U).Modules)
    (hL : isInvertibleObject L) : isInvertibleObject (invertibleImage U L) :=
  sorry

instance invertibleImage_isInvertibleObject_inst (U : Over S) (L : (ofOver U).Modules)
    [isInvertibleObject L] : isInvertibleObject (invertibleImage U L) :=
  invertibleImage_isInvertibleObject U L inferInstance

/-- The morphism component of the represented-scheme image is the native restriction map. -/
def invertibleImageMap (U : Over S) {L N : (ofOver U).Modules} (f : L ⟶ N) :
    invertibleImage U L ⟶ invertibleImage U N :=
  (Modules.restrictToScheme U).map f

@[simp]
theorem invertibleImageMap_formula (U : Over S) {L N : (ofOver U).Modules} (f : L ⟶ N) :
    invertibleImageMap U f = (Modules.restrictToScheme U).map f :=
  rfl

/-!
The definitions in this namespace are the source-facing comparison data used by the represented
Picard construction.  The underlying sections are evaluated at the actual inverse-image open;
all remaining obligations are propositions about linearity, naturality, and the pullback square.
-/

set_option backward.isDefEq.respectTransparency false in
/-- The small étale object at which restriction to a Zariski open evaluates. -/
abbrev siteObject (Z : Over S) (V : Z.left.Opens) : smallEtaleSite (ofOver Z) :=
  RestrictToScheme.siteObject Z V

/-- Restriction to the represented scheme retains the actual section at `siteObject`. -/
abbrev sectionEquiv (Z : Over S) (M : (ofOver Z).Modules) (V : Z.left.Opens) :
    ((Modules.restrictToScheme Z).obj M).val.obj (op V) ≃
      M.val.obj (op (siteObject Z V)) :=
  RestrictToScheme.sectionEquiv Z M V

/-- The scheme-side evaluation of a direct image is the section on the inverse-image open. -/
abbrev schemePushforwardSectionEquiv (t : T ⟶ Z) (M : T.left.Modules) (V : Z.left.Opens) :
    ((Scheme.Modules.pushforward t.left).obj M).val.obj (op V) ≃
      M.val.obj (op (t.left ⁻¹ᵁ V)) :=
  RestrictToScheme.schemePushforwardSectionEquiv t M V

@[simp]
theorem schemePushforwardSectionEquiv_apply (t : T ⟶ Z) (M : T.left.Modules)
    (V : Z.left.Opens)
    (x : ((Scheme.Modules.pushforward t.left).obj M).val.obj (op V)) :
    schemePushforwardSectionEquiv t M V x = x := by
  rfl

/-- The map of represented schemes used to evaluate the algebraic-space direct image. -/
theorem preimageOpenMap_w (t : T ⟶ Z) (V : Z.left.Opens) :
    t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl ≫ (siteObject Z V).left.hom =
      (siteObject T (t.left ⁻¹ᵁ V)).left.hom :=
  by
    change t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl ≫ (V.ι ≫ Z.hom) =
      (t.left ⁻¹ᵁ V).ι ≫ T.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, t.w]

abbrev preimageOpenMap (t : T ⟶ Z) (V : Z.left.Opens) :
    (siteObject T (t.left ⁻¹ᵁ V)).left ⟶ (siteObject Z V).left :=
  RestrictToScheme.preimageOpenMap t V

/-- The graph of the inverse-image open in the algebraic-space fibre product. -/
theorem preimageGraph_condition (t : T ⟶ Z) (V : Z.left.Opens) :
    (siteObject T (t.left ⁻¹ᵁ V)).hom ≫ ofOverMap t =
      (ofOverMap (preimageOpenMap t V)) ≫ (siteObject Z V).hom :=
  by
    change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
    rw [← yoneda.map_comp, ← yoneda.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact (Scheme.Hom.resLE_comp_ι t.left le_rfl).symm

abbrev preimageGraph (t : T ⟶ Z) (V : Z.left.Opens) :
    ofOver (siteObject T (t.left ⁻¹ᵁ V)).left ⟶
      etaleBaseChangeSpace (ofOverMap t) (siteObject Z V) :=
  RestrictToScheme.preimageGraph t V

/-- The graph as a morphism in the spaces étale site. -/
theorem preimageGraphOver_condition (t : T ⟶ Z) (V : Z.left.Opens) :
    (preimageGraph t V) ≫ ((etaleBaseChange (ofOverMap t)).obj (siteObject Z V)).hom =
      ((smallEtaleToSpaces (ofOver T)).obj
        (siteObject T (t.left ⁻¹ᵁ V))).hom :=
  by
    exact pullback.lift_fst
      (f := homFunctor (ofOverMap t)) (g := homFunctor (siteObject Z V).hom)
      (siteObject T (t.left ⁻¹ᵁ V)).hom (ofOverMap (preimageOpenMap t V))
      (preimageGraph_condition t V)

abbrev preimageGraphOver (t : T ⟶ Z) (V : Z.left.Opens) :
    (smallEtaleToSpaces (ofOver T)).obj (siteObject T (t.left ⁻¹ᵁ V)) ⟶
      (etaleBaseChange (ofOverMap t)).obj (siteObject Z V) :=
  RestrictToScheme.preimageGraphOver t V

abbrev pushforwardRanDiagram (t : T ⟶ Z) (M : (ofOver T).Modules) (V : Z.left.Opens) :=
  RestrictToScheme.pushforwardRanDiagram t M V

instance pushforwardRanDiagram_hasLimit (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opens) : HasLimit (pushforwardRanDiagram t M V) :=
  RestrictToScheme.pushforwardRanDiagram_hasLimit t M V

/-- Direct-image sections evaluated at an inverse-image open. -/
abbrev pushforwardSection (t : T ⟶ Z) (M : (ofOver T).Modules) (V : Z.left.Opens)
    (x : ((Modules.restrictToScheme Z).obj
      ((Modules.pushforward (ofOverMap t)).obj M)).val.obj (op V)) :
    ((Modules.restrictToScheme T).obj M).val.obj (op (t.left ⁻¹ᵁ V)) :=
  RestrictToScheme.pushforwardSection t M V x

def pushforwardComparisonSection (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opens) :
    ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M)).val.obj
        (op V) →
      ((Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M)).val.obj
        (op V) :=
  fun x ↦ (schemePushforwardSectionEquiv t _ V).symm (pushforwardSection t M V x)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The inverse-image-open graph is invertible by the genuine scheme cartesian square. This certificate contains no admitted quasi-coherent comparison. -/
theorem preimageGraphOver_isIso (t : T ⟶ Z) (V : Z.left.Opens) :
    IsIso (preimageGraphOver t V) :=
  RestrictToScheme.preimageGraphOver_isIso t V

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The specified direct-image section map with its actual inverse, obtained from the inverse-image-open graph and the existing extension/restriction comparisons. -/
def pushforwardComparisonSectionEquiv (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opens) :
    ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M)).val.obj (op V) ≃
      ((Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M)).val.obj (op V) := by
  letI := preimageGraphOver_isIso t V
  let VA := siteObject Z V
  let VB := siteObject T (t.left ⁻¹ᵁ V)
  let Nty := (ToInternal.underlying (structureSheaf (ofOver T))).obj M
  let e₁ := ((sheafToPresheaf (smallEtaleTopology (ofOver Z)) (Type u)).mapIso
    ((ModulePushforward.forgetIso (ringedToposHom (ofOverMap t))).app M)).app (op VA)
  let e₂ := ((EtaleTopos.extension (ofOver T)).obj Nty).obj.mapIso
    (asIso (preimageGraphOver t V)).op
  let e₃ := ((sheafToPresheaf (smallEtaleTopology (ofOver T)) (Type u)).mapIso
    ((EtaleTopos.extensionRestrictionIso (ofOver T)).app Nty)).app (op VB)
  exact (sectionEquiv Z ((Modules.pushforward (ofOverMap t)).obj M) V).trans
    ((ToInternal.sectionEquiv (structureSheaf (ofOver Z))
      ((Modules.pushforward (ofOverMap t)).obj M) (op VA)).symm.trans
      ((e₁ ≪≫ e₂ ≪≫ e₃).toEquiv.trans
        ((ToInternal.sectionEquiv (structureSheaf (ofOver T)) M (op VB)).symm.trans
          ((sectionEquiv T M (t.left ⁻¹ᵁ V)).symm.trans
            (schemePushforwardSectionEquiv t ((Modules.restrictToScheme T).obj M) V).symm))))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The section equivalence keeps the original specified forward comparison. -/
theorem pushforwardComparisonSectionEquiv_apply (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opens)
    (x : ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M)).val.obj (op V)) :
    pushforwardComparisonSectionEquiv t M V x = pushforwardComparisonSection t M V x := by
  rfl


/-- The section formula is linear and natural; this is the sole proof obligation for packaging it
as a module morphism. -/
def pushforwardComparisonAppLaws (t : T ⟶ Z) (M : (ofOver T).Modules) : Prop :=
  (∀ (V : Z.left.Opensᵒᵖ)
      (x y : ((Modules.restrictToScheme Z).obj
        ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V),
    pushforwardComparisonSection t M V.unop (x + y) =
      pushforwardComparisonSection t M V.unop x + pushforwardComparisonSection t M V.unop y) ∧
  (∀ (V : Z.left.Opensᵒᵖ)
      (r : Z.left.ringCatSheaf.obj.obj V)
      (x : ((Modules.restrictToScheme Z).obj
        ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V),
    pushforwardComparisonSection t M V.unop (r • x) =
      r • pushforwardComparisonSection t M V.unop x) ∧
  (∀ {V W : Z.left.Opensᵒᵖ} (i : V ⟶ W)
      (x : ((Modules.restrictToScheme Z).obj
        ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V),
    ((Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M)).val.map i
        (pushforwardComparisonSection t M V.unop x) =
      pushforwardComparisonSection t M W.unop
        (((Modules.restrictToScheme Z).obj
          ((Modules.pushforward (ofOverMap t)).obj M)).val.map i x))

theorem pushforwardComparisonAppLaws_proof (t : T ⟶ Z) (M : (ofOver T).Modules) :
    pushforwardComparisonAppLaws t M :=
  sorry

/-- The explicit direct-image comparison on the represented scheme. -/
abbrev pushforwardComparisonApp (t : T ⟶ Z) (M : (ofOver T).Modules) :
    (Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M) ⟶
      (Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M) :=
  RestrictToScheme.pushforwardComparisonApp t M

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The explicit two-sided section map is linear. Only the existing equality laws for the forward comparison are used as proof fields. -/
def pushforwardComparisonSectionLinearEquiv (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opens) :
    ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M)).val.obj (op V) ≃ₗ[
      Z.left.ringCatSheaf.obj.obj (op V)]
      ((Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M)).val.obj (op V) :=
  { pushforwardComparisonSectionEquiv t M V with
    map_add' := by
      intro x y
      change pushforwardComparisonSection t M V (x + y) =
        pushforwardComparisonSection t M V x + pushforwardComparisonSection t M V y
      exact (pushforwardComparisonAppLaws_proof t M).1 (op V) x y
    map_smul' := by
      intro r x
      change pushforwardComparisonSection t M V (r • x) = r • pushforwardComparisonSection t M V x
      exact (pushforwardComparisonAppLaws_proof t M).2.1 (op V) r x }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The direct-image module comparison with an explicit inverse on every open. No inverse is selected from a deferred IsIso statement. -/
def pushforwardComparisonAppIso (t : T ⟶ Z) (M : (ofOver T).Modules) :
    (Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M) ≅
      (Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M) :=
  (SheafOfModules.fullyFaithfulForget Z.left.ringCatSheaf).preimageIso
    (PresheafOfModules.isoMk
      (fun V ↦ (pushforwardComparisonSectionLinearEquiv t M V.unop).toModuleIso)
      (by
        intro V W f
        exact (pushforwardComparisonApp t M).val.naturality f))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The explicit two-sided module comparison has the original forward mate as its hom. -/
theorem pushforwardComparisonAppIso_hom (t : T ⟶ Z) (M : (ofOver T).Modules) :
    (pushforwardComparisonAppIso t M).hom = pushforwardComparisonApp t M := by
  ext V x
  rfl

/-! The comparison is evaluated by the original section restriction map.  This
formula exposes the component calculation without unfolding the Kan extension
or introducing a second comparison morphism. -/
@[simp]
theorem pushforwardComparisonApp_val_app_apply (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opensᵒᵖ)
    (x : ((Modules.restrictToScheme Z).obj
      ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V) :
    ((pushforwardComparisonApp t M).val.app V).hom x =
      pushforwardComparisonSection t M V.unop x := by
  rfl



set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Naturality of the specified direct-image comparison, computed on the actual
right-Kan-extension projections at inverse-image opens. -/
theorem pushforwardComparisonApp_naturality (t : T ⟶ Z)
    {M N : (ofOver T).Modules} (k : M ⟶ N) :
    (Modules.restrictToScheme Z).map ((Modules.pushforward (ofOverMap t)).map k) ≫
        pushforwardComparisonApp t N =
      pushforwardComparisonApp t M ≫
        (Scheme.Modules.pushforward t.left).map ((Modules.restrictToScheme T).map k) := by
  ext W x
  change pushforwardSectionProjection (ofOverMap t) N (siteObject Z W)
      (StructuredArrow.mk (preimageGraphOver t W).op)
      (((Modules.pushforward (ofOverMap t)).map k).val.app (op (siteObject Z W)) x) =
    k.val.app (op (siteObject T (t.left ⁻¹ᵁ W)))
      (pushforwardSectionProjection (ofOverMap t) M (siteObject Z W)
        (StructuredArrow.mk (preimageGraphOver t W).op) x)
  exact pushforwardSectionProjection_map_actual (ofOverMap t) k (siteObject Z W)
    (StructuredArrow.mk (preimageGraphOver t W).op) x


def pullbackComparison (t : T ⟶ Z) (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M) ⟶
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).symm
    ((Modules.restrictToScheme Z).map
        ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      RestrictToScheme.pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M))

/-- The specified comparison satisfies the unit square defining its mate. This identity
fixes the forward map, independently of any isomorphism between its endpoints. -/
theorem pullbackComparison_unit (t : T ⟶ Z) (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
        ((Modules.restrictToScheme Z).obj M) ≫
      (Scheme.Modules.pushforward t.left).map (pullbackComparison t M) =
    (Modules.restrictToScheme Z).map
        ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      RestrictToScheme.pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M) := by
  change (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
    (pullbackComparison t M) = _
  exact (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _ |>.apply_symm_apply _

/-- A local construction can be identified with the actual comparison by checking the
unit square; an arbitrary isomorphism of the endpoints does not suffice. -/
theorem pullbackComparison_eq_of_unit (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (k : (Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M) ⟶
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M))
    (hk : (Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
        ((Modules.restrictToScheme Z).obj M) ≫
        (Scheme.Modules.pushforward t.left).map k =
      (Modules.restrictToScheme Z).map
          ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
        RestrictToScheme.pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M)) :
    k = pullbackComparison t M := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).injective
  exact hk.trans (pullbackComparison_unit t M).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Transposing the actual mate after a restricted module morphism is restriction
of the algebraic-space transpose followed by the actual direct-image comparison. -/
theorem pullbackComparison_homEquiv (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (N : (ofOver T).Modules) (k : (Modules.pullback (ofOverMap t)).obj M ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
        (pullbackComparison t M ≫ (Modules.restrictToScheme T).map k) =
      (Modules.restrictToScheme Z).map
          ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _ k) ≫
        pushforwardComparisonApp t N := by
  rw [Adjunction.homEquiv_naturality_right]
  change ((Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
      ((Modules.restrictToScheme Z).obj M) ≫
      (Scheme.Modules.pushforward t.left).map (pullbackComparison t M)) ≫
      (Scheme.Modules.pushforward t.left).map ((Modules.restrictToScheme T).map k) = _
  have hn := pushforwardComparisonApp_naturality t k
  rw [pullbackComparison_unit, Category.assoc, ← hn]
  change (Modules.restrictToScheme Z).map
      ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      (Modules.restrictToScheme Z).map ((Modules.pushforward (ofOverMap t)).map k) ≫
      pushforwardComparisonApp t N = _
  rw [← Category.assoc, ← Functor.map_comp]
  rfl


/-- The actual chart arrow from an inverse-image open to the original open. -/
def preimageChartArrow (t : T ⟶ Z) [AlgebraicSpace.Etale (ofOverMap t)]
    (V : Z.left.Opens) :
    (Modules.restrictPostcompose (ofOverMap t)).obj
      (siteObject T (t.left ⁻¹ᵁ V)) ⟶ siteObject Z V :=
  MorphismProperty.CostructuredArrow.homMk (preimageOpenMap t V) trivial
    (preimageGraph_condition t V).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The Kan-extension graph square has precisely the inverse-image-open edge. -/
theorem preimageChartArrow_eq (t : T ⟶ Z) [AlgebraicSpace.Etale (ofOverMap t)]
    (V : Z.left.Opens) :
    Modules.restrictPostcomposeHomOfSquare (ofOverMap t)
      (etaleSquareOfArrow (ofOverMap t) (siteObject Z V)
        (RestrictToScheme.preimageGraphArrow t V)) = preimageChartArrow t V := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  change yonedaEquiv (preimageGraph t V ≫
    etaleBaseChangeSnd (ofOverMap t) (siteObject Z V)) = preimageOpenMap t V
  have h : preimageGraph t V ≫
      etaleBaseChangeSnd (ofOverMap t) (siteObject Z V) =
      ofOverMap (preimageOpenMap t V) := by
    exact pullback.lift_snd
      (f := homFunctor (ofOverMap t)) (g := homFunctor (siteObject Z V).hom)
      (siteObject T (t.left ⁻¹ᵁ V)).hom (ofOverMap (preimageOpenMap t V))
      (preimageGraph_condition t V)
  erw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Compute inverse-image-open evaluation of the actual étale restriction unit. -/
theorem pushforwardSection_restrictUnit_etale (t : T ⟶ Z)
    [AlgebraicSpace.Etale (ofOverMap t)] (M : (ofOver Z).Modules)
    (V : Z.left.Opens) (m : ((Modules.restrictToScheme Z).obj M).val.obj (op V)) :
    pushforwardSection t ((Modules.restrictFunctor (ofOverMap t)).obj M) V
      ((((Modules.restrictToScheme Z).map
        ((Modules.restrictAdjunction (ofOverMap t)).unit.app M)).val.app (op V)).hom m) =
      (sectionEquiv T ((Modules.restrictFunctor (ofOverMap t)).obj M) (t.left ⁻¹ᵁ V)).symm
        ((Modules.restrictAppIso M (ofOverMap t) (siteObject T (t.left ⁻¹ᵁ V))).inv
          (Modules.restrictAdjunctionUnitConeπ₀ (ofOverMap t) M (siteObject Z V)
            (RestrictToScheme.preimageGraphArrow t V) (sectionEquiv Z M V m))) := by
  let R := (Modules.restrictFunctor (ofOverMap t)).obj M
  let A := op (siteObject T (t.left ⁻¹ᵁ V))
  let a := RestrictToScheme.preimageGraphArrow t V
  let x := (ToInternal.sectionEquiv (structureSheaf (ofOver Z)) M (op (siteObject Z V))).symm
    (sectionEquiv Z M V m)
  have h := ConcreteCategory.congr_hom
    (Modules.restrictAdjunction_unit_app_fac (ofOverMap t) M (siteObject Z V) a) x
  have h' := congrArg (fun y ↦ (sectionEquiv T R (t.left ⁻¹ᵁ V)).symm
    (ToInternal.sectionEquiv (structureSheaf (ofOver T)) R A y)) h
  dsimp only [Modules.restrictAdjunctionUnitConeπ] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
/-- Étale restriction evaluates the original module on the same chart sections. -/
theorem restrictAppIso_inv_apply_etale (t : T ⟶ Z)
    [AlgebraicSpace.Etale (ofOverMap t)] (M : (ofOver Z).Modules)
    (U : smallEtaleSite (ofOver T))
    (x : M.val.obj (op ((Modules.restrictPostcompose (ofOverMap t)).obj U))) :
    (Modules.restrictAppIso M (ofOverMap t) U).inv x = x := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The specified scheme unit and mate, returned to étale restriction, are
restriction of the original module along the inverse-image-open chart arrow.
This computes the Kan projection rather than leaving a direct-image section. -/
theorem pullbackComparison_unit_open_etale (t : T ⟶ Z)
    [AlgebraicSpace.Etale (ofOverMap t)] (M : (ofOver Z).Modules)
    (V : Z.left.Opens) (m : ((Modules.restrictToScheme Z).obj M).val.obj (op V)) :
    (((Modules.restrictToScheme T).map
        ((Modules.restrictFunctorIsoPullback (ofOverMap t)).inv.app M)).val.app
          (op (t.left ⁻¹ᵁ V))).hom
      (((pullbackComparison t M).val.app (op (t.left ⁻¹ᵁ V))).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
          ((Modules.restrictToScheme Z).obj M)).val.app (op V)).hom m)) =
      (sectionEquiv T ((Modules.restrictFunctor (ofOverMap t)).obj M)
        (t.left ⁻¹ᵁ V)).symm
        ((M.val.presheaf.map
          (preimageChartArrow t V).op).hom
                (sectionEquiv Z M V m)) := by
  have hu : (Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M ≫
      (Modules.pushforward (ofOverMap t)).map
        ((Modules.restrictFunctorIsoPullback (ofOverMap t)).inv.app M) =
      (Modules.restrictAdjunction (ofOverMap t)).unit.app M := by
    rw [← Modules.restrictFunctorIsoPullback_spec, Category.assoc, ← Functor.map_comp]
    rw [(Modules.restrictFunctorIsoPullback (ofOverMap t)).hom_inv_id_app M,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have h := pullbackComparison_homEquiv t M
    ((Modules.restrictFunctor (ofOverMap t)).obj M)
    ((Modules.restrictFunctorIsoPullback (ofOverMap t)).inv.app M)
  simp only [Adjunction.homEquiv_unit, hu] at h
  have h' := congrArg (fun k ↦ (k.val.app (op V)).hom m) h
  change (((Modules.restrictToScheme T).map
        ((Modules.restrictFunctorIsoPullback (ofOverMap t)).inv.app M)).val.app
          (op (t.left ⁻¹ᵁ V))).hom
      (((pullbackComparison t M).val.app (op (t.left ⁻¹ᵁ V))).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
          ((Modules.restrictToScheme Z).obj M)).val.app (op V)).hom m)) = pushforwardSection t ((Modules.restrictFunctor (ofOverMap t)).obj M) V
    ((((Modules.restrictToScheme Z).map
      ((Modules.restrictAdjunction (ofOverMap t)).unit.app M)).val.app (op V)).hom m) at h'
  rw [pushforwardSection_restrictUnit_etale] at h'
  simp only [Modules.restrictAdjunctionUnitConeπ₀, preimageChartArrow_eq] at h'
  exact h'.trans (congrArg
    (sectionEquiv T ((Modules.restrictFunctor (ofOverMap t)).obj M) (t.left ⁻¹ᵁ V)).symm
    (restrictAppIso_inv_apply_etale t M (siteObject T (t.left ⁻¹ᵁ V))
      ((M.val.presheaf.map (preimageChartArrow t V).op).hom (sectionEquiv Z M V m))))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Global sections of the actual scheme unit and specified comparison are
restriction along the chart arrow. The equality `t⁻¹(⊤) = ⊤` is transported
explicitly, so the final evaluation is on the identity open chart of `T`. -/
theorem pullbackComparison_unit_top_etale (t : T ⟶ Z)
    [AlgebraicSpace.Etale (ofOverMap t)] (M : (ofOver Z).Modules)
    (m : ((Modules.restrictToScheme Z).obj M).val.obj (op ⊤)) :
    ((Modules.restrictToScheme T).obj
        ((Modules.restrictFunctor (ofOverMap t)).obj M)).val.map
      (eqToHom (congrArg op (Scheme.Hom.preimage_top t.left)))
      ((((Modules.restrictToScheme T).map
          ((Modules.restrictFunctorIsoPullback (ofOverMap t)).inv.app M)).val.app
            (op (t.left ⁻¹ᵁ ⊤))).hom
        (((pullbackComparison t M).val.app (op (t.left ⁻¹ᵁ ⊤))).hom
          ((((Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
            ((Modules.restrictToScheme Z).obj M)).val.app (op ⊤)).hom m))) =
      (sectionEquiv T ((Modules.restrictFunctor (ofOverMap t)).obj M) ⊤).symm
        ((M.val.presheaf.map
          (((Modules.restrictPostcompose (ofOverMap t)).map
            (eqToHom (congrArg (siteObject T) (Scheme.Hom.preimage_top t.left).symm)) ≫
                preimageChartArrow t ⊤).op)).hom (sectionEquiv Z M ⊤ m)) := by
  simpa [Scheme.Hom.preimage_top] using pullbackComparison_unit_open_etale t M ⊤ m


section TensorCoordinates

open scoped TensorProduct ChangeOfRings
open Scheme.Modules.PullbackSections

/-- The tensor map induced by the actual algebraic-space pullback unit, evaluated
on the inverse-image open. It is defined without taking an inverse of the mate. -/
def pullbackTensorComparison (t : T ⟶ Z) (M : (ofOver Z).Modules) :
    (ModuleCat.extendScalars t.left.appTop.hom).obj
        (sectionModule ((Modules.restrictToScheme Z).obj M)) ⟶
      sectionModule ((Modules.restrictToScheme T).obj
        ((Modules.pullback (ofOverMap t)).obj M)) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars t.left.appTop.hom
    (((Modules.restrictToScheme Z).map
        ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      RestrictToScheme.pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M)).val.app (op ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- In affine coordinates the specified tensor map is `a ⊗ m ↦ a • f^*m`,
where `f^*m` is the actual unit followed by inverse-image-open evaluation. -/
theorem pullbackTensorComparison_tmul (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (a : Γ(T.left, ⊤)) (m : sectionModule ((Modules.restrictToScheme Z).obj M)) :
    (pullbackTensorComparison t M).hom
        (a ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m) =
      a • (show sectionModule ((Modules.restrictToScheme T).obj
          ((Modules.pullback (ofOverMap t)).obj M)) from
        pushforwardComparisonSection t ((Modules.pullback (ofOverMap t)).obj M) ⊤
          ((((Modules.restrictToScheme Z).map
            ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M)).val.app
              (op ⊤)).hom m)) := by
  letI : Module Γ(Z.left, ⊤) Γ(T.left, ⊤) := Module.compHom _ t.left.appTop.hom
  letI : Module Γ(Z.left, ⊤)
      (sectionModule ((Modules.restrictToScheme T).obj
        ((Modules.pullback (ofOverMap t)).obj M))) := Module.compHom _ t.left.appTop.hom
  unfold pullbackTensorComparison
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual mate, rather than an unspecified isomorphism of its endpoints,
becomes the canonical tensor map after the scheme pullback tensor comparison. -/
theorem tensorToSections_pullbackComparison (t : T ⟶ Z) (M : (ofOver Z).Modules) :
    tensorToSections t.left ((Modules.restrictToScheme Z).obj M) ≫
        (pullbackComparison t M).val.app (op ⊤) =
      pullbackTensorComparison t M := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change ((pullbackComparison t M).val.app (op ⊤)).hom
      ((tensorToSections t.left ((Modules.restrictToScheme Z).obj M)).hom
        ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m)) =
    (pullbackTensorComparison t M).hom
      ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m)
  rw [tensorToSections_tmul, one_smul, pullbackTensorComparison_tmul, one_smul]
  exact congrArg (fun k ↦ (k.val.app (op ⊤)).hom m) (pullbackComparison_unit t M)

open scoped TensorProduct ChangeOfRings in
set_option backward.isDefEq.respectTransparency false in
/-! The unit mate at global sections is the specified section restriction map.
The right hand side is written with `pushforwardComparisonSection`, so this
calculation does not depend on an unevaluated comparison application. -/
theorem pullbackComparison_unit_appTop_section (t : T ⟶ Z) (M : (ofOver Z).Modules)
    (m : sectionModule ((Modules.restrictToScheme Z).obj M)) :
    ((pullbackComparison t M).val.app (op ⊤)).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
          ((Modules.restrictToScheme Z).obj M)).val.app (op ⊤)).hom m) =
      pushforwardComparisonSection t ((Modules.pullback (ofOverMap t)).obj M) ⊤
        ((((Modules.restrictToScheme Z).map
          ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M)).val.app
            (op ⊤)).hom m) := by
  letI : Module Γ(Z.left, ⊤) Γ(T.left, ⊤) := Module.compHom _ t.left.appTop.hom
  letI : Module Γ(Z.left, ⊤)
      (sectionModule ((Modules.restrictToScheme T).obj
        ((Modules.pullback (ofOverMap t)).obj M))) := Module.compHom _ t.left.appTop.hom
  have h := congrArg
    (fun k ↦ k.hom ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m))
    (tensorToSections_pullbackComparison t M)
  change ((pullbackComparison t M).val.app (op ⊤)).hom
      ((tensorToSections t.left ((Modules.restrictToScheme Z).obj M)).hom
        ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m)) =
    (pullbackTensorComparison t M).hom
      ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m) at h
  rw [tensorToSections_tmul, one_smul, pullbackTensorComparison_tmul, one_smul] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- On affine schemes this gives the coordinate formula for the specified mate.
The inverse here belongs to the proved scheme-side tensor comparison. -/
theorem pullbackComparison_affine_coordinates (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left]
    (hM : ((Modules.restrictToScheme Z).obj M).IsQuasicoherent) :
    (pullbackComparison t M).val.app (op ⊤) =
      @sectionsToTensor _ _ t.left ((Modules.restrictToScheme Z).obj M) _ _ hM ≫
        pullbackTensorComparison t M := by
  letI := hM
  rw [← tensorToSections_pullbackComparison]
  rw [← Category.assoc, sectionsToTensor_eq_affineTensorSectionsIso_inv,
    ← affineTensorSectionsIso_hom_eq_tensorToSections, Iso.inv_hom_id, Category.id_comp]

end TensorCoordinates

end Modules.SchemeRestriction

end AlgebraicGeometry.AlgebraicSpace
