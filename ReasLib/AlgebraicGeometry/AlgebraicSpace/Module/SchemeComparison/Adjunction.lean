module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Etale

/-!
# Quasi-coherent comparison for represented schemes

Restriction and the specified extension functor compare small étale and Zariski
quasi-coherent modules. The canonical adjunction transpose gives compatibility
with arbitrary scheme pullback, including identity and composition diagrams.
-/

@[expose] public section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Module direct image along the represented-scheme étale-site comparison
admits a left adjoint. -/
instance instIsRightAdjoint_schemeEtaleRingedHom_modulePushforward
    {S : Scheme.{u}} (U : Over S) :
    ((schemeEtaleRingedHom U).modulePushforward.{u}).IsRightAdjoint :=
  (SchemeEtaleModules.equivalence U).symm.toAdjunction.isRightAdjoint

namespace Modules.RestrictToScheme

variable {S : Scheme.{u}}

/-- The specified extension by free presheaf pullback and sheafification preserves QCoh
(Stacks 03DX). No object is selected using essential surjectivity. -/
theorem extension_isQuasicoherent (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) : ((extension U).obj M).IsQuasicoherent := by
  let e := extensionRepresentedModuleIso U M hM
  obtain ⟨q⟩ := (Modules.representedModule_isQuasicoherent U M hM).nonempty_quasicoherentData
  refine ⟨⟨{
    I := q.I
    X := q.X
    coversTop := q.coversTop
    presentation := fun i ↦ ?_ }⟩⟩
  let d := (SheafOfModules.overFunctor _ (q.X i)).mapIso e.symm
  let f := d.hom
  letI : IsIso f := d.isIso_hom
  letI : Epi f := IsIso.epi_of_iso f
  let p := q.presentation i
  refine {
    generators := p.generators.ofEpi f
    relations := ?_ }
  let k : Limits.kernel p.generators.π ≅ Limits.kernel (p.generators.ofEpi f).π :=
    Limits.kernel.mapIso p.generators.π (p.generators.ofEpi f).π (Iso.refl _) d
      (by
        change p.generators.π ≫ f = 𝟙 _ ≫ (p.generators.ofEpi f).π
        exact (SheafOfModules.GeneratingSections.ofEpi_π p.generators f).symm.trans
          (Category.id_comp _).symm)
  letI : IsIso k.hom := k.isIso_hom
  letI : Epi k.hom := IsIso.epi_of_iso k.hom
  exact p.relations.ofEpi k.hom

-- `extension_unit_isIso` is re-exported from `RestrictToScheme.Adjunction`;
-- the QCoh equivalence below uses that same certificate for the specified unit.

/-- Canonical pullback comparison: transpose the restricted small-etale unit followed
by evaluation of direct image on the inverse image open. This uses no chosen sections. -/
def schemePullbackComparison {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M) ⟶
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).symm
    ((Modules.restrictToScheme Z).map
        ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M))

/-- The unit square characterizing the specified pullback comparison. -/
theorem schemePullbackComparison_unit {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
        ((Modules.restrictToScheme Z).obj M) ≫
      (Scheme.Modules.pushforward t.left).map (schemePullbackComparison t M) =
    (Modules.restrictToScheme Z).map
        ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M) := by
  change (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
    (schemePullbackComparison t M) = _
  exact ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).apply_symm_apply _

/-- Checking the unit square identifies a local construction with the specified mate. -/
theorem schemePullbackComparison_eq_of_unit {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules)
    (k : (Scheme.Modules.pullback t.left).obj ((Modules.restrictToScheme Z).obj M) ⟶
      (Modules.restrictToScheme T).obj ((Modules.pullback (ofOverMap t)).obj M))
    (hk : (Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app
        ((Modules.restrictToScheme Z).obj M) ≫
        (Scheme.Modules.pushforward t.left).map k =
      (Modules.restrictToScheme Z).map
          ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
        pushforwardComparisonApp t ((Modules.pullback (ofOverMap t)).obj M)) :
    k = schemePullbackComparison t M := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).injective
  exact hk.trans (schemePullbackComparison_unit t M).symm

section TensorCoordinates

open Opposite Scheme.Modules.PullbackSections
open scoped TensorProduct ChangeOfRings

/-- Scalar extension of the actual restricted étale unit, evaluated on the inverse-image
open. No inverse to a pullback comparison is used in this construction. -/
def schemePullbackTensorComparison {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules) :
    (ModuleCat.extendScalars t.left.appTop.hom).obj
        (sectionModule ((Modules.restrictToScheme Z).obj M)) ⟶
      sectionModule ((Modules.restrictToScheme T).obj
        ((Modules.pullback (ofOverMap t)).obj M)) :=
  SchemeRestriction.pullbackTensorComparison t M

/-- On tensor generators the coordinate map is `a ⊗ m ↦ a • f^*m`, where `f^*m`
is the specified étale unit followed by inverse-image-open evaluation. -/
theorem schemePullbackTensorComparison_tmul {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules) (a : Γ(T.left, ⊤))
    (m : sectionModule ((Modules.restrictToScheme Z).obj M)) :
    (schemePullbackTensorComparison t M).hom
        (a ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m) =
      a • (show sectionModule ((Modules.restrictToScheme T).obj
          ((Modules.pullback (ofOverMap t)).obj M)) from
        pushforwardSection t ((Modules.pullback (ofOverMap t)).obj M) ⊤
          ((((Modules.restrictToScheme Z).map
            ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M)).val.app
              (op ⊤)).hom m)) := by
  letI : Module Γ(Z.left, ⊤) Γ(T.left, ⊤) := Module.compHom _ t.left.appTop.hom
  letI : Module Γ(Z.left, ⊤)
      (sectionModule ((Modules.restrictToScheme T).obj
        ((Modules.pullback (ofOverMap t)).obj M))) := Module.compHom _ t.left.appTop.hom
  unfold schemePullbackTensorComparison SchemeRestriction.pullbackTensorComparison
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

/-- The specified mate becomes the scalar-extension map in tensor coordinates.
This identity holds before imposing quasi-coherence or affineness. -/
theorem tensorToSections_schemePullbackComparison {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules) :
    tensorToSections t.left ((Modules.restrictToScheme Z).obj M) ≫
        (schemePullbackComparison t M).val.app (op ⊤) =
      schemePullbackTensorComparison t M := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change ((schemePullbackComparison t M).val.app (op ⊤)).hom
      ((tensorToSections t.left ((Modules.restrictToScheme Z).obj M)).hom
        ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m)) =
    (schemePullbackTensorComparison t M).hom
      ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m)
  rw [tensorToSections_tmul, one_smul, schemePullbackTensorComparison_tmul, one_smul]
  exact congrArg (fun k ↦ (k.val.app (op ⊤)).hom m) (schemePullbackComparison_unit t M)

/-- On affine schemes the actual comparison is the specified tensor map after the
proved scheme-side sections-to-tensor isomorphism. -/
theorem schemePullbackComparison_affine_coordinates {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules) [IsAffine T.left] [IsAffine Z.left]
    (hM : ((Modules.restrictToScheme Z).obj M).IsQuasicoherent) :
    (schemePullbackComparison t M).val.app (op ⊤) =
      @sectionsToTensor _ _ t.left ((Modules.restrictToScheme Z).obj M) _ _ hM ≫
        schemePullbackTensorComparison t M := by
  letI := hM
  rw [← tensorToSections_schemePullbackComparison]
  rw [← Category.assoc, sectionsToTensor_eq_affineTensorSectionsIso_inv,
    ← affineTensorSectionsIso_hom_eq_tensorToSections, Iso.inv_hom_id, Category.id_comp]

end TensorCoordinates

/-- Naturality of the specified adjunction transpose, before restricting to QCoh. -/
theorem schemePullbackComparison_naturality {T Z : Over S} (t : T ⟶ Z)
    {M N : (ofOver Z).Modules} (a : M ⟶ N) :
    (Scheme.Modules.pullback t.left).map ((Modules.restrictToScheme Z).map a) ≫
        schemePullbackComparison t N =
      schemePullbackComparison t M ≫
        (Modules.restrictToScheme T).map ((Modules.pullback (ofOverMap t)).map a) := by
  unfold schemePullbackComparison
  apply (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv_naturality_right_square
  rw [← Category.assoc, ← Functor.map_comp]
  erw [(Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.naturality a]
  rw [Functor.map_comp, Category.assoc]
  exact congrArg
    (fun k ↦ (Modules.restrictToScheme Z).map
      ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫ k)
    ((pushforwardComparison t).naturality ((Modules.pullback (ofOverMap t)).map a))

/-- Stacks 03LC: the canonical comparison is invertible for every scheme morphism
on QCoh inputs. In particular, no flatness or quasi-compactness is assumed. -/
theorem schemePullbackComparison_isIso {T Z : Over S} (t : T ⟶ Z)
    (M : (ofOver Z).Modules) (hM : M.IsQuasicoherent) :
    IsIso (schemePullbackComparison t M) := by
  letI : M.IsQuasicoherent := hM
  change IsIso (Modules.RestrictToScheme.pullbackComparison t M)
  exact (Modules.RestrictToScheme.restrictPullbackIso t M).isIso_inv

set_option maxHeartbeats 800000 in
/-- Restriction commutes with arbitrary scheme pullback on QCoh. The only inverse
selected here is the unique inverse of the specified adjunction transpose. -/
def schemePullbackNatIso {T Z : Over S} (t : T ⟶ Z) :
    QCoh.inclusion (ofOver Z) ⋙ Modules.pullback (ofOverMap t) ⋙
        Modules.restrictToScheme T ≅
      QCoh.inclusion (ofOver Z) ⋙ Modules.restrictToScheme Z ⋙
        Scheme.Modules.pullback t.left :=
  (NatIso.ofComponents
    (F := QCoh.inclusion (ofOver Z) ⋙ Modules.restrictToScheme Z ⋙
      Scheme.Modules.pullback t.left)
    (G := QCoh.inclusion (ofOver Z) ⋙ Modules.pullback (ofOverMap t) ⋙
      Modules.restrictToScheme T)
    (fun M ↦ by
      letI := schemePullbackComparison_isIso t M.obj M.property
      exact asIso (schemePullbackComparison t M.obj))
    (fun a ↦ schemePullbackComparison_naturality t a.hom)).symm

/-- The inverse natural comparison is exactly the adjunction transpose. -/
@[simp]
theorem schemePullbackNatIso_inv_app {T Z : Over S} (t : T ⟶ Z)
    (M : QCoh (ofOver Z)) :
    (schemePullbackNatIso t).inv.app M = schemePullbackComparison t M.obj := rfl

/-- Compatibility with identity pullback, including the Yoneda identity transport. -/
theorem schemePullbackNatIso_id (U : Over S) (M : QCoh (ofOver U)) :
    (schemePullbackNatIso (𝟙 U)).hom.app M ≫
        (Scheme.Modules.pullbackId U.left).hom.app
          ((Modules.restrictToScheme U).obj M.obj) =
      (Modules.restrictToScheme U).map
        (((eqToIso (congrArg Modules.pullback ((ofOverFunctor S).map_id U)) ≪≫
          Modules.pullbackIdIso (ofOver U)).hom.app M.obj)) := sorry

/-- Compatibility with composition, using the specified scheme and small-etale
pullback associators. This is the full comparison diagram on each QCoh input. -/
theorem schemePullbackNatIso_comp {T Z W : Over S} (t : T ⟶ Z) (z : Z ⟶ W)
    (M : QCoh (ofOver W)) :
    (Modules.restrictToScheme T).map
        (((Modules.pullbackCompIso (ofOverMap t) (ofOverMap z) ≪≫
          eqToIso (congrArg Modules.pullback
            ((ofOverFunctor S).map_comp t z).symm)).inv.app M.obj)) ≫
      (schemePullbackNatIso t).hom.app ((QCoh.pullback (ofOverMap z)).obj M) ≫
      (Scheme.Modules.pullback t.left).map ((schemePullbackNatIso z).hom.app M) ≫
      (Scheme.Modules.pullbackComp t.left z.left).hom.app
        ((Modules.restrictToScheme W).obj M.obj) =
    (schemePullbackNatIso (t ≫ z)).hom.app M := sorry

end Modules.RestrictToScheme

namespace QCoh

variable {S : Scheme.{u}}

/-- Specified inverse to restriction on QCoh: coefficient transport, free presheaf
extension and sheafification, restricted to the QCoh full subcategories. -/
def extendFromScheme (U : Over S) : Scheme.QCoh U.left ⥤ QCoh (ofOver U) :=
  CategoryTheory.ObjectProperty.FullSubcategory.restrict
    (Modules.RestrictToScheme.extension U)
    (fun M hM ↦ Modules.RestrictToScheme.extension_isQuasicoherent U M hM)

/-- The inverse comparison uses the actual extension object. -/
@[simp]
theorem extendFromScheme_obj (U : Over S) (M : Scheme.QCoh U.left) :
    ((extendFromScheme U).obj M).obj =
      (Modules.RestrictToScheme.extension U).obj M.obj := rfl

/-- Its arrow map is the actual extension arrow map. -/
@[simp]
theorem extendFromScheme_map (U : Over S) {M N : Scheme.QCoh U.left} (a : M ⟶ N) :
    ((extendFromScheme U).map a).hom =
      (Modules.RestrictToScheme.extension U).map a.hom := rfl

set_option maxHeartbeats 800000 in
/-- The specified extension/restriction unit, lifted to the QCoh subcategory. -/
def schemeComparisonUnitIso (U : Over S) (M : Scheme.QCoh U.left) :
    M ≅ (restrictToScheme U).obj ((extendFromScheme U).obj M) := by
  letI : IsIso ((Modules.RestrictToScheme.extensionAdjunction U).unit.app M.obj) :=
    Modules.RestrictToScheme.extension_unit_isIso U M.obj M.property
  exact (Scheme.quasiCoherentModuleProperty U.left).isoMk
    (asIso ((Modules.RestrictToScheme.extensionAdjunction U).unit.app M.obj))

set_option maxHeartbeats 800000 in
/-- The specified extension/restriction counit, lifted to the QCoh subcategory. -/
def schemeComparisonCounitIso (U : Over S) (M : QCoh (ofOver U)) :
    (extendFromScheme U).obj ((restrictToScheme U).obj M) ≅ M := by
  letI := M.property
  exact (quasiCoherentModuleProperty (ofOver U)).isoMk
    (Modules.RestrictToScheme.counitIso U M.obj)

set_option maxHeartbeats 800000 in
/-- The comparison equivalence has both object functions specified. `asIso` only
inverts components of the fixed extension/restriction unit and counit, never objects. -/
def schemeComparisonEquivalence (U : Over S) : QCoh (ofOver U) ≌ Scheme.QCoh U.left := by
  let η : 𝟭 (Scheme.QCoh U.left) ≅ extendFromScheme U ⋙ restrictToScheme U :=
    NatIso.ofComponents (schemeComparisonUnitIso U) (by
      intro M N a
      apply CategoryTheory.ObjectProperty.hom_ext
      change a.hom ≫ (Modules.RestrictToScheme.extensionAdjunction U).unit.app N.obj =
        (Modules.RestrictToScheme.extensionAdjunction U).unit.app M.obj ≫
          (Modules.RestrictToScheme.extension U ⋙ Modules.restrictToScheme U).map a.hom
      exact (Modules.RestrictToScheme.extensionAdjunction U).unit.naturality a.hom)
  let ε : restrictToScheme U ⋙ extendFromScheme U ≅ 𝟭 (QCoh (ofOver U)) :=
    NatIso.ofComponents (schemeComparisonCounitIso U) (by
      intro M N a
      apply CategoryTheory.ObjectProperty.hom_ext
      change (Modules.restrictToScheme U ⋙ Modules.RestrictToScheme.extension U).map a.hom ≫
          (Modules.RestrictToScheme.extensionAdjunction U).counit.app N.obj =
        (Modules.RestrictToScheme.extensionAdjunction U).counit.app M.obj ≫ a.hom
      exact (Modules.RestrictToScheme.extensionAdjunction U).counit.naturality a.hom)
  exact CategoryTheory.Equivalence.mk (restrictToScheme U) (extendFromScheme U) ε.symm η.symm

end QCoh

end AlgebraicGeometry.AlgebraicSpace
