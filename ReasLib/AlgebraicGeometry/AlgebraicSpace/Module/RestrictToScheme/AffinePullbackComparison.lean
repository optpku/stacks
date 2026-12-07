module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PullbackComparisonBasic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-! # Affine invertibility of the specified pullback tensor comparison -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory

noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Modules.SchemeRestriction
open CategoryTheory.Sheaf.InternalModule RingedSite.ToposHom
variable {S : Scheme.{u}} {T Z : Over S}

/-! Invertibility is detected using the actual represented-module unit and
the kernel and cokernel of the extension counit. The adjunction calculation
identifies the resulting arrow with the specified mate before using tensor coordinates. -/

open Scheme.Modules.PullbackSections

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem pullbackTensorComparison_isIso_affine (t : T ⟶ Z) (M : (ofOver Z).Modules)
    [IsAffine T.left] [IsAffine Z.left] (hM : M.IsQuasicoherent) :
    IsIso (pullbackTensorComparison t M) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction t.left
  let B := RestrictToScheme.extensionAdjunction T
  let C := RestrictToScheme.extensionAdjunction Z
  let D := Modules.pullbackPushforwardAdjunction (ofOverMap t)
  let N := (Modules.restrictToScheme Z).obj M
  let P := (Scheme.Modules.pullback t.left).obj N
  let e := RestrictToScheme.extensionPullbackIso t
  let f := e.hom.app N ≫
    (Modules.pullback (ofOverMap t)).map (C.counit.app M)
  have ht : B.homEquiv _ _ f = pullbackComparison t M := by
    apply (A.homEquiv _ _).injective
    rw [← Equiv.trans_apply,
      ← congrFun (congrFun (Adjunction.comp_homEquiv A B) _) _]
    change (A.comp B).homEquiv _ _
      ((RestrictToScheme.extensionPullbackIso t).hom.app _ ≫
        (Modules.pullback (ofOverMap t)).map (C.counit.app M)) = _
    dsimp only [RestrictToScheme.extensionPullbackIso]
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app]
    rw [← Adjunction.homEquiv_unit]
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    change C.homEquiv _ _
      (D.homEquiv _ _ ((Modules.pullback (ofOverMap t)).map (C.counit.app M))) ≫
        (RestrictToScheme.pushforwardComparisonIso t).hom.app
          ((Modules.pullback (ofOverMap t)).obj M) = _
    have hn := D.unit.naturality (C.counit.app M)
    simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hn
    rw [D.homEquiv_unit]
    erw [← hn]
    rw [C.homEquiv_naturality_right, ← C.homEquiv_symm_id M,
      Equiv.apply_symm_apply]
    simp only [Category.id_comp]
    exact (A.homEquiv _ _).apply_symm_apply _ |>.symm
  haveI : N.IsQuasicoherent := Modules.restrictToScheme_isQuasicoherent Z M hM
  haveI : P.IsQuasicoherent := inferInstance
  haveI : IsIso (B.unit.app P) := by
    letI : IsIso (RestrictToScheme.extensionToRepresentedModule T P inferInstance) :=
      (RestrictToScheme.extensionRepresentedModuleIso T P inferInstance).isIso_hom
    exact IsIso.of_isIso_fac_right
      (RestrictToScheme.extensionToRepresentedModule_transpose T P inferInstance)
  haveI : IsIso (C.counit.app M) :=
    RestrictToScheme.extensionCounit_isIso_of_quasicoherent Z M hM
  haveI : IsIso f := by dsimp only [f]; infer_instance
  haveI : IsIso (pullbackComparison t M) := by
    rw [← ht, B.homEquiv_unit]
    infer_instance
  haveI : IsIso ((pullbackComparison t M).val.app (op ⊤)) :=
    inferInstanceAs (IsIso ((SheafOfModules.evaluation T.left.ringCatSheaf (op ⊤)).map
      (pullbackComparison t M)))
  haveI : IsIso (tensorToSections t.left N) := tensorToSections_isIso t.left N
  rw [← tensorToSections_pullbackComparison]
  infer_instance


end AlgebraicGeometry.AlgebraicSpace.Modules.SchemeRestriction
