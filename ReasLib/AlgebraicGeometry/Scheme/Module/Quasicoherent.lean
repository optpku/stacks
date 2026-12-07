module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasicoherent modules on schemes

Quasicoherent modules form the full subcategory cut out by mathlib's local
`SheafOfModules.IsQuasicoherent` predicate. This file records the closure properties at their
natural level of an arbitrary scheme; affine chapter statements are direct specializations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme

/-- The structure sheaf module of a scheme is quasi-coherent. -/
instance structureSheaf_isQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent := by
  let S := X.ringCatSheaf
  let e : SheafOfModules.free (R := S) PUnit.{u + 1} ≅ SheafOfModules.unit S :=
    coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit S)
  let f : SheafOfModules.free (R := S) PEmpty.{u + 1} ⟶
      SheafOfModules.free (R := S) PUnit.{u + 1} := 0
  have hf : f ≫ e.hom = 0 := by simp only [f, zero_comp]
  let p : (SheafOfModules.unit S).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree f e.hom hf
      (CokernelCofork.IsColimit.ofπ e.hom hf (fun g _ => e.inv ≫ g)
        (fun g _ => by rw [Iso.hom_inv_id_assoc])
        (fun g _ m hm => by rw [← hm, Iso.inv_hom_id_assoc]))
  exact p.isQuasicoherent

/-- The canonical object property of quasi-coherent module sheaves on a scheme.

This is the scheme-level owner used by generic object-property constructions.  The
`QCoh` namespace below provides the categorical view of its full subcategory. -/
@[stacks 01BE "scheme quasicoherent module property"]
abbrev quasiCoherentModuleProperty (X : Scheme.{u}) : ObjectProperty X.Modules :=
  SheafOfModules.isQuasicoherent X.ringCatSheaf

/-- The category of quasicoherent modules in Mathlib's `Scheme.Modules` presentation.

Although the objects agree with `RingedSpace.QCoh X.toRingedSpace`, the two ambient module
categories use distinct category instances. Keeping this full subcategory over `X.Modules`
lets the generic full-subcategory limit and colimit API apply definitionally. -/
@[stacks 01BE "scheme quasicoherent module category"]
abbrev QCoh (X : Scheme.{u}) :=
  (quasiCoherentModuleProperty X).FullSubcategory

namespace QCoh

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The inclusion of quasicoherent modules into all module sheaves. -/
@[stacks 01BE "scheme quasicoherent module inclusion"]
abbrev inclusion (X : Scheme.{u}) : QCoh X ⥤ X.Modules :=
  (quasiCoherentModuleProperty X).ι

/-- Quasicoherent modules on a scheme form a weak Serre class.  This is the
canonical owner of closure under zero objects, kernels, cokernels, extensions,
retracts, and finite products. -/
@[stacks 01IC "weak Serre class of quasicoherent modules",
  stacks 01IE "extension closure of quasicoherent modules"]
instance isWeakSerreClass (X : Scheme.{u}) :
    (quasiCoherentModuleProperty X).IsWeakSerreClass := sorry

/-- On a spectrum the canonical associated-sheaf comparison computes any existing
colimit, including a diagram whose indexing universe is larger than the ring's. -/
theorem isQuasicoherent_of_isColimit_spec (R : CommRingCat.{u})
    {J : Type v} [Category.{w} J] {F : J ⥤ (Spec R).Modules}
    {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).IsQuasicoherent) : c.pt.IsQuasicoherent := by
  classical
  let L := tilde.functor R
  letI : Coreflective L := { R := moduleSpecΓFunctor, adj := tilde.adjunction }
  haveI (j : J) : (F.obj j).IsQuasicoherent := hF j
  let G := F ⋙ moduleSpecΓFunctor
  let e : G ⋙ L ≅ F := NatIso.ofComponents
    (fun j ↦ asIso (F.obj j).fromTildeΓ)
    (fun f ↦ (Modules.fromTildeΓNatTrans.naturality (F.map f)))
  haveI : HasColimit F := ⟨⟨c, hc⟩⟩
  haveI : HasColimit (G ⋙ L) := hasColimit_of_iso e
  haveI : HasColimit G := hasColimit_of_coreflective G L
  have h : L.essImage c.pt := ⟨colimit G,
    ⟨IsColimit.coconePointsIsoOfNatIso
      (isColimitOfPreserves L (colimit.isColimit G)) hc e⟩⟩
  simpa only [L, essImage_tilde] using h

/-- Quasicoherence can be checked on the canonical affine open cover. -/
theorem isQuasicoherent_of_affine_restrictions (X : Scheme.{u}) (M : X.Modules)
    (hM : ∀ U : X.affineOpens, (M.restrict U.property.fromSpec).IsQuasicoherent) :
    M.IsQuasicoherent := by
  classical
  apply SheafOfModules.QuasicoherentData.isQuasicoherent
  refine { I := X.affineOpens, X := fun U ↦ U.val, coversTop := ?_, presentation := ?_ }
  · rw [Opens.coversTop_iff]
    exact X.isBasis_affineOpens.isOpenCover
  · intro U
    let N := M.restrict U.property.fromSpec
    haveI : N.IsQuasicoherent := hM U
    haveI : IsIso N.fromTildeΓ := Modules.isIso_fromTildeΓ_of_isQuasicoherent N
    let A := moduleSpecΓFunctor.obj N
    let p := (presentationTilde A Set.univ (by simp) _ (Submodule.span_eq _)).ofIsIso
      N.fromTildeΓ
    let E := Modules.overEquiv U.val
    let T := Modules.restrictFunctor U.property.isoSpec.hom ⋙ E.inverse
    haveI : PreservesColimitsOfSize.{u, u} T := by
      dsimp [T, E]
      infer_instance
    let e : T.obj N ≅ M.over U.val :=
      E.inverse.mapIso (((Modules.restrictFunctorComp _ _).symm ≪≫
        Modules.restrictFunctorCongr (U.property.isoSpec_hom_fromSpec)).app M) ≪≫
      E.inverse.mapIso ((Modules.overFunctorEquiv U.val).app M).symm ≪≫
      (E.unitIso.app (M.over U.val)).symm
    exact (p.map T ((E.inverse.mapIso (Modules.restrictUnitIso _)) ≪≫
      U.val.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm).ofIsIso e.hom

/-- Quasicoherence is preserved by colimits of every fixed shape on every scheme. -/
@[stacks 01ID "scheme-level colimit closure"]
instance closedUnderColimitsOfShape
    (X : Scheme.{u}) {J : Type v} [Category.{w} J] :
    (quasiCoherentModuleProperty X).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le M h := by
    obtain ⟨p⟩ := h
    apply isQuasicoherent_of_affine_restrictions X M
    intro U
    exact isQuasicoherent_of_isColimit_spec _
      (isColimitOfPreserves (Modules.restrictFunctor U.property.fromSpec) p.isColimit)
      (fun j ↦ by
        haveI := p.prop_diag_obj j
        exact Modules.isQuasicoherent_restrictFunctor _ _)

end QCoh

namespace Modules

variable {X : Scheme.{u}}

section KernelCokernel

variable {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The kernel of a morphism of quasicoherent modules is quasicoherent. -/
@[stacks 01IC "kernel"]
instance isQuasicoherent_kernel (f : F ⟶ G) :
    (kernel f).IsQuasicoherent :=
  (quasiCoherentModuleProperty X).prop_kernel f inferInstance inferInstance

/-- The cokernel of a morphism of quasicoherent modules is quasicoherent. -/
@[stacks 01IC "cokernel"]
instance isQuasicoherent_cokernel (f : F ⟶ G) :
    (cokernel f).IsQuasicoherent := by
  apply (quasiCoherentModuleProperty X).prop_colimit (parallelPair f 0)
  rintro (_ | _)
  · exact inferInstanceAs F.IsQuasicoherent
  · exact inferInstanceAs G.IsQuasicoherent

end KernelCokernel

/-- A colimit of a diagram of quasicoherent modules is quasicoherent. -/
@[stacks 01ID "colimit of quasicoherent modules"]
theorem isQuasicoherent_colimit {J : Type v} [Category.{w} J]
    (F : J ⥤ X.Modules) [HasColimit F]
    (hF : ∀ j, (F.obj j).IsQuasicoherent) :
    (colimit F).IsQuasicoherent :=
  (quasiCoherentModuleProperty X).prop_colimit F hF

/-- An arbitrary coproduct of quasicoherent modules on a scheme is quasicoherent. -/
@[stacks 01ID "coproduct"]
theorem isQuasicoherent_coproduct {ι : Type v} (F : ι → X.Modules)
    [HasCoproduct F]
    (hF : ∀ i, (F i).IsQuasicoherent) :
    (∐ F).IsQuasicoherent :=
  isQuasicoherent_colimit (Discrete.functor F) (fun j ↦ hF j.as)

end Modules

end AlgebraicGeometry.Scheme
