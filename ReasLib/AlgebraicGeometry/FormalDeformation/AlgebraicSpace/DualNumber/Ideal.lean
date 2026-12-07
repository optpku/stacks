module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.AlgebraicSpace.Category
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSheafSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Scheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.GlobalSections

/-! # The dual-number thickening and its ε-coefficient ideal -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Functor Limits
open ArtinianLocalAlgCat
open AlgebraicGeometry.AlgebraicSpace.Hom
open TrivSqZeroExt
open scoped DualNumber

noncomputable section

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatAlgebraicSpaceCat

/-- The scalar projection of dual numbers defines a first-order thickening of spectra. -/
theorem dualNumberSpecFst_isFirstOrderThickening (R : Type u) [CommRing R] :
    AlgebraicGeometry.IsFirstOrderThickening
      (Spec.map (CommRingCat.ofHom (fstHom R R R).toRingHom)) := by
  let f := CommRingCat.ofHom (fstHom R R R).toRingHom
  have hclosed : AlgebraicGeometry.IsClosedImmersion (Spec.map f) :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective f (fun x ↦ ⟨inl x, rfl⟩)
  letI := hclosed
  have hker : RingHom.ker (Spec.map f).appTop.hom =
      (kerIdeal R R).comap (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt R R))).hom.hom := by
    calc
      _ = RingHom.ker ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp
          (Spec.map f).appTop.hom) :=
        (RingHom.ker_comp_of_injective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).1).symm
      _ = _ := by
        rw [← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp,
          ← RingHom.comap_ker]
        rfl
  have hpow : (Spec.map f).ker ^ 2 = 0 := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    change ((Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top _⟩) ^ 2 = ⊥
    rw [Scheme.Hom.ker_apply]
    change (RingHom.ker (Spec.map f).appTop.hom) ^ 2 = ⊥
    rw [hker]
    apply le_bot_iff.mp
    calc
      _ ≤ ((kerIdeal R R) ^ 2).comap
          (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt R R))).hom.hom :=
        Ideal.le_comap_pow _ _
      _ = ⊥ := by
        rw [kerIdeal_sq]
        exact Ideal.comap_bot_of_injective _
          (ConcreteCategory.bijective_of_isIso
            (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt R R))).hom).1
  exact { isClosedImmersion := hclosed, ker_isNilpotent := ⟨2, hpow⟩, ker_pow_succ := hpow }

/-- The dual-number closed immersion is a first-order thickening. -/
instance instIsFirstOrderThickening_dualNumberToResidue :
    IsFirstOrderThickening (specMap (dualNumberToResidue Λ k)) := by
  let g : Over.mk (specHom (residue Λ k)) ⟶ Over.mk (specHom (dualNumber Λ k)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (dualNumberToResidue Λ k).toRingHom))
      (specMap_w (dualNumberToResidue Λ k))
  letI : AlgebraicGeometry.IsFirstOrderThickening g.left :=
    dualNumberSpecFst_isFirstOrderThickening k
  exact instIsFirstOrderThickening_ofOverMap g

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compatible family of sections of `𝒪_{Spec k[ε]}` obtained by restricting `ε`. -/
def dualNumberEpsSection :
    (SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k)))).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦
      (SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k)))).val.map
        (smallEtaleSite.homToId (Over.mk (specHom (dualNumber Λ k))) U.unop).op
        ((Scheme.ΓSpecIso (CommRingCat.of (dualNumber Λ k).carrier)).inv (inr (1 : k))))
    (by
      intro U V f
      have h : f.unop ≫ smallEtaleSite.homToId (Over.mk (specHom (dualNumber Λ k))) U.unop =
          smallEtaleSite.homToId (Over.mk (specHom (dualNumber Λ k))) V.unop := by
        apply MorphismProperty.CostructuredArrow.Hom.ext
        apply yoneda.map_injective
        have hw := f.unop.w
        change yoneda.map f.unop.left ≫ U.unop.hom = V.unop.hom ≫ 𝟙 _ at hw
        simpa [smallEtaleSite.homToId, smallEtaleSite.id] using hw
      exact (PresheafOfModules.map_comp_apply
        (SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k)))).val
        (smallEtaleSite.homToId (Over.mk (specHom (dualNumber Λ k))) U.unop).op f
        ((Scheme.ΓSpecIso (CommRingCat.of (dualNumber Λ k).carrier)).inv (inr (1 : k)))).symm.trans
          (PresheafOfModules.congr_map_apply _ (congrArg Quiver.Hom.op h) _))

/-- Multiplication by `ε` as an endomorphism of `𝒪_{Spec k[ε]}`. -/
def mulByEps :
    SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k))) ⟶
      SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k))) :=
  (SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k)))).unitHomEquiv.symm
    (dualNumberEpsSection Λ k)

/-- `mulByEps` sends the unit section to `ε`. -/
theorem mulByEps_apply :
    (SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k)))).unitHomEquiv
        (mulByEps Λ k) =
      dualNumberEpsSection Λ k := by
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by `ε` vanishes after restriction to the residue closed subspace. -/
theorem mulByEps_comp_idealSheafMap :
    mulByEps Λ k ≫ Hom.idealSheafMap (specMap (dualNumberToResidue Λ k)) = 0 := by
  apply (SheafOfModules.unitHomEquiv _).injective
  rw [SheafOfModules.unitHomEquiv_comp_apply, mulByEps_apply]
  ext b
  change (structureSheafMap (specMap (dualNumberToResidue Λ k))).hom.app b
    ((dualNumberEpsSection Λ k).val b) = 0
  let t := specMap (dualNumberToResidue Λ k)
  apply EtaleRingedTopos.chartEvaluation_ext t b.unop
  intro a
  rw [map_zero]
  change EtaleRingedTopos.chartEvaluationRingHom t b.unop a
    (((EtaleRingedTopos.structureUnderlying t ≫
      (EtaleRingedTopos.forgetIso t).inv.app (structureSheaf (specObj (residue Λ k)))).hom.app b)
        ((dualNumberEpsSection Λ k).val b)) = 0
  rw [EtaleRingedTopos.structureUnderlying_chartEvaluation]
  let W := (SmallEtale.AtlasCharts.inclusion (specObj (residue Λ k))).obj a.right.unop
  let p := EtaleRingedTopos.schemeMap t b.unop a
  let q : W.left ⟶ Over.mk (specHom (residue Λ k)) := yoneda.preimage W.hom
  let g : Over.mk (specHom (residue Λ k)) ⟶ Over.mk (specHom (dualNumber Λ k)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (dualNumberToResidue Λ k).toRingHom))
      (specMap_w (dualNumberToResidue Λ k))
  let h := smallEtaleSite.homToId (Over.mk (specHom (dualNumber Λ k))) b.unop
  have hp : yoneda.map p = a.hom.unop.left ≫ etaleBaseChangeSnd t b.unop := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
    rfl
  have hf : p ≫ h.left = q ≫ g := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hp]
    have hh : yoneda.map h.left = b.unop.hom :=
      yoneda.map_preimage _
    have hq : yoneda.map q = W.hom := yoneda.map_preimage _
    rw [hh, hq]
    change (a.hom.unop.left ≫ etaleBaseChangeSnd t b.unop) ≫ b.unop.hom = W.hom ≫ t
    rw [Category.assoc, ← (etaleBaseChange_isPullback t b.unop).w, ← Category.assoc]
    have ha := a.hom.unop.w
    change a.hom.unop.left ≫ etaleBaseChangeHom t b.unop = W.hom ≫ 𝟙 _ at ha
    simpa using congrArg (fun r ↦ r ≫ t) ha
  let e := (Scheme.ΓSpecIso (CommRingCat.of (dualNumber Λ k).carrier)).inv (inr (1 : k))
  have he : g.left.appTop e = 0 := by
    change (Spec.map (CommRingCat.ofHom (dualNumberToResidue Λ k).toRingHom)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (dualNumber Λ k).carrier)).inv (inr (1 : k))) = 0
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv (0 : k) = 0
    exact map_zero _
  change p.left.appTop (h.left.left.appTop e) = 0
  calc
    _ = (p.left ≫ h.left.left).appTop e := rfl
    _ = (q.left ≫ g.left).appTop e := congrArg (fun r ↦ r.left.appTop e) hf
    _ = q.left.appTop (g.left.appTop e) := rfl
    _ = 0 := by rw [he]; exact map_zero _

/-- The sheaf morphism `𝒪_{Spec k[ε]} ⟶ ℐ` sending `1` to `ε`. -/
def epsToIdeal :
    SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k))) ⟶
      Hom.idealSheaf (specMap (dualNumberToResidue Λ k)) :=
  kernel.lift (Hom.idealSheafMap (specMap (dualNumberToResidue Λ k))) (mulByEps Λ k)
      (mulByEps_comp_idealSheafMap Λ k) ≫
    (Hom.idealSheaf_spec (specMap (dualNumberToResidue Λ k))).inv

/-- `epsToIdeal` is the kernel lift of multiplication by `ε`. -/
theorem epsToIdeal_comp_ι :
    epsToIdeal Λ k ≫ Hom.idealSheafι (specMap (dualNumberToResidue Λ k)) = mulByEps Λ k := by
  simp [epsToIdeal, Hom.idealSheaf_spec, Hom.idealSheafι,
    Hom.idealSheafSubobject]

/-- The structure-module morphism to the direct image along the residue immersion,
obtained by adjunction from the canonical pullback identification. -/
def residueUnitToPushforward :
    SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k))) ⟶
      (Modules.pushforward (specMap (dualNumberToResidue Λ k))).obj
        (SheafOfModules.unit (structureSheaf (specObj (residue Λ k)))) :=
  (Modules.pullbackPushforwardAdjunction (specMap (dualNumberToResidue Λ k))).homEquiv
    (SheafOfModules.unit (structureSheaf (specObj (dualNumber Λ k))))
    (SheafOfModules.unit (structureSheaf (specObj (residue Λ k))))
    (Modules.structureModulePullbackIso (specMap (dualNumberToResidue Λ k))).inv

/-- Multiplication by `ε` is an epimorphism onto the kernel ideal. -/
instance instEpi_epsToIdeal : Epi (epsToIdeal Λ k) :=
  sorry

/-- ε-coefficient sheaf map `ℐ_{Spec k / Spec k[ε]} ⟶ t_* 𝒪_{Spec k}`, the unique
`𝒪_{Spec k[ε]}`-linear factorization of `residueUnitToPushforward` through
`epsToIdeal`. Its component on every étale chart is the projection `a·ε ↦ a`
sending the homToId-restriction of `ε` to the homToId-restriction of `1`. -/
def residueKernelToPushforward :
    Hom.idealSheaf (specMap (dualNumberToResidue Λ k)) ⟶
      (Modules.pushforward (specMap (dualNumberToResidue Λ k))).obj
        (SheafOfModules.unit (structureSheaf (specObj (residue Λ k)))) :=
  CategoryTheory.Abelian.epiDesc (epsToIdeal Λ k) (residueUnitToPushforward Λ k) sorry

/-- `residueKernelToPushforward` is characterized by sending `ε` to `1`. -/
theorem residueKernelToPushforward_comp_eps :
    epsToIdeal Λ k ≫ residueKernelToPushforward Λ k =
      residueUnitToPushforward Λ k := by
  exact CategoryTheory.Abelian.comp_epiDesc _ _ _

/-- ε-coefficient projection `t^* ℐ_{Spec k / Spec k[ε]} ⟶ 𝒪_{Spec k}`, the adjunct
of `residueKernelToPushforward`. -/
def residueKernelToUnit :
    (Modules.pullback (specMap (dualNumberToResidue Λ k))).obj
        (Hom.idealSheaf (specMap (dualNumberToResidue Λ k))) ⟶
      SheafOfModules.unit (structureSheaf (specObj (residue Λ k))) :=
  ((Modules.pullbackPushforwardAdjunction
      (specMap (dualNumberToResidue Λ k))).homEquiv
      (Hom.idealSheaf (specMap (dualNumberToResidue Λ k)))
      (SheafOfModules.unit (structureSheaf (specObj (residue Λ k))))).symm
    (residueKernelToPushforward Λ k)

/-- Inverse ε-coefficient map `𝒪_{Spec k} ⟶ t^* ℐ`, sending `a` to `a·ε`. -/
def residueUnitToKernel :
    SheafOfModules.unit (structureSheaf (specObj (residue Λ k))) ⟶
      (Modules.pullback (specMap (dualNumberToResidue Λ k))).obj
        (Hom.idealSheaf (specMap (dualNumberToResidue Λ k))) :=
  Modules.structureModulePullbackInv (specMap (dualNumberToResidue Λ k)) ≫
    (Modules.pullback (specMap (dualNumberToResidue Λ k))).map (epsToIdeal Λ k)

set_option backward.isDefEq.respectTransparency false in
/-- ε-coefficient isomorphism `t^* ℐ_{Spec k / Spec k[ε]} ≅ 𝒪_{Spec k}`. -/
def residueKernelIsoUnit :
    (Modules.pullback (specMap (dualNumberToResidue Λ k))).obj
        (Hom.idealSheaf (specMap (dualNumberToResidue Λ k))) ≅
      SheafOfModules.unit (structureSheaf (specObj (residue Λ k))) :=
  let laws :
      (residueKernelToUnit Λ k ≫ residueUnitToKernel Λ k = 𝟙 _) ∧
      (residueUnitToKernel Λ k ≫ residueKernelToUnit Λ k = 𝟙 _) := by
    have h : residueUnitToKernel Λ k ≫ residueKernelToUnit Λ k = 𝟙 _ := by
      unfold residueUnitToKernel residueKernelToUnit
      rw [Category.assoc, ← Adjunction.homEquiv_naturality_left_symm,
        residueKernelToPushforward_comp_eps]
      unfold residueUnitToPushforward
      rw [Equiv.symm_apply_apply]
      exact (Modules.structureModulePullbackIso (specMap (dualNumberToResidue Λ k))).hom_inv_id
    haveI : Epi (residueUnitToKernel Λ k) := by
      change Epi ((Modules.structureModulePullbackIso
        (specMap (dualNumberToResidue Λ k))).hom ≫
        (Modules.pullback (specMap (dualNumberToResidue Λ k))).map (epsToIdeal Λ k))
      infer_instance
    refine ⟨?_, h⟩
    apply (cancel_epi (residueUnitToKernel Λ k)).mp
    rw [← Category.assoc, h, Category.id_comp, Category.comp_id]
  { hom := residueKernelToUnit Λ k
    inv := residueUnitToKernel Λ k
    hom_inv_id := laws.1
    inv_hom_id := laws.2 }

end FlatAlgebraicSpaceCat
