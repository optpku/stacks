module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.CanonicalMap
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension.Compatible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.ChangeOfRings
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {OB' O' O : Sheaf J CommRingCat.{max u v}}

/-- A pair `(F', α)` consisting of an `O'`-module `F'` flat over `O_{B'}` and an
isomorphism `α : i^* F' ⟶ F`. -/
structure FlatLift (π : O' ⟶ O) [IsFirstOrderThickening π]
    [(restrictScalars (ringSheafMap π)).IsRightAdjoint]
    (f' : OB' ⟶ O') (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O) where
  /-- The lifted `O'`-module `F'`. -/
  module : ringedSiteModuleCategory.{u, v, max u v, max u v} J O'
  /-- The comparison morphism `i^* F' ⟶ F`. -/
  isoHom : (extendScalars (ringSheafMap π)).obj module ⟶ F
  /-- The comparison morphism is an isomorphism. -/
  isoHom_isIso : IsIso isoHom
  /-- The lift is flat over `O_{B'}`. -/
  isFlatOver : IsFlat OB' ((restrictionAlong f').obj module)

namespace FlatLift

variable (π : O' ⟶ O) [hπ : IsFirstOrderThickening π]
variable [(restrictScalars (ringSheafMap π)).IsRightAdjoint]
variable (f' : OB' ⟶ O')
variable (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O)

/-- Assemble a flat lift from an `O'`-module, an isomorphism `i^* F' ≅ F`, and relative
flatness over `O_{B'}`. -/
def of (F' : ringedSiteModuleCategory.{u, v, max u v, max u v} J O')
    (iso : (extendScalars (ringSheafMap π)).obj F' ≅ F)
    (hflat : IsFlat OB' ((restrictionAlong f').obj F')) : FlatLift π f' F where
  module := F'
  isoHom := iso.hom
  isoHom_isIso := Iso.isIso_hom iso
  isFlatOver := hflat

/-- A flat lift is an `O'`-module flat over `O_{B'}` together with an isomorphism
`i^* F' ⟶ F`. -/
theorem spec (L : FlatLift π f' F) :
    IsIso L.isoHom ∧ IsFlat OB' ((restrictionAlong f').obj L.module) :=
  ⟨L.isoHom_isIso, L.isFlatOver⟩

variable {π f' F}

/-- The infinitesimal comparison `I ⊗_O F ⟶ I F'` obtained by transporting
`idealMulInfMap` along `α⁻¹`. -/
def transportedInfMap (L : FlatLift π f' F) :
    moduleTensor (ideal π) F ⟶ idealMul π L.module :=
  moduleTensorMap (𝟙 (ideal π)) (@inv _ _ _ _ L.isoHom L.isoHom_isIso) ≫
    idealMulInfMap π L.module

/-- `transportedInfMap` is `idealMulInfMap` after tensoring with `α⁻¹`. -/
theorem transportedInfMap_eq (L : FlatLift π f' F) :
    transportedInfMap L =
      moduleTensorMap (𝟙 (ideal π)) (@inv _ _ _ _ L.isoHom L.isoHom_isIso) ≫
        idealMulInfMap π L.module := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the infinitesimal map recovers its source-ring-linear construction. -/
theorem restrictC_infMap (E : Extension π) :
    restrictC hπ.isSquareZero (infMap hπ.isSquareZero E) =
      infMapPushforward E := by
  let a := CategoryTheory.MonoidalCategory.tensorIso (restrictIdealModuleIso hπ.isSquareZero).symm
    (Iso.refl ((restrictionAlong π).obj E.quot))
  let b := tensorComparison_idealIso hπ.isSquareZero E
  unfold restrictC infMap
  rw [SheafOfModules.restrictScalars_map_preimageOfIsLocallySurjective]
  change (a.hom ≫ b.hom) ≫ (b.inv ≫ a.inv ≫ infMapPushforward E) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an infinitesimal map commutes with precomposition in the quotient module. -/
theorem restrictC_naturality
    {F₁ F₂ K : ringedSiteModuleCategory.{u, v, max u v, max u v} J O}
    (a : F₁ ⟶ F₂) (c : moduleTensor (ideal π) F₂ ⟶ K) :
    restrictC hπ.isSquareZero (moduleTensorMap (𝟙 (ideal π)) a ≫ c) =
      moduleTensorMap (𝟙 (KernelIdeal.sheaf π)) ((restrictionAlong π).map a) ≫
        restrictC hπ.isSquareZero c := by
  let A₁ := moduleTensorMap (restrictIdealModuleIso hπ.isSquareZero).inv
    (𝟙 ((restrictionAlong π).obj F₁))
  let A₂ := moduleTensorMap (restrictIdealModuleIso hπ.isSquareZero).inv
    (𝟙 ((restrictionAlong π).obj F₂))
  have hn := Restriction.tensorComparison_naturality π (𝟙 (ideal π)) a
  simp only [CategoryTheory.Functor.map_id] at hn
  have hs : A₁ ≫ moduleTensorMap (𝟙 _) ((restrictionAlong π).map a) =
      moduleTensorMap (𝟙 (KernelIdeal.sheaf π)) ((restrictionAlong π).map a) ≫ A₂ := by
    simp only [A₁, A₂, moduleTensorMap, CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
  dsimp only [restrictC]
  rw [CategoryTheory.Functor.map_comp]
  calc
    (A₁ ≫ Restriction.tensorComparison π (ideal π) F₁) ≫
        ((restrictionAlong π).map (moduleTensorMap (𝟙 (ideal π)) a) ≫
          (restrictionAlong π).map c) =
        (A₁ ≫ moduleTensorMap (𝟙 _) ((restrictionAlong π).map a)) ≫
          Restriction.tensorComparison π (ideal π) F₂ ≫ (restrictionAlong π).map c := by
      simpa only [Category.assoc] using
        congrArg (fun t ↦ A₁ ≫ t ≫ (restrictionAlong π).map c) hn.symm
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun t ↦ t ≫ Restriction.tensorComparison π (ideal π) F₂ ≫
          (restrictionAlong π).map c) hs

/-- Morphisms of flat lifts, as isomorphisms of middle `O'`-modules compatible with the
comparison morphisms. -/
structure Hom (L₁ L₂ : FlatLift π f' F) where
  /-- The underlying morphism of middle `O'`-modules. -/
  hom : L₁.module ⟶ L₂.module
  /-- Inverse image along `i` intertwines the comparison morphisms. -/
  comm : L₁.isoHom = (extendScalars (ringSheafMap π)).map hom ≫ L₂.isoHom
  /-- The underlying morphism is an isomorphism. -/
  isIso : IsIso hom

namespace Hom

/-- Assemble a morphism of flat lifts from an isomorphism of middle modules compatible
with the comparison morphisms. -/
def of {L₁ L₂ : FlatLift π f' F} (hom : L₁.module ⟶ L₂.module)
    (comm : L₁.isoHom = (extendScalars (ringSheafMap π)).map hom ≫ L₂.isoHom)
    (isIso : IsIso hom) : Hom L₁ L₂ where
  hom := hom
  comm := comm
  isIso := isIso

/-- A morphism of flat lifts intertwines the comparison morphisms and is an
isomorphism on middle modules. -/
theorem spec {L₁ L₂ : FlatLift π f' F} (φ : Hom L₁ L₂) :
    L₁.isoHom = (extendScalars (ringSheafMap π)).map φ.hom ≫ L₂.isoHom ∧
      IsIso φ.hom := ⟨φ.comm, φ.isIso⟩

/-- The identity map respects the comparison of a flat lift. -/
theorem id_comm (L : FlatLift π f' F) :
    L.isoHom = (extendScalars (ringSheafMap π)).map (𝟙 L.module) ≫ L.isoHom := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The identity isomorphism of a flat lift. -/
def id (L : FlatLift π f' F) : Hom L L :=
  of (𝟙 L.module) (id_comm L) inferInstance

/-- Composition of compatible lift maps respects the comparison morphisms. -/
theorem comp_comm {L₁ L₂ L₃ : FlatLift π f' F} (φ : Hom L₁ L₂) (ψ : Hom L₂ L₃) :
    L₁.isoHom = (extendScalars (ringSheafMap π)).map (φ.hom ≫ ψ.hom) ≫ L₃.isoHom := by
  rw [Functor.map_comp, Category.assoc, ← ψ.comm]
  exact φ.comm

/-- A composite of lift isomorphisms is invertible on middle modules. -/
theorem comp_isIso {L₁ L₂ L₃ : FlatLift π f' F} (φ : Hom L₁ L₂) (ψ : Hom L₂ L₃) :
    IsIso (φ.hom ≫ ψ.hom) := by
  letI := φ.isIso
  letI := ψ.isIso
  infer_instance

/-- Composition of explicit isomorphisms of flat lifts. -/
def comp {L₁ L₂ L₃ : FlatLift π f' F} (φ : Hom L₁ L₂) (ψ : Hom L₂ L₃) : Hom L₁ L₃ :=
  of (φ.hom ≫ ψ.hom) (comp_comm φ ψ) (comp_isIso φ ψ)

end Hom

variable {OB : Sheaf J CommRingCat.{max u v}} {τ : OB' ⟶ OB}
variable [IsFirstOrderThickening τ]
variable {f : OB ⟶ O} [(restrictScalars (ringSheafMap f)).IsRightAdjoint]
variable (f') {hcomm : f' ≫ π = τ ≫ f}

set_option backward.isDefEq.respectTransparency false in
/-- The transported kernel inclusion composes to zero with the adjunct projection. -/
theorem toModuleExtension_zero [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (L : FlatLift π f' F) :
    ((restrictionAlong π).map (transportedInfMap L) ≫ (ofPullback π L.module).ι) ≫
      extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom = 0 := by
  change ((restrictionAlong π).map (transportedInfMap L) ≫
    (ofPullback π L.module).ι) ≫
      ((ofPullback π L.module).p ≫ (restrictionAlong π).map L.isoHom) = 0
  simpa only [Category.assoc, comp_zero, zero_comp] using
    congrArg (fun k ↦ (restrictionAlong π).map (transportedInfMap L) ≫ k ≫
      (restrictionAlong π).map L.isoHom) (ofPullback π L.module).zero

/-- The actual maps associated to a flat lift form a short exact sequence. -/
theorem toModuleExtension_shortExact [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (L : FlatLift π f' F) :
    (ShortComplex.mk
      ((restrictionAlong π).map (transportedInfMap L) ≫ (ofPullback π L.module).ι)
      (extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom)
      (toModuleExtension_zero f' hstrict L)).ShortExact := by
  letI := L.isoHom_isIso
  letI : IsFlat OB ((restrictionAlong f).obj
      ((extendScalars (ringSheafMap π)).obj L.module)) :=
    CategoryTheory.MonoidalCategory.IsFlat.ofIso
      (inferInstanceAs (IsFlat OB ((restrictionAlong f).obj F)))
      ((restrictionAlong f).mapIso (asIso L.isoHom)).symm
  letI : IsFlat OB' ((restrictionAlong f').obj L.module) := L.isFlatOver
  letI := (canonicalMaps_isIso f f' hcomm L.module hstrict
    (canonicalMap_isIso_of_isFlat f f' hcomm L.module hstrict)).2
  letI : IsIso (transportedInfMap L) := by
    dsimp only [transportedInfMap]
    infer_instance
  let a := (restrictionAlong π).mapIso (asIso (transportedInfMap L))
  let b := (restrictionAlong π).mapIso (asIso L.isoHom)
  refine ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := shortComplex (ofPullback π L.module))
      a.symm (Iso.refl L.module) b ?_ ?_) (ofPullback π L.module).shortExact
  · change a.inv ≫ (a.hom ≫ (ofPullback π L.module).ι) =
      (ofPullback π L.module).ι ≫ 𝟙 _
    simp only [Iso.inv_hom_id_assoc, Category.comp_id]
  · change 𝟙 _ ≫ ((ofPullback π L.module).p ≫
      (restrictionAlong π).map L.isoHom) = (ofPullback π L.module).p ≫ b.hom
    rw [Category.id_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transported inclusion has identity infinitesimal action on the ideal tensor. -/
theorem toModuleExtension_compatible [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (L : FlatLift π f' F) :
    CompatibleC hπ.isSquareZero
      ((restrictionAlong π).map (transportedInfMap L) ≫ (ofPullback π L.module).ι)
      (extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom)
      (𝟙 (moduleTensor (ideal π) F)) := by
  letI := L.isoHom_isIso
  let p := extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom
  have hc : p ≫ (restrictionAlong π).map (inv L.isoHom) =
      (ofPullback π L.module).p := by
    change ((ofPullback π L.module).p ≫ (restrictionAlong π).map L.isoHom) ≫
      (restrictionAlong π).map (inv L.isoHom) = _
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hr : restrictC hπ.isSquareZero (𝟙 (moduleTensor (ideal π) F)) ≫
      (restrictionAlong π).map (transportedInfMap L) =
      moduleTensorMap (𝟙 (KernelIdeal.sheaf π))
        ((restrictionAlong π).map (inv L.isoHom)) ≫ infMapPushforward (ofPullback π L.module) := by
    have h := restrictC_naturality (inv L.isoHom) (idealMulInfMap π L.module)
    rw [idealMulInfMap_eq, restrictC_infMap] at h
    simpa only [restrictC, transportedInfMap, idealMulInfMap_eq,
      CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.comp_id] using h
  intro U t m
  change ((ofPullback π L.module).ι.val.app U).hom
    (((restrictC hπ.isSquareZero (𝟙 (moduleTensor (ideal π) F)) ≫
      (restrictionAlong π).map (transportedInfMap L)).val.app U).hom
        (tensorSection O' U t ((p.val.app U).hom m))) = _
  rw [hr]
  change ((ofPullback π L.module).ι.val.app U).hom
    (((infMapPushforward (ofPullback π L.module)).val.app U).hom
      (((moduleTensorMap (𝟙 (KernelIdeal.sheaf π))
        ((restrictionAlong π).map (inv L.isoHom))).val.app U).hom
          (tensorSection O' U t ((p.val.app U).hom m)))) = _
  rw [tensorSection_naturality]
  change ((ofPullback π L.module).ι.val.app U).hom
    (((infMapPushforward (ofPullback π L.module)).val.app U).hom
      (tensorSection O' U t (((p ≫
        (restrictionAlong π).map (inv L.isoHom)).val.app U).hom m))) = _
  rw [hc]
  exact infMapPushforward_spec (ofPullback π L.module) U t _ m rfl

/-- The extension with infinitesimal map `c = 𝟙` associated to a flat lift
`(F', α)`. Short exactness of `0 ⟶ I ⊗_O F ⟶ F' ⟶ F ⟶ 0` uses that `(f, f')` is
strict and that `F` is flat over `O_B`, so that the infinitesimal flatness criterion
makes `idealMulInfMap` invertible. -/
def toModuleExtension [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (L : FlatLift π f' F) :
    ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F)) where
  module := L.module
  incl := (restrictionAlong π).map (transportedInfMap L) ≫ (ofPullback π L.module).ι
  proj := extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom
  zero := toModuleExtension_zero f' hstrict L
  shortExact := toModuleExtension_shortExact f' hstrict L
  compatible := toModuleExtension_compatible f' hstrict L

/-- The middle `O'`-module of the associated extension is the lifted module. -/
theorem toModuleExtension_module [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (L : FlatLift π f' F) :
    (toModuleExtension f' hstrict L).module = L.module := rfl

/-- The projection of the associated extension is the adjunct of `α`. -/
theorem toModuleExtension_proj [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (L : FlatLift π f' F) :
    (toModuleExtension f' hstrict L).proj =
      extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pure tensors determine morphisms from the tensor product of module sheaves. -/
private theorem tensorSection_hom_ext
    {A B D : ringedSiteModuleCategory.{u, v, max u v, max u v} J O'}
    {a b : moduleTensor A B ⟶ D}
    (h : ∀ U (x : A.val.obj U) (y : B.val.obj U),
      (a.val.app U).hom (tensorSection O' U x y) =
        (b.val.app U).hom (tensorSection O' U x y)) : a = b := by
  let e := ModuleSheafification.tensorObjIso O' A B
  apply (cancel_epi e.inv).1
  apply (moduleSheafificationHomEquiv O' _ D).injective
  simp only [moduleSheafificationHomEquiv_apply]
  ext U t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact h U x y
  | add x y hx hy => simpa only [map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
/-- The identity infinitesimal action makes the kernel inclusion vanish after reduction. -/
theorem ofModuleExtension_incl_comp_unit
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    E.incl ≫ extendRestrictUnit π E.module = 0 := by
  let q := restrictC hπ.isSquareZero (𝟙 (moduleTensor (ideal π) F))
  let a := CategoryTheory.MonoidalCategory.tensorIso
    (restrictIdealModuleIso hπ.isSquareZero).symm
    (Iso.refl ((restrictionAlong π).obj F))
  let b := tensorComparison_idealIso hπ.isSquareZero E.toExtension
  have hq : q = a.hom ≫ b.hom := by
    simp only [q, restrictC, Functor.map_id, Category.comp_id]
    rfl
  letI : IsIso q := by rw [hq]; infer_instance
  let t := moduleTensorMap (𝟙 (KernelIdeal.sheaf π)) E.proj
  letI : Epi E.proj := E.shortExact.epi_g
  letI : Epi t := by
    have ht : Epi ((CategoryTheory.MonoidalCategory.tensorLeft
        (KernelIdeal.sheaf π)).map E.proj) := inferInstance
    dsimp only [t, moduleTensorMap]
    rw [CategoryTheory.MonoidalCategory.id_tensorHom]
    exact ht
  apply (cancel_epi q).1
  apply (cancel_epi t).1
  simp only [comp_zero]
  apply tensorSection_hom_ext
  intro U x m
  change ((extendRestrictUnit π E.module).val.app U).hom
    ((E.incl.val.app U).hom ((q.val.app U).hom
      ((t.val.app U).hom (tensorSection O' U x m)))) = 0
  dsimp only [t]
  rw [tensorSection_naturality]
  change ((extendRestrictUnit π E.module).val.app U).hom
    ((E.incl.val.app U).hom ((q.val.app U).hom
      (tensorSection O' U x ((E.proj.val.app U).hom m)))) = 0
  rw [E.compatible]
  rw [map_smul]
  change (((extendScalars (ringSheafMap π)).obj E.module).val.obj U).isModule.smul
    (π.hom.app U (KernelIdeal.ιApp π U x))
    ((extendRestrictUnit π E.module).val.app U m) = 0
  have hx : π.hom.app U (KernelIdeal.ιApp π U x) = 0 := by
    have hx := ((KernelIdeal.sectionsIso π U).hom x).property
    rw [KernelIdeal.sectionsIso_hom_coe] at hx
    exact hx
  rw [hx]
  exact zero_smul ((ringSheaf J O).obj.obj U)
    (show ((extendScalars (ringSheafMap π)).obj E.module).val.obj U from
      (extendRestrictUnit π E.module).val.app U m)

set_option backward.isDefEq.respectTransparency false in
/-- The adjunct of the projection of an identity-action extension is invertible. -/
theorem ofModuleExtension_isoHom_isIso [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    IsIso ((extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj) := by
  let R := restrictionAlong π
  let adj := extendRestrictAdjunction (ringSheafMap π)
  let ff := restrictScalarsFullyFaithfulOfIsLocallySurjective (ringSheafMap π)
  letI := ff.faithful
  letI : Epi E.proj := E.shortExact.epi_g
  let α := (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj
  let g := E.shortExact.exact.desc (extendRestrictUnit π E.module)
    (ofModuleExtension_incl_comp_unit E)
  let β := ff.preimage g
  have hg : E.proj ≫ R.map β = extendRestrictUnit π E.module := by
    rw [show R.map β = g from ff.map_preimage g]
    exact E.shortExact.exact.g_desc _ _
  have hα : extendRestrictUnit π E.module ≫ R.map α = E.proj := by
    exact (adj.homEquiv_unit _ _ α).symm.trans
      ((extendRestrictHomEquiv (ringSheafMap π) E.module F).apply_symm_apply E.proj)
  have h₁ : α ≫ β = 𝟙 _ := by
    apply (adj.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_id,
      Category.comp_id]
    rw [← Category.assoc, hα, hg]
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have h₂ : β ≫ α = 𝟙 _ := by
    apply R.map_injective
    apply (cancel_epi E.proj).1
    simp only [Functor.map_comp, Functor.map_id, Category.comp_id]
    rw [← Category.assoc, hg, hα]
    rw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id E.proj).symm
  exact ⟨⟨β, h₁, h₂⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Identity-action extensions have invertible ideal-to-kernel comparison. -/
theorem ofModuleExtension_idealMulInfMap_isIso [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    IsIso (idealMulInfMap π E.module) := by
  let R := restrictionAlong π
  let B := ofPullback π E.module
  let α := (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj
  letI : IsIso α := ofModuleExtension_isoHom_isIso f' hstrict h_exists E
  letI : Mono E.incl := E.shortExact.mono_f
  letI : Mono B.ι := B.shortExact.mono_f
  let ff := restrictScalarsFullyFaithfulOfIsLocallySurjective (ringSheafMap π)
  have hα : B.p ≫ R.map α = E.proj := by
    exact ((extendRestrictAdjunction (ringSheafMap π)).homEquiv_unit _ _ α).symm.trans
      ((extendRestrictHomEquiv (ringSheafMap π) E.module F).apply_symm_apply E.proj)
  have hz : B.ι ≫ E.proj = 0 := by
    rw [← hα, ← Category.assoc, B.zero, zero_comp]
  let k := E.shortExact.exact.lift B.ι hz
  let l := B.shortExact.exact.lift E.incl (ofModuleExtension_incl_comp_unit E)
  have hk : k ≫ E.incl = B.ι := E.shortExact.exact.lift_f _ _
  have hl : l ≫ B.ι = E.incl := B.shortExact.exact.lift_f _ _
  letI : IsIso k := ⟨⟨l, by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, hl, hk, Category.id_comp], by
    apply (cancel_mono E.incl).1
    rw [Category.assoc, hk, hl, Category.id_comp]⟩⟩
  let ψ := ff.preimage k
  have hψ : R.map ψ = k := ff.map_preimage k
  letI : IsIso (R.map ψ) := by rw [hψ]; infer_instance
  letI : IsIso ψ := ff.isIso_of_isIso_map ψ
  let m : CompatibleMap B E.toExtension α ψ :=
    { hom := 𝟙 E.module
      comm_ι := by
        change B.ι ≫ 𝟙 E.module = R.map ψ ≫ E.incl
        exact (Category.comp_id B.ι).trans (by rw [hψ]; exact hk.symm)
      comm_p := by
        change (𝟙 E.module) ≫ E.proj = B.p ≫ R.map α
        rw [Category.id_comp, hα] }
  have h := (infMap_commSq B E.toExtension α ψ hπ.isSquareZero m).w
  rw [ModuleExtension.infMap_eq] at h
  change idealMulInfMap π E.module ≫ ψ =
    moduleTensorMap (𝟙 (ideal π)) α ≫ 𝟙 (moduleTensor (ideal π) F) at h
  have h' : idealMulInfMap π E.module ≫ ψ = moduleTensorMap (𝟙 (ideal π)) α :=
    h.trans (Category.comp_id _)
  letI : IsIso (moduleTensorMap (𝟙 (ideal π)) α) := by
    dsimp only [moduleTensorMap]; infer_instance
  exact IsIso.of_isIso_fac_right h'

set_option backward.isDefEq.respectTransparency false in
/-- The middle module of an identity-action extension is relatively flat when a flat lift exists. -/
theorem ofModuleExtension_isFlatOver [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    IsFlat OB' ((restrictionAlong f').obj E.module) := by
  obtain ⟨L⟩ := h_exists
  let α := (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj
  letI : IsIso α := ofModuleExtension_isoHom_isIso f' hstrict ⟨L⟩ E
  letI := L.isoHom_isIso
  letI : IsFlat OB ((restrictionAlong f).obj
      ((extendScalars (ringSheafMap π)).obj E.module)) :=
    CategoryTheory.MonoidalCategory.IsFlat.ofIso
      (inferInstanceAs (IsFlat OB ((restrictionAlong f).obj F)))
      ((restrictionAlong f).mapIso (asIso α)).symm
  letI : IsFlat OB ((restrictionAlong f).obj
      ((extendScalars (ringSheafMap π)).obj L.module)) :=
    CategoryTheory.MonoidalCategory.IsFlat.ofIso
      (inferInstanceAs (IsFlat OB ((restrictionAlong f).obj F)))
      ((restrictionAlong f).mapIso (asIso L.isoHom)).symm
  letI : IsFlat OB' ((restrictionAlong f').obj L.module) := L.isFlatOver
  letI := (canonicalMaps_isIso f f' hcomm L.module hstrict
    (canonicalMap_isIso_of_isFlat f f' hcomm L.module hstrict)).1
  let t := α ≫ inv L.isoHom
  letI : IsIso t := by dsimp only [t]; infer_instance
  let a := moduleTensorMap
    (𝟙 ((extendScalars (ringSheafMap f)).obj (ideal τ))) t
  let b := moduleTensorMap (𝟙 (ideal π)) t
  letI : IsIso a := by dsimp only [a, moduleTensorMap]; infer_instance
  letI : IsIso b := by dsimp only [b, moduleTensorMap]; infer_instance
  have hs : sourceIdealTensorMap π f f' hcomm E.module ≫ b =
      a ≫ sourceIdealTensorMap π f f' hcomm L.module := by
    simp only [sourceIdealTensorMap, a, b, moduleTensorMap,
      CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
  letI : IsIso (sourceIdealTensorMap π f f' hcomm E.module) :=
    IsIso.of_isIso_fac_right hs
  letI : IsIso (idealMulInfMap π E.module) :=
    ofModuleExtension_idealMulInfMap_isIso f' hstrict ⟨L⟩ E
  apply (isFlat_iff_canonicalMap_isIso f f' hcomm E.module hstrict).2
  dsimp only [canonicalMap]
  infer_instance

/-- Rebuild a flat lift from an extension with infinitesimal map `c = 𝟙`.
Relative flatness of the middle module over `O_{B'}` uses the infinitesimal flatness criterion, so this
requires a strict square, flatness of `F` over `O_B`, and existence of at least
one flat lift (equivalently, invertibility of `f^* J ⊗_O F ⟶ I ⊗_O F`). -/
def ofModuleExtension [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    FlatLift π f' F where
  module := E.module
  isoHom := (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj
  isoHom_isIso := ofModuleExtension_isoHom_isIso f' hstrict h_exists E
  isFlatOver := ofModuleExtension_isFlatOver f' hstrict h_exists E

/-- The middle `O'`-module of the rebuilt lift is the middle term of the extension. -/
theorem ofModuleExtension_module [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    (ofModuleExtension f' hstrict h_exists E).module = E.module := rfl

/-- The comparison morphism of the rebuilt lift is the adjunct of the extension
projection. -/
theorem ofModuleExtension_isoHom [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    (ofModuleExtension f' hstrict h_exists E).isoHom =
      (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj := rfl

end FlatLift

end SheafOfModules.RingedSite.FirstOrderThickening
