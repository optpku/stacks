module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension.IsoClass
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.FlatLift

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.ChangeOfRings
open SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace FlatLift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable {OB' O' O : Sheaf J CommRingCat.{max u v}}
variable (π : O' ⟶ O)
variable [hπ : IsFirstOrderThickening π]
variable [(restrictScalars (ringSheafMap π)).IsRightAdjoint]
variable (f' : OB' ⟶ O')
variable (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O)

/-- Isomorphism of flat lifts is an equivalence relation. -/
theorem isomorphicSetoid_iseqv :
    Equivalence (fun L₁ L₂ : FlatLift π f' F ↦ Nonempty (FlatLift.Hom L₁ L₂)) := by
  refine ⟨fun L ↦ ⟨Hom.id L⟩, ?_, ?_⟩
  · intro L₁ L₂ h
    obtain ⟨φ⟩ := h
    letI := φ.isIso
    refine ⟨Hom.of (inv φ.hom) ?_ inferInstance⟩
    rw [φ.comm, ← Category.assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · intro L₁ L₂ L₃ h₁ h₂
    obtain ⟨φ⟩ := h₁
    obtain ⟨ψ⟩ := h₂
    exact ⟨Hom.comp φ ψ⟩

/-- Two flat lifts are equivalent when there is an isomorphism of pairs. -/
def isomorphicSetoid : Setoid (FlatLift π f' F) where
  r L₁ L₂ := Nonempty (FlatLift.Hom L₁ L₂)
  iseqv := isomorphicSetoid_iseqv π f' F

/-- Isomorphism classes of flat lifts of `F` along `π`. -/
abbrev IsoClass := Quotient (isomorphicSetoid π f' F)

namespace IsoClass

/-- The isomorphism class of a given flat lift. -/
def mk (L : FlatLift π f' F) : IsoClass π f' F :=
  Quotient.mk (isomorphicSetoid π f' F) L

end IsoClass

variable {π f' F}
variable {OB : Sheaf J CommRingCat.{max u v}} {τ : OB' ⟶ OB}
variable [IsFirstOrderThickening τ]
variable {f : OB ⟶ O} [(restrictScalars (ringSheafMap f)).IsRightAdjoint]
variable {hcomm : f' ≫ π = τ ≫ f}

omit [HasSheafify J AddCommGrpCat.{max u v}]
    [(restrictScalars (ringSheafMap π)).IsRightAdjoint] in
set_option backward.isDefEq.respectTransparency false in
/-- For identity infinitesimal action, the quotient square determines the kernel square. -/
theorem identityAction_incl_comm
    {E E' : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))}
    (a : E.module ⟶ E'.module) (ha : a ≫ E'.proj = E.proj) :
    E.incl ≫ a = E'.incl := by
  let q := restrictC hπ.isSquareZero (𝟙 (moduleTensor (ideal π) F))
  let A := CategoryTheory.MonoidalCategory.tensorIso
    (restrictIdealModuleIso hπ.isSquareZero).symm
    (Iso.refl ((restrictionAlong π).obj F))
  let B := tensorComparison_idealIso hπ.isSquareZero E.toExtension
  have hq : q = A.hom ≫ B.hom := by
    simp only [q, restrictC]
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
  let e := ModuleSheafification.tensorObjIso O' (KernelIdeal.sheaf π) E.module
  apply (cancel_epi e.inv).1
  apply (moduleSheafificationHomEquiv O' _ E'.module).injective
  simp only [moduleSheafificationHomEquiv_apply]
  ext U z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change (a.val.app U).hom ((E.incl.val.app U).hom
        ((q.val.app U).hom ((t.val.app U).hom (tensorSection O' U x y)))) =
      (E'.incl.val.app U).hom
        ((q.val.app U).hom ((t.val.app U).hom (tensorSection O' U x y)))
    dsimp only [t]
    rw [tensorSection_naturality]
    change (a.val.app U).hom ((E.incl.val.app U).hom
        ((q.val.app U).hom (tensorSection O' U x ((E.proj.val.app U).hom y)))) =
      (E'.incl.val.app U).hom
        ((q.val.app U).hom (tensorSection O' U x ((E.proj.val.app U).hom y)))
    rw [E.compatible, map_smul]
    have hp := congrArg (fun k => (k.val.app U).hom y) ha
    change (E'.proj.val.app U).hom ((a.val.app U).hom y) =
      (E.proj.val.app U).hom y at hp
    rw [← hp]
    exact (E'.compatible U x ((a.val.app U).hom y)).symm
  | add x y hx hy => simpa only [map_add, hx, hy]

omit [HasSheafify J AddCommGrpCat.{max u v}]
    [(restrictScalars (ringSheafMap π)).IsRightAdjoint] in
set_option backward.isDefEq.respectTransparency false in
/-- An invertible middle map preserving the quotient identifies identity-action extensions. -/
theorem identityAction_isIsomorphic
    {E E' : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))}
    (a : E.module ⟶ E'.module) [IsIso a] (ha : a ≫ E'.proj = E.proj) :
    IsIsomorphic (ModuleExtension.toFixedEndpoint E) (ModuleExtension.toFixedEndpoint E') := by
  have hi : inv a ≫ E.proj = E'.proj := by
    rw [← ha, IsIso.inv_hom_id_assoc]
  let m : ModuleExtension.toFixedEndpoint E ⟶ ModuleExtension.toFixedEndpoint E' :=
    { hom := a
      comm_f := identityAction_incl_comm (E := E) (E' := E') a ha
      comm_g := ha }
  let n : ModuleExtension.toFixedEndpoint E' ⟶ ModuleExtension.toFixedEndpoint E :=
    { hom := inv a
      comm_f := identityAction_incl_comm (E := E') (E' := E) (inv a) hi
      comm_g := hi }
  exact ⟨{ hom := m, inv := n
           hom_inv_id := by apply CategoryTheory.Extension.Hom.ext; exact IsIso.hom_inv_id a
           inv_hom_id := by apply CategoryTheory.Extension.Hom.ext; exact IsIso.inv_hom_id a }⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compatible lift isomorphisms induce fixed-endpoint extension isomorphisms. -/
theorem toModuleExtension_isomorphic [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) {L L' : FlatLift π f' F}
    (hL : Nonempty (FlatLift.Hom L L')) :
    IsIsomorphic (ModuleExtension.toFixedEndpoint (toModuleExtension f' hstrict L))
      (ModuleExtension.toFixedEndpoint (toModuleExtension f' hstrict L')) := by
  obtain ⟨a⟩ := hL
  letI := a.isIso
  apply identityAction_isIsomorphic
    (E := toModuleExtension f' hstrict L)
    (E' := toModuleExtension f' hstrict L') a.hom
  change a.hom ≫ extendRestrictHomEquiv (ringSheafMap π) L'.module F L'.isoHom =
    extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom
  rw [a.comm]
  exact ((extendRestrictAdjunction (ringSheafMap π)).homEquiv_naturality_left
    a.hom L'.isoHom).symm

set_option backward.isDefEq.respectTransparency false in
/-- Fixed-endpoint extension isomorphisms rebuild compatible lift isomorphisms. -/
theorem ofModuleExtension_isomorphic [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm)
    (h_exists h_exists' : Nonempty (FlatLift π f' F))
    {E E' : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))}
    (hE : IsIsomorphic (ModuleExtension.toFixedEndpoint E)
      (ModuleExtension.toFixedEndpoint E')) :
    Nonempty (FlatLift.Hom (ofModuleExtension f' hstrict h_exists E)
      (ofModuleExtension f' hstrict h_exists' E')) := by
  obtain ⟨e⟩ := hE
  have hi : IsIso e.hom.hom :=
    ⟨⟨e.inv.hom, congrArg CategoryTheory.Extension.Hom.hom e.hom_inv_id,
      congrArg CategoryTheory.Extension.Hom.hom e.inv_hom_id⟩⟩
  refine ⟨Hom.of e.hom.hom ?_ hi⟩
  change (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj =
    (extendScalars (ringSheafMap π)).map e.hom.hom ≫
      (extendRestrictHomEquiv (ringSheafMap π) E'.module F).symm E'.proj
  calc
    _ = (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm
        (e.hom.hom ≫ E'.proj) :=
      congrArg (extendRestrictHomEquiv (ringSheafMap π) E.module F).symm e.hom.comm_g.symm
    _ = _ := (extendRestrictAdjunction (ringSheafMap π)).homEquiv_naturality_left_symm
      (show E.module ⟶ E'.module from e.hom.hom) E'.proj

set_option backward.isDefEq.respectTransparency false in
/-- Rebuilding the extension of a lift recovers its compatible isomorphism class. -/
theorem ofModuleExtension_toModuleExtension_isomorphic
    [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (L : FlatLift π f' F) :
    Nonempty (FlatLift.Hom
      (ofModuleExtension f' hstrict h_exists (toModuleExtension f' hstrict L)) L) := by
  refine ⟨Hom.of (𝟙 L.module) ?_ inferInstance⟩
  change (extendRestrictHomEquiv (ringSheafMap π) L.module F).symm
      (extendRestrictHomEquiv (ringSheafMap π) L.module F L.isoHom) =
    (extendScalars (ringSheafMap π)).map (𝟙 L.module) ≫ L.isoHom
  rw [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The extension of a rebuilt lift recovers the fixed-endpoint extension class. -/
theorem toModuleExtension_ofModuleExtension_isomorphic
    [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E : ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) :
    IsIsomorphic (ModuleExtension.toFixedEndpoint
      (toModuleExtension f' hstrict (ofModuleExtension f' hstrict h_exists E)))
      (ModuleExtension.toFixedEndpoint E) := by
  apply identityAction_isIsomorphic
    (E := toModuleExtension f' hstrict (ofModuleExtension f' hstrict h_exists E))
    (E' := E) (𝟙 E.module)
  change 𝟙 E.module ≫ E.proj =
    extendRestrictHomEquiv (ringSheafMap π) E.module F
      ((extendRestrictHomEquiv (ringSheafMap π) E.module F).symm E.proj)
  rw [Category.id_comp, Equiv.apply_symm_apply]

/-- Translate a flat lift by the restriction of an `O`-module extension, using the
Baer sum on the associated extension with `c = 𝟙`. The result remains a flat
lift because `(f, f')` is strict and `F` is flat over `O_B`. -/
def vaddLift [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm)
    (ξ : CategoryTheory.Extension (moduleTensor (ideal π) F) F)
    (L : FlatLift π f' F) : FlatLift π f' F :=
  ofModuleExtension f' hstrict ⟨L⟩
    (ModuleExtension.vaddExtension ξ (toModuleExtension f' hstrict L))

/-- Baer-sum translation preserves isomorphism of flat lifts. -/
theorem vaddLift_isomorphic [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm)
    {ξ ξ' : CategoryTheory.Extension (moduleTensor (ideal π) F) F}
    (hξ : IsIsomorphic ξ ξ') {L L' : FlatLift π f' F}
    (hL : Nonempty (FlatLift.Hom L L')) :
    Nonempty (FlatLift.Hom (vaddLift hstrict ξ L) (vaddLift hstrict ξ' L')) := by
  exact ofModuleExtension_isomorphic hstrict ⟨L⟩ ⟨L'⟩
    (ModuleExtension.vaddExtension_isIsomorphic hξ
      (toModuleExtension_isomorphic hstrict hL))

/-- The Baer-sum action of `O`-module extension classes on isomorphism classes of
flat lifts, along a strict morphism with `F` flat over `O_B`. -/
def vadd [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm)
    (ξ : ExtensionClass (moduleTensor (ideal π) F) F) (E : IsoClass π f' F) :
    IsoClass π f' F :=
  Quotient.map₂ (vaddLift hstrict)
    (fun _ _ hξ _ _ hL ↦ vaddLift_isomorphic hstrict hξ hL) ξ E

/-- The Baer-sum action computes on representatives. -/
theorem vadd_mk [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm)
    (ξ : CategoryTheory.Extension (moduleTensor (ideal π) F) F)
    (L : FlatLift π f' F) :
    vadd hstrict (Quotient.mk (isIsomorphicSetoid
          (CategoryTheory.Extension (moduleTensor (ideal π) F) F)) ξ)
      (Quotient.mk (isomorphicSetoid π f' F) L) =
      Quotient.mk (isomorphicSetoid π f' F) (vaddLift hstrict ξ L) := by
  rfl

/-- The canonical passage to identity-action extensions identifies the two class spaces
and intertwines their Baer translations. Both maps are induced by the explicit constructions. -/
theorem isoClassEquiv_moduleExtension [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F)) :
    ∃ e : IsoClass π f' F ≃
        ModuleExtension.IsoClass (𝟙 (moduleTensor (ideal π) F)),
      (∀ L : FlatLift π f' F, e (IsoClass.mk π f' F L) =
        Quotient.mk (ModuleExtension.isomorphicSetoid (𝟙 (moduleTensor (ideal π) F)))
          (toModuleExtension f' hstrict L)) ∧
      ∀ ξ E, e (vadd hstrict ξ E) = ModuleExtension.vadd ξ (e E) := by
  let t : IsoClass π f' F →
      ModuleExtension.IsoClass (𝟙 (moduleTensor (ideal π) F)) :=
    Quotient.map (toModuleExtension f' hstrict)
      (fun _ _ h => toModuleExtension_isomorphic hstrict h)
  let r : ModuleExtension.IsoClass (𝟙 (moduleTensor (ideal π) F)) →
      IsoClass π f' F :=
    Quotient.map (ofModuleExtension f' hstrict h_exists)
      (fun _ _ h => ofModuleExtension_isomorphic hstrict h_exists h_exists h)
  have hl : Function.LeftInverse r t := by
    intro E
    refine Quotient.inductionOn E ?_
    intro L
    exact Quotient.sound (ofModuleExtension_toModuleExtension_isomorphic hstrict h_exists L)
  have hr : Function.RightInverse r t := by
    intro E
    refine Quotient.inductionOn E ?_
    intro E
    exact Quotient.sound (toModuleExtension_ofModuleExtension_isomorphic hstrict h_exists E)
  let e : IsoClass π f' F ≃ ModuleExtension.IsoClass (𝟙 (moduleTensor (ideal π) F)) :=
    { toFun := t, invFun := r, left_inv := hl, right_inv := hr }
  refine ⟨e, fun _ => rfl, ?_⟩
  intro ξ E
  refine Quotient.inductionOn₂ ξ E ?_
  intro ξ L
  exact Quotient.sound (toModuleExtension_ofModuleExtension_isomorphic hstrict ⟨L⟩
    (ModuleExtension.vaddExtension ξ (toModuleExtension f' hstrict L)))

/-- The split `O`-module extension acts trivially on isomorphism classes. -/
theorem vadd_zero [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (E : IsoClass π f' F) :
    vadd hstrict (0 : ExtensionClass (moduleTensor (ideal π) F) F) E = E := by
  refine Quotient.inductionOn E ?_
  intro L
  obtain ⟨e, _, he⟩ := isoClassEquiv_moduleExtension hstrict ⟨L⟩
  apply e.injective
  rw [he, ModuleExtension.vadd_zero]

/-- The Baer-sum action is an action of the extension group. -/
theorem vadd_add [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm)
    (ξ η : ExtensionClass (moduleTensor (ideal π) F) F)
    (E : IsoClass π f' F) :
    vadd hstrict (ξ + η) E = vadd hstrict ξ (vadd hstrict η E) := by
  refine Quotient.inductionOn E ?_
  intro L
  obtain ⟨e, _, he⟩ := isoClassEquiv_moduleExtension hstrict ⟨L⟩
  apply e.injective
  rw [he, he, he, ModuleExtension.vadd_add]

/-- If at least one flat lift exists, then along a strict morphism with `F` flat
over `O_B`, isomorphism classes form a principal homogeneous space under the
`O`-module extension group of `F` by `I ⊗_O F`. -/
theorem existsUnique_vadd [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm) (h_exists : Nonempty (FlatLift π f' F))
    (E E' : IsoClass π f' F) :
    ∃! ξ : ExtensionClass (moduleTensor (ideal π) F) F,
      vadd hstrict ξ E = E' := by
  obtain ⟨e, _, he⟩ := isoClassEquiv_moduleExtension hstrict h_exists
  obtain ⟨L⟩ := h_exists
  have hmod : Nonempty (ModuleExtension hπ.isSquareZero F (moduleTensor (ideal π) F)
      (𝟙 (moduleTensor (ideal π) F))) := ⟨toModuleExtension f' hstrict L⟩
  obtain ⟨ξ, hξ, huniq⟩ := ModuleExtension.existsUnique_vadd hmod (e E) (e E')
  refine ⟨ξ, e.injective (by rw [he]; exact hξ), ?_⟩
  intro η hη
  apply huniq η
  rw [← he, hη]

variable [HasExt.{w} (ringedSiteModuleCategory.{u, v, max u v, max u v} J O)]

/-- The Baer-sum action on isomorphism classes depends only on the Ext¹ class of the
acting `O`-module extension. -/
theorem vadd_congr_toExt [IsFlat OB ((restrictionAlong f).obj F)]
    (hstrict : IsStrict f f' hcomm)
    {ξ η : ExtensionClass (moduleTensor (ideal π) F) F}
    (h : ExtensionClass.toExt ξ = ExtensionClass.toExt η) (E : IsoClass π f' F) :
    vadd hstrict ξ E = vadd hstrict η E := by
  have hξ : ξ = η :=
    (ExtensionClass.toExt_bijective
      (C := ringedSiteModuleCategory.{u, v, max u v, max u v} J O)
      (A := moduleTensor (ideal π) F) (B := F)).injective h
  rw [hξ]

end FlatLift
end SheafOfModules.RingedSite.FirstOrderThickening
