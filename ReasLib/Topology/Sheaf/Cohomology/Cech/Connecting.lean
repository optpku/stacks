module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import ReasLib.Topology.OpenCover.Refinement
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import ReasLib.Topology.Sheaf.Cohomology.Cech.ColimitComparison

/-!
# Čech connecting map in degree zero

A short exact sequence of abelian sheaves on a topological space induces an explicit boundary
map from global sections of the quotient to global Čech cohomology in degree one of the kernel.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.Cech

variable {X : TopCat.{u}}

/-- A choice of open cover together with local `F₂`-lifts of a global section of `F₃`. -/
structure Lift {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (τ : S.X₃.presheaf.obj (op ⊤)) where
  /-- The open cover on which local lifts exist. -/
  cover : OpenCover.{u} X
  /-- The local `F₂`-section over each member of the cover. -/
  localSection : ∀ i : cover.index, S.X₂.presheaf.obj (op (cover.obj i))
  /-- Each local section maps to the restriction of the global `F₃`-section. -/
  isLift : ∀ i : cover.index,
    S.g.hom.app (op (cover.obj i)) (localSection i) =
      S.X₃.presheaf.map (homOfLE (le_top : cover.obj i ≤ ⊤)).op τ

/-- Package an indexed family of local `F₂`-lifts on a given open cover. -/
def Lift.ofFamily {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (𝒰 : OpenCover.{u} X)
    (s : ∀ i : 𝒰.index, S.X₂.presheaf.obj (op (𝒰.obj i)))
    (hs : ∀ i : 𝒰.index,
      S.g.hom.app (op (𝒰.obj i)) (s i) =
        S.X₃.presheaf.map (homOfLE (le_top : 𝒰.obj i ≤ ⊤)).op τ) :
    Lift τ where
  cover := 𝒰
  localSection := s
  isLift := hs

/-- The cover packaged by `Lift.ofFamily` is the supplied open cover. -/
theorem Lift.ofFamily_cover {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (𝒰 : OpenCover.{u} X)
    (s : ∀ i : 𝒰.index, S.X₂.presheaf.obj (op (𝒰.obj i)))
    (hs : ∀ i : 𝒰.index,
      S.g.hom.app (op (𝒰.obj i)) (s i) =
        S.X₃.presheaf.map (homOfLE (le_top : 𝒰.obj i ≤ ⊤)).op τ) :
    (Lift.ofFamily 𝒰 s hs).cover = 𝒰 := rfl

/-- A lifting cover covers the ambient space and all its local sections lift the restricted
global section. -/
theorem Lift.spec {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    IsOpenCover L.cover.obj ∧ ∀ i : L.cover.index,
      S.g.hom.app (op (L.cover.obj i)) (L.localSection i) =
        S.X₃.presheaf.map (homOfLE (le_top : L.cover.obj i ≤ ⊤)).op τ := by
  exact ⟨L.cover.isCover, L.isLift⟩

/-- Opens on which a local `F₂`-lift of a global `F₃`-section exists. -/
def Lift.Index {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (τ : S.X₃.presheaf.obj (op ⊤)) : Type u :=
  { V : Opens X // ∃ t : S.X₂.presheaf.obj (op V),
      S.g.hom.app (op V) t =
        S.X₃.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op τ }

/-- Local surjectivity of a sheaf epimorphism makes the lift opens an open cover. -/
theorem Lift.index_isCover {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ : S.X₃.presheaf.obj (op ⊤)) :
    IsOpenCover fun V : Lift.Index τ ↦ V.val := by
  have hg := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr hS.epi_g
  apply IsOpenCover.mk
  apply top_unique
  intro x hx
  obtain ⟨V, hV, ⟨t, ht⟩, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp hg ⊤ τ x hx
  exact (le_iSup (fun V : Lift.Index τ ↦ V.val) ⟨V, t, ht⟩) hxV

/-- The local-surjectivity cover of a global `F₃`-section, with chosen `F₂`-lifts. -/
def Lift.ofGlobalSection {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ : S.X₃.presheaf.obj (op ⊤)) : Lift τ :=
  Lift.ofFamily (OpenCover.ofFamily (fun V : Lift.Index τ ↦ V.val)
      (Lift.index_isCover hS τ))
    (fun V ↦ Classical.choose V.property)
    (fun V ↦ Classical.choose_spec V.property)

/-- The local-surjectivity lift is indexed by the opens admitting a local `F₂`-section. -/
theorem Lift.ofGlobalSection_index {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ : S.X₃.presheaf.obj (op ⊤)) :
    (Lift.ofGlobalSection hS τ).cover.index = Lift.Index τ := rfl

/-- The `F₂`-valued Čech 1-cochain given by differences of restricted local lifts. -/
def coboundary {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    TopCat.Presheaf.Cech.term L.cover.obj S.X₂.presheaf 1 :=
  fun σ ↦
    S.X₂.presheaf.map
        (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) 0)).op (L.localSection (σ 0)) -
      S.X₂.presheaf.map
        (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) 1)).op (L.localSection (σ 1))

/-- Evaluating the difference cochain recovers the restricted local lifts. -/
theorem coboundary_apply {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ)
    (σ : Fin 2 → L.cover.index) :
    coboundary L σ =
      S.X₂.presheaf.map
          (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) 0)).op (L.localSection (σ 0)) -
        S.X₂.presheaf.map
          (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) 1)).op (L.localSection (σ 1)) := rfl

/-- The difference cochain is a Čech coboundary, represented by the negative local-lift
zero-cochain for the alternating differential. -/
theorem coboundary_eq_d {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    ∃ s : TopCat.Presheaf.Cech.term L.cover.obj S.X₂.presheaf 0,
      coboundary L = TopCat.Presheaf.Cech.differential L.cover.obj S.X₂.presheaf 0 s := by
  let s : TopCat.Presheaf.Cech.term L.cover.obj S.X₂.presheaf 0 := fun σ ↦
    -S.X₂.presheaf.map
      (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) 0)).op (L.localSection (σ 0))
  refine ⟨s, ?_⟩
  funext σ
  change coboundary L σ =
    TopCat.Presheaf.Cech.differentialToFun L.cover.obj S.X₂.presheaf 0 s σ
  dsimp only [TopCat.Presheaf.Cech.differentialToFun]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    TopCat.Presheaf.Cech.restriction, s, map_neg, neg_neg, ← Functor.map_comp_apply]
  rw [coboundary, sub_eq_add_neg]
  exact add_comm _ _

/-- A total inverse-based `F₁`-valued cochain associated to the difference cochain. Under
short exactness it is the unique cochain mapped by `S.f` to that difference. -/
def cochain {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    TopCat.Presheaf.Cech.term L.cover.obj S.X₁.presheaf 1 :=
  fun σ ↦ Function.invFun (fun t ↦ S.f.hom.app
      (op (TopCat.Presheaf.Cech.intersection L.cover.obj σ)) t)
    (coboundary L σ)

/-- Under short exactness, the `F₁`-valued cochain maps to the difference cochain. -/
theorem cochain_apply {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ)
    (σ : Fin 2 → L.cover.index) :
    S.f.hom.app (op (TopCat.Presheaf.Cech.intersection L.cover.obj σ)) (cochain L σ) =
      coboundary L σ := by
  apply Function.invFun_eq
  apply TopCat.Sheaf.sections_exact_of_left_exact hS.exact hS.mono_f
  let V := TopCat.Presheaf.Cech.intersection L.cover.obj σ
  have h (j : Fin 2) :
      S.g.hom.app (op V)
        (S.X₂.presheaf.map (homOfLE (iInf_le (fun a ↦ L.cover.obj (σ a)) j)).op
          (L.localSection (σ j))) =
        S.X₃.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op τ := by
    rw [← ConcreteCategory.comp_apply, S.g.hom.naturality,
      ConcreteCategory.comp_apply, L.isLift, ← Functor.map_comp_apply]
    rfl
  dsimp only [coboundary]
  rw [map_sub, h 0, h 1, sub_self]

/-- Under short exactness, the transported `F₁`-valued difference cochain is a cocycle in the
ordinary Čech complex. -/
theorem cochain_isCocycle {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    let K := TopCat.Presheaf.cechComplex L.cover.obj S.X₁.presheaf
    K.d 1 2 ((TopCat.Presheaf.Cech.termIso L.cover.obj S.X₁.presheaf 1).inv
      (cochain L)) = 0 := by
  letI : Mono S.f := hS.mono_f
  haveI : Mono S.f.hom := (TopCat.Sheaf.forget AddCommGrpCat X).map_mono S.f
  have hd : TopCat.Presheaf.Cech.differential L.cover.obj S.X₂.presheaf 1
      (coboundary L) = 0 := by
    obtain ⟨s, hs⟩ := coboundary_eq_d L
    rw [hs, ← ConcreteCategory.comp_apply, TopCat.Presheaf.Cech.differential_comp]
    rfl
  have hc : TopCat.Presheaf.Cech.differential L.cover.obj S.X₁.presheaf 1
      (cochain L) = 0 := by
    funext σ
    apply (AddCommGrpCat.mono_iff_injective
      (S.f.hom.app (op (TopCat.Presheaf.Cech.intersection L.cover.obj σ)))).mp
        inferInstance
    have h (j : Fin 3) :
        S.f.hom.app (op (TopCat.Presheaf.Cech.intersection L.cover.obj σ))
          (TopCat.Presheaf.Cech.restriction L.cover.obj S.X₁.presheaf σ j
            (cochain L (σ ∘ j.succAboveEmb))) =
          TopCat.Presheaf.Cech.restriction L.cover.obj S.X₂.presheaf σ j
            (coboundary L (σ ∘ j.succAboveEmb)) := by
      dsimp only [TopCat.Presheaf.Cech.restriction]
      rw [← ConcreteCategory.comp_apply, S.f.hom.naturality,
        ConcreteCategory.comp_apply, cochain_apply hS]
    change S.f.hom.app _
      (TopCat.Presheaf.Cech.differentialToFun L.cover.obj S.X₁.presheaf 1
        (cochain L) σ) = S.f.hom.app _ 0
    have hdσ : TopCat.Presheaf.Cech.differentialToFun L.cover.obj S.X₂.presheaf 1
        (coboundary L) σ = 0 := congrFun hd σ
    simpa only [TopCat.Presheaf.Cech.differentialToFun, map_sum, map_zsmul,
      h, map_zero] using hdσ
  intro K
  apply (AddCommGrpCat.mono_iff_injective
    (TopCat.Presheaf.Cech.termIso L.cover.obj S.X₁.presheaf 2).hom).mp inferInstance
  rw [map_zero]
  change (K.d 1 2 ≫ (TopCat.Presheaf.Cech.termIso L.cover.obj S.X₁.presheaf 2).hom)
    ((TopCat.Presheaf.Cech.termIso L.cover.obj S.X₁.presheaf 1).inv (cochain L)) = 0
  rw [TopCat.Presheaf.Cech.termIso_comm_d]
  simpa only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] using hc

/-- A total inverse-based coverwise class obtained by projecting a chosen preimage under the
cycle inclusion. When the transported cochain is a cycle, it represents that cochain's class. -/
def coverwiseClass {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    (TopCat.Presheaf.cechComplex L.cover.obj S.X₁.presheaf).homology 1 :=
  let K := TopCat.Presheaf.cechComplex L.cover.obj S.X₁.presheaf
  K.homologyπ 1
    (Function.invFun (fun z ↦ K.iCycles 1 z)
      ((TopCat.Presheaf.Cech.termIso L.cover.obj S.X₁.presheaf 1).inv (cochain L)))

/-- Every cycle representing the transported `F₁`-cochain has the prescribed coverwise class
as its image under the homology projection. -/
theorem coverwiseClass_spec {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    let K := TopCat.Presheaf.cechComplex L.cover.obj S.X₁.presheaf
    ∀ z : K.cycles 1,
      K.iCycles 1 z = (TopCat.Presheaf.Cech.termIso L.cover.obj S.X₁.presheaf 1).inv
        (cochain L) → coverwiseClass L = K.homologyπ 1 z := by
  intro K z hz
  have hi : Function.Injective (fun z ↦ K.iCycles 1 z) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  dsimp only [coverwiseClass]
  rw [← hz, Function.leftInverse_invFun hi]

/-- Global Čech class of a lifting cover, obtained by pushing the coverwise class along
`stageMap`. -/
def classOf {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    cohomology.{u, u, u} S.X₁ 1 :=
  stageMap.{u, u, u} L.cover S.X₁ 1 (ULift.up (coverwiseClass L))

/-- The global class is the image of the coverwise class under the refinement-stage map. -/
theorem classOf_spec {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    {τ : S.X₃.presheaf.obj (op ⊤)} (L : Lift τ) :
    classOf L = stageMap.{u, u, u} L.cover S.X₁ 1 (ULift.up (coverwiseClass L)) := rfl

/-- Underlying function of the Čech boundary map on global sections. -/
def deltaToFun {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ : S.X₃.presheaf.obj (op ⊤)) :
    cohomology.{u, u, u} S.X₁ 1 :=
  classOf (Lift.ofGlobalSection hS τ)

/-- The boundary function is independent of the chosen lifting cover. -/
theorem delta_spec {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ : S.X₃.presheaf.obj (op ⊤)) (L : Lift τ) :
    deltaToFun hS τ = classOf L := sorry

/-- Additivity of the underlying Čech boundary function. -/
theorem deltaToFun_map_add {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ₁ τ₂ : S.X₃.presheaf.obj (op ⊤)) :
    deltaToFun hS (τ₁ + τ₂) = deltaToFun hS τ₁ + deltaToFun hS τ₂ := by
  let L₁ := Lift.ofGlobalSection hS τ₁
  let L₂ := Lift.ofGlobalSection hS τ₂
  have hcover : IsOpenCover
      (fun i : L₁.cover.index × L₂.cover.index ↦ L₁.cover.obj i.1 ⊓ L₂.cover.obj i.2) := by
    apply IsOpenCover.mk
    apply top_unique
    intro x hx
    obtain ⟨i, hi⟩ := L₁.cover.isCover.exists_mem x
    obtain ⟨j, hj⟩ := L₂.cover.isCover.exists_mem x
    exact (le_iSup
      (fun i : L₁.cover.index × L₂.cover.index ↦ L₁.cover.obj i.1 ⊓ L₂.cover.obj i.2)
      (i, j)) ⟨hi, hj⟩
  let 𝒰 := OpenCover.ofFamily _ hcover
  let s₁ : ∀ i : 𝒰.index, S.X₂.presheaf.obj (op (𝒰.obj i)) := fun i ↦
    S.X₂.presheaf.map (homOfLE inf_le_left).op (L₁.localSection i.1)
  let s₂ : ∀ i : 𝒰.index, S.X₂.presheaf.obj (op (𝒰.obj i)) := fun i ↦
    S.X₂.presheaf.map (homOfLE inf_le_right).op (L₂.localSection i.2)
  have hs₁ (i : 𝒰.index) : S.g.hom.app (op (𝒰.obj i)) (s₁ i) =
      S.X₃.presheaf.map (homOfLE (le_top : 𝒰.obj i ≤ ⊤)).op τ₁ := by
    calc
      _ = S.X₃.presheaf.map
          (homOfLE (show 𝒰.obj i ≤ L₁.cover.obj i.1 from inf_le_left)).op
          (S.g.hom.app (op (L₁.cover.obj i.1)) (L₁.localSection i.1)) := by
        dsimp only [s₁, TopCat.Sheaf.presheaf]
        exact S.g.hom.naturality_apply
          (homOfLE (show 𝒰.obj i ≤ L₁.cover.obj i.1 from inf_le_left)).op
          (L₁.localSection i.1)
      _ = _ := by
        rw [L₁.isLift, ← Functor.map_comp_apply]
        rfl
  have hs₂ (i : 𝒰.index) : S.g.hom.app (op (𝒰.obj i)) (s₂ i) =
      S.X₃.presheaf.map (homOfLE (le_top : 𝒰.obj i ≤ ⊤)).op τ₂ := by
    calc
      _ = S.X₃.presheaf.map
          (homOfLE (show 𝒰.obj i ≤ L₂.cover.obj i.2 from inf_le_right)).op
          (S.g.hom.app (op (L₂.cover.obj i.2)) (L₂.localSection i.2)) := by
        dsimp only [s₂, TopCat.Sheaf.presheaf]
        exact S.g.hom.naturality_apply
          (homOfLE (show 𝒰.obj i ≤ L₂.cover.obj i.2 from inf_le_right)).op
          (L₂.localSection i.2)
      _ = _ := by
        rw [L₂.isLift, ← Functor.map_comp_apply]
        rfl
  let A : Lift τ₁ := ⟨𝒰, s₁, hs₁⟩
  let B : Lift τ₂ := ⟨𝒰, s₂, hs₂⟩
  let C : Lift (τ₁ + τ₂) := ⟨𝒰, (fun i ↦ s₁ i + s₂ i), (fun i ↦ by
    rw [map_add, hs₁, hs₂, map_add])⟩
  letI : Mono S.f := hS.mono_f
  haveI : Mono S.f.hom := (TopCat.Sheaf.forget AddCommGrpCat X).map_mono S.f
  have hc : cochain C = cochain A + cochain B := by
    funext σ
    change cochain C σ = cochain A σ + cochain B σ
    apply (AddCommGrpCat.mono_iff_injective
      (S.f.hom.app (op (TopCat.Presheaf.Cech.intersection 𝒰.obj σ)))).mp
        inferInstance
    rw [map_add, cochain_apply hS C, cochain_apply hS A, cochain_apply hS B]
    dsimp only [coboundary, C, A, B]
    simp only [map_add]
    abel
  let K := TopCat.Presheaf.cechComplex 𝒰.obj S.X₁.presheaf
  let e := TopCat.Presheaf.Cech.termIso 𝒰.obj S.X₁.presheaf 1
  let z₁ : K.cycles 1 := (K.sc 1).abCyclesIso.inv
    ⟨e.inv (cochain A), by
      change K.d 1 ((ComplexShape.up ℕ).next 1) (e.inv (cochain A)) = 0
      rw [CochainComplex.next]
      exact cochain_isCocycle hS A⟩
  let z₂ : K.cycles 1 := (K.sc 1).abCyclesIso.inv
    ⟨e.inv (cochain B), by
      change K.d 1 ((ComplexShape.up ℕ).next 1) (e.inv (cochain B)) = 0
      rw [CochainComplex.next]
      exact cochain_isCocycle hS B⟩
  have hz₁ : K.iCycles 1 z₁ = e.inv (cochain A) :=
    (K.sc 1).abCyclesIso_inv_apply_iCycles _
  have hz₂ : K.iCycles 1 z₂ = e.inv (cochain B) :=
    (K.sc 1).abCyclesIso_inv_apply_iCycles _
  have hz : K.iCycles 1 (z₁ + z₂) = e.inv (cochain C) := by
    rw [map_add, hz₁, hz₂, hc, map_add]
  have hclass : coverwiseClass C = coverwiseClass A + coverwiseClass B := by
    rw [coverwiseClass_spec C (z₁ + z₂) hz, coverwiseClass_spec A z₁ hz₁,
      coverwiseClass_spec B z₂ hz₂, map_add]
  rw [delta_spec hS (τ₁ + τ₂) C, delta_spec hS τ₁ A, delta_spec hS τ₂ B]
  change stageMap 𝒰 S.X₁ 1 (ULift.up (coverwiseClass C)) =
    stageMap 𝒰 S.X₁ 1 (ULift.up (coverwiseClass A)) +
      stageMap 𝒰 S.X₁ 1 (ULift.up (coverwiseClass B))
  rw [hclass, ← map_add]
  rfl

/-- The Čech boundary map `H⁰(X, F₃) ⟶ Čech H¹(X, F₁)` attached to a short exact sequence
of abelian sheaves. -/
def delta {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact) :
    (TopCat.Presheaf.Cech.Colimit.universeLift.{u}).obj (S.X₃.presheaf.obj (op ⊤)) ⟶
      cohomology.{u, u, u} S.X₁ 1 :=
  AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun τ ↦ deltaToFun hS (ULift.down τ))
      (fun τ₁ τ₂ ↦ deltaToFun_map_add hS (ULift.down τ₁) (ULift.down τ₂)))

/-- Evaluating the boundary morphism on a universe-lifted global section recovers `deltaToFun`. -/
theorem delta_apply {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ : S.X₃.presheaf.obj (op ⊤)) :
    delta hS (ULift.up τ) = deltaToFun hS τ := rfl

/-- Sheaf epimorphisms admit local lifts of every global section. -/
theorem exists_lift {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (τ : S.X₃.presheaf.obj (op ⊤)) :
    Nonempty (Lift τ) := ⟨Lift.ofGlobalSection hS τ⟩

end TopCat.Sheaf.Cohomology.Cech

end
