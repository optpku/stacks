module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sections.Chaotic
import ReasLib.Algebra.Category.ModuleCat.Presheaf.OverSections
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasicoherent module sheaves on a chaotic site

On the chaotic topology, Mathlib's local-presentation predicate for quasicoherence agrees with
the reusable base-change compatibility property of the underlying module presheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite
open scoped ChangeOfRings

noncomputable section

universe u v w

namespace SheafOfModules.IsQuasicoherent

variable {C : Type u} [Category.{v} C]

private theorem chaotic_wEqualsLocallyBijective :
    (⊥ : GrothendieckTopology C).WEqualsLocallyBijective AddCommGrpCat.{w} := by
  haveI (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
      IsIso (toSheafify (⊥ : GrothendieckTopology C) P) :=
    isIso_toSheafify _ (Presheaf.isSheaf_bot P)
  apply GrothendieckTopology.WEqualsLocallyBijective.mk'

attribute [local instance] chaotic_wEqualsLocallyBijective

private theorem chaotic_over_eq (U : C) :
    (⊥ : GrothendieckTopology C).over U = ⊥ := by
  ext X S
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.bot_covering,
    GrothendieckTopology.bot_covering]
  constructor
  · intro h
    apply (Sieve.overEquiv X).injective
    simpa using h
  · rintro rfl
    exact map_top _

variable (O : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]

-- The inverse simply equips a module presheaf with its automatic chaotic
-- sheaf condition. No objects or inverses are selected from existence proofs.
private def chaoticPresheafEquivalence :
    ringedSiteModuleCategory.{u, v, w, w} (⊥ : GrothendieckTopology C) O ≌
      PresheafOfModules.{w} (CategoryTheory.Presheaf.ringPresheafOfComm O.obj) where
  functor := BaseChange.forget O
  inverse :=
    { obj := fun M ↦ ⟨M, Presheaf.isSheaf_bot M.presheaf⟩
      map := fun f ↦ ⟨f⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private theorem evaluation_preservesZero (U : C) :
    (BaseChange.evaluation.{u, v, w, 0} O U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private theorem baseChange_preservesZero {U V : C} (f : U ⟶ V) :
    (BaseChange.functor.{u, v, w, 0} O f).PreservesZeroMorphisms where
  map_zero M N := by
    change (ModuleCat.extendScalars (O.obj.map f.op).hom).map
      (0 : M.val.obj (op V) ⟶ N.val.obj (op V)) = 0
    exact Functor.map_zero _ _ _

attribute [local instance] evaluation_preservesZero baseChange_preservesZero

set_option backward.isDefEq.respectTransparency false in
private theorem unit_baseChange_isIso {U V : C} (f : U ⟶ V) :
    IsIso (BaseChange.map O (unit (ringSheaf _ O)) f) := by
  letI := (O.obj.map f.op).hom.toAlgebra
  let e : (BaseChange.functor O f).obj (unit (ringSheaf _ O)) ≅
      (BaseChange.evaluation O U).obj (unit (ringSheaf _ O)) :=
    (TensorProduct.AlgebraTensorModule.rid (O.obj.obj (op V)) (O.obj.obj (op U))
      (O.obj.obj (op U))).toModuleIso
  have h : BaseChange.map O (unit (ringSheaf _ O)) f = e.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro a
    erw [PresheafOfModules.BaseChange.map_one_tmul]
    change (O.obj.map f.op).hom a = (O.obj.map f.op).hom a * 1
    exact (mul_one _).symm
  rw [h]
  infer_instance

-- Chaotic evaluation preserves the relation cokernel and all the coproducts in a
-- free presentation. Scalar extension preserves these colimits by its adjunction.
set_option backward.isDefEq.respectTransparency false in
private theorem free_baseChange_isIso (I : Type w) {U V : C} (f : U ⟶ V) :
    IsIso (BaseChange.map O (free (R := ringSheaf _ O) I) f) := by
  letI : (BaseChange.forget.{u, v, w, 0} O).IsEquivalence :=
    (chaoticPresheafEquivalence O).isEquivalence_functor
  let K := Discrete.functor (fun _ : I ↦ unit (ringSheaf _ O))
  let α := BaseChange.natTrans O f
  haveI : PreservesColimit K (BaseChange.evaluation O V) := by
    change PreservesColimit K (BaseChange.forget O ⋙
      PresheafOfModules.evaluation _ (op V))
    infer_instance
  letI : (ModuleCat.extendScalars.{w, w, w} (O.obj.map f.op).hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{w, w, w} (O.obj.map f.op).hom).isLeftAdjoint
  haveI : PreservesColimit K (BaseChange.functor O f) := by
    change PreservesColimit K (BaseChange.evaluation O V ⋙
      ModuleCat.extendScalars.{w, w, w} (O.obj.map f.op).hom)
    infer_instance
  haveI : PreservesColimit K (BaseChange.evaluation O U) := by
    change PreservesColimit K (BaseChange.forget O ⋙
      PresheafOfModules.evaluation _ (op U))
    infer_instance
  haveI : ∀ j, IsIso ((Functor.whiskerLeft K α).app j) :=
    fun _ ↦ unit_baseChange_isIso O f
  haveI : IsIso (Functor.whiskerLeft K α) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K α (freeCofan I)
    (isColimitFreeCofan I)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem presentation_baseChange_isIso
    {M : ringedSiteModuleCategory.{u, v, w, w} (⊥ : GrothendieckTopology C) O}
    (P : M.Presentation) {U V : C} (f : U ⟶ V) :
    IsIso (BaseChange.map O M f) := by
  letI : (BaseChange.forget.{u, v, w, 0} O).IsEquivalence :=
    (chaoticPresheafEquivalence O).isEquivalence_functor
  let ρ : free P.relations.I ⟶ free P.generators.I :=
    P.relations.π ≫ kernel.ι P.generators.π
  let K := parallelPair ρ 0
  let α := BaseChange.natTrans O f
  haveI : PreservesColimit K (BaseChange.evaluation O V) := by
    change PreservesColimit K (BaseChange.forget O ⋙
      PresheafOfModules.evaluation _ (op V))
    infer_instance
  letI : (ModuleCat.extendScalars.{w, w, w} (O.obj.map f.op).hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{w, w, w} (O.obj.map f.op).hom).isLeftAdjoint
  haveI : PreservesColimit K (BaseChange.functor O f) := by
    change PreservesColimit K (BaseChange.evaluation O V ⋙
      ModuleCat.extendScalars.{w, w, w} (O.obj.map f.op).hom)
    infer_instance
  haveI : PreservesColimit K (BaseChange.evaluation O U) := by
    change PreservesColimit K (BaseChange.forget O ⋙
      PresheafOfModules.evaluation _ (op U))
    infer_instance
  haveI : ∀ j, IsIso ((Functor.whiskerLeft K α).app j) := by
    rintro (_ | _)
    · exact free_baseChange_isIso O P.relations.I f
    · exact free_baseChange_isIso O P.generators.I f
  haveI : IsIso (Functor.whiskerLeft K α) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K α
    (CokernelCofork.ofπ (f := ρ) P.generators.π (by simp [ρ])) P.isColimit

set_option backward.isDefEq.respectTransparency false in
private def presentationOfBaseChange
    (M : ringedSiteModuleCategory.{u, v, w, w} (⊥ : GrothendieckTopology C) O)
    (T : C) (hT : IsTerminal T)
    (hM : ∀ U : C, IsIso (BaseChange.map O M (hT.from U))) : M.Presentation := by
  letI : (BaseChange.forget.{u, v, w, 0} O).IsEquivalence :=
    (chaoticPresheafEquivalence O).isEquivalence_functor
  let ev := BaseChange.evaluation O T
  letI : PreservesFiniteLimits ev := by
    change PreservesFiniteLimits (BaseChange.forget O ⋙
      PresheafOfModules.evaluation _ (op T))
    infer_instance
  -- Use every section at the terminal object as a generator, and every
  -- terminal section of its actual kernel as a relation.
  let π : free (M.val.obj (op T)) ⟶ M :=
    M.freeHomEquiv.symm (PresheafOfModules.sectionsEquivTerminal M.val T hT).symm
  let q : free ((kernel π).val.obj (op T)) ⟶ kernel π :=
    (kernel π).freeHomEquiv.symm
      (PresheafOfModules.sectionsEquivTerminal (kernel π).val T hT).symm
  haveI : Epi (ev.map π) := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    refine ⟨(freeSection (R := ringSheaf _ O) m).val (op T), ?_⟩
    change (M.freeHomEquiv π m).val (op T) = m
    simp only [π, Equiv.apply_symm_apply]
    exact (PresheafOfModules.sectionsEquivTerminal M.val T hT).apply_symm_apply m
  haveI : Epi (ev.map q) := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    refine ⟨(freeSection (R := ringSheaf _ O) m).val (op T), ?_⟩
    change ((kernel π).freeHomEquiv q m).val (op T) = m
    simp only [q, Equiv.apply_symm_apply]
    exact (PresheafOfModules.sectionsEquivTerminal (kernel π).val T hT).apply_symm_apply m
  let ρ := q ≫ kernel.ι π
  have hρ : ρ ≫ π = 0 := by simp [ρ]
  let S := ShortComplex.mk ρ π hρ
  have PT : IsColimit (CokernelCofork.ofπ (ev.map π)
      (show ev.map ρ ≫ ev.map π = 0 by rw [← ev.map_comp, hρ, ev.map_zero])) := by
    exact isCokernelEpiComp
      (Abelian.epiIsCokernelOfKernel _
        (KernelFork.mapIsLimit _ (kernelIsKernel π) ev)) (ev.map q) (ev.map_comp _ _)
  have hS (U : C) : (S.map (BaseChange.evaluation O U)).Exact ∧
      Epi (BaseChange.evaluation O U |>.map π) := by
    let f := hT.from U
    let F := ModuleCat.extendScalars (O.obj.map f.op).hom
    let P := CokernelCofork.mapIsColimit _ PT F
    haveI := free_baseChange_isIso O (M.val.obj (op T)) f
    haveI := free_baseChange_isIso O ((kernel π).val.obj (op T)) f
    haveI := hM U
    let a := S.mapNatTrans (BaseChange.natTrans O f)
    haveI : IsIso a.τ₁ := free_baseChange_isIso O ((kernel π).val.obj (op T)) f
    haveI : IsIso a.τ₂ := free_baseChange_isIso O (M.val.obj (op T)) f
    haveI : IsIso a.τ₃ := hM U
    haveI : IsIso a := ShortComplex.isIso_of_isIso a
    exact (ShortComplex.exact_and_epi_g_iff_of_iso (asIso a)).mp
      ⟨ShortComplex.exact_of_g_is_cokernel _ P, epi_of_isColimit_cofork P⟩
  have P : IsColimit (CokernelCofork.ofπ π hρ) := by
    apply isColimitOfReflects (BaseChange.forget O)
    apply PresheafOfModules.evaluationJointlyReflectsColimits
    intro X
    haveI : Epi (S.map (BaseChange.evaluation O X.unop)).g := (hS X.unop).2
    exact (CokernelCofork.isColimitMapCoconeEquiv _
      (BaseChange.evaluation O X.unop)).symm (hS X.unop).1.gIsCokernel
  exact presentationOfIsCokernelFree ρ π hρ P

-- These two wrappers only transport the topology equality on a slice; they
-- retain its given presentation and its actual restriction morphisms.
private theorem presentation_baseChange_isIso_of_eq_bot
    {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
    (hJ : J = ⊥) (O' : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : ringedSiteModuleCategory.{u, v, w, w} J O'} (P : M.Presentation)
    {U V : D} (f : U ⟶ V) : IsIso (BaseChange.map O' M f) := by
  subst J
  exact presentation_baseChange_isIso O' P f

private def presentationOfBaseChangeOfEqBot
    {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
    (hJ : J = ⊥) (O' : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : ringedSiteModuleCategory.{u, v, w, w} J O')
    (T : D) (hT : IsTerminal T)
    (hM : ∀ U : D, IsIso (BaseChange.map O' M (hT.from U))) : M.Presentation := by
  subst J
  exact presentationOfBaseChange O' M T hT hM

variable [∀ U : C, HasWeakSheafify
  ((⊥ : GrothendieckTopology C).over U) AddCommGrpCat.{w}]
variable [∀ U : C, ((⊥ : GrothendieckTopology C).over U).WEqualsLocallyBijective
  AddCommGrpCat.{w}]

/-- Lemma 18.24.3 (0GZN): on a chaotic site, a module sheaf is quasicoherent exactly when its
underlying module presheaf is compatible with base change on sections. -/
@[stacks 0GZN]
theorem iff_baseChangeCompatible
    (M : ringedSiteModuleCategory.{u, v, w, w}
      (⊥ : GrothendieckTopology C) O) :
    M.IsQuasicoherent ↔ BaseChange.compatible O M := by
  constructor
  · intro hM
    obtain ⟨q⟩ := hM.nonempty_quasicoherentData
    intro X Y f
    have hcover := q.coversTop X.unop
    rw [GrothendieckTopology.bot_covering] at hcover
    have hmem : Sieve.ofObjects q.X X.unop (𝟙 _) := by rw [hcover]; trivial
    obtain ⟨i, ⟨g⟩⟩ := hmem
    let f' : Over.mk (f.unop ≫ g) ⟶ Over.mk g := Over.homMk f.unop
    exact presentation_baseChange_isIso_of_eq_bot (chaotic_over_eq (q.X i))
      (O.over (q.X i)) (q.presentation i) f'
  · intro hM
    refine ⟨⟨{ I := C, X := id, coversTop := ?_, presentation := ?_ }⟩⟩
    · intro X
      apply GrothendieckTopology.covering_of_eq_top
      ext Y f
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Y, ⟨𝟙 Y⟩⟩⟩
    · intro U
      apply presentationOfBaseChangeOfEqBot (chaotic_over_eq U) (O.over U)
        (M.over U) (Over.mk (𝟙 U)) Over.mkIdTerminal
      intro V
      change IsIso (PresheafOfModules.BaseChange.map O.obj M.val
        ((Over.mkIdTerminal.from V).left).op)
      exact hM _

/-- The base-change criterion for quasicoherence, expanded as an isomorphism condition on every
canonical comparison map. -/
theorem iff_isIso_map
    (M : ringedSiteModuleCategory.{u, v, w, w}
      (⊥ : GrothendieckTopology C) O) :
    M.IsQuasicoherent ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V), IsIso (BaseChange.map O M f) := by
  rw [iff_baseChangeCompatible O M]
  change (∀ ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y),
    IsIso (PresheafOfModules.BaseChange.map O.obj M.val f)) ↔ _
  exact ⟨fun h _ _ f ↦ h f.op, fun h _ _ f ↦ h f.unop⟩

end SheafOfModules.IsQuasicoherent
