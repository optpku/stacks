module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Conormal
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Conormal sequences on a ringed site

This module constructs the conormal sequence of composable morphisms of commutative-ring
sheaves on an arbitrary site.  It exposes both the objectwise formula
`I / I ^ 2 ⟶ O₃ ⊗[O₂] Ω(O₂/O₁)` and the sheaf-level short exact sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open PresheafOfModules.DifferentialsConstruction
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O₁ O₂ O₃ : Sheaf J CommRingCat.{w}}

/-- The kernel ideal of a ring-sheaf morphism on one object of the site. -/
abbrev conormalIdeal
    (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    Ideal (O₂.obj.obj U) :=
  PresheafOfModules.KernelCotangent.ideal α.hom U

section

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]

/-- Kernel ideals of a ring-sheaf morphism are compatible with restriction. -/
theorem conormalIdeal_le_comap
    (α : O₂ ⟶ O₃) {U V : Cᵒᵖ} (i : U ⟶ V) :
    conormalIdeal α U ≤
      (conormalIdeal α V).comap ((O₂.obj.map i).hom) := by
  intro x hx
  change α.hom.app V (O₂.obj.map i x) = 0
  exact (CategoryTheory.congr_fun (α.hom.naturality i) x).trans
    ((congrArg (O₃.obj.map i) hx).trans ((O₃.obj.map i).hom.map_zero))

end

/-- The objectwise cotangent module `I / I ^ 2`. -/
abbrev conormalObj
    (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    ModuleCat (O₂.obj.obj U) :=
  PresheafOfModules.KernelCotangent.obj α.hom U

/-- Restriction maps on the objectwise cotangent modules. -/
abbrev conormalRestriction
    (α : O₂ ⟶ O₃) {U V : Cᵒᵖ} (i : U ⟶ V) :
    conormalObj α U ⟶
      (ModuleCat.restrictScalars
        (((ringSheaf J O₂).obj.map i).hom)).obj
        (conormalObj α V) :=
  PresheafOfModules.KernelCotangent.map α.hom i

/-- Restriction on conormal modules sends a cotangent generator to the restricted generator. -/
theorem conormalRestriction_toCotangent
    (α : O₂ ⟶ O₃) {U V : Cᵒᵖ} (i : U ⟶ V) (x : conormalIdeal α U) :
    conormalRestriction α i ((conormalIdeal α U).toCotangent x) =
      (conormalIdeal α V).toCotangent
        ⟨((O₂.obj.map i).hom) x, conormalIdeal_le_comap α i x.2⟩ := rfl

/-- Identity restrictions act trivially on the cotangent modules. -/
theorem conormalRestriction_id
    (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    conormalRestriction α (𝟙 U) =
      (ModuleCat.restrictScalarsId'
        (((ringSheaf J O₂).obj.map (𝟙 U)).hom)
        (congrArg RingCat.Hom.hom
          ((ringSheaf J O₂).obj.map_id U))).inv.app _ :=
  PresheafOfModules.KernelCotangent.map_id α.hom U

/-- Cotangent restriction maps compose functorially. -/
theorem conormalRestriction_comp
    (α : O₂ ⟶ O₃) {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    conormalRestriction α (i ≫ j) =
      conormalRestriction α i ≫
        (ModuleCat.restrictScalars
          (((ringSheaf J O₂).obj.map i).hom)).map
          (conormalRestriction α j) ≫
        (ModuleCat.restrictScalarsComp'
          (((ringSheaf J O₂).obj.map i).hom)
          (((ringSheaf J O₂).obj.map j).hom)
          (((ringSheaf J O₂).obj.map (i ≫ j)).hom)
          (congrArg RingCat.Hom.hom
            ((ringSheaf J O₂).obj.map_comp i j))).inv.app _ :=
  PresheafOfModules.KernelCotangent.map_comp α.hom i j

/-- The presheaf of objectwise conormal modules. -/
def conormalPresheaf
    (α : O₂ ⟶ O₃) :
    PresheafOfModules (ringSheaf J O₂).obj :=
  PresheafOfModules.KernelCotangent.presheaf α.hom

/-- The conormal sheaf before extension of scalars to the quotient ring sheaf. -/
noncomputable def conormalSourceOverSource
    (α : O₂ ⟶ O₃) :
    SheafOfModules (ringSheaf J O₂) :=
  (PresheafOfModules.sheafification
      (𝟙 (ringSheaf J O₂).obj)).obj
    (conormalPresheaf α)

/-- The scalar-extended conormal source term. -/
@[stacks 08TF "conormal source", stacks 08TS "conormal source"]
abbrev conormalSource
    (α : O₂ ⟶ O₃) :
    SheafOfModules (ringSheaf J O₃) :=
  (extendAlong α).obj (conormalSourceOverSource α)

/-- The extension-restriction unit for the conormal source. -/
@[stacks 08TF "conormal extension unit", stacks 08TS "conormal extension unit"]
noncomputable def conormalSourceUnit
    (α : O₂ ⟶ O₃) :
    conormalSourceOverSource α ⟶
      (restrictionAlong α).obj (conormalSource α) :=
  (extendRestrictAdj α).unit.app (conormalSourceOverSource α)

/-- The canonical map from the conormal presheaf to the restricted scalar-extended sheaf. -/
@[stacks 08TS "conormal presheaf extension unit"]
noncomputable def conormalSourcePresheafUnit
    (α : O₂ ⟶ O₃) :
    conormalPresheaf α ⟶
      ((restrictionAlong α).obj (conormalSource α)).val :=
  (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J O₂).obj)).unit.app (conormalPresheaf α) ≫
    (conormalSourceUnit α).val

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] in
set_option backward.isDefEq.respectTransparency false in
/-- A locally bijective presheaf map to a module sheaf descends to an
isomorphism, also when the coefficient ring is being sheafified. -/
theorem isIso_sheafificationDesc
    {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}}
    (a : R₀ ⟶ R.obj)
    [Presheaf.IsLocallyInjective J a] [Presheaf.IsLocallySurjective J a]
    {M : PresheafOfModules.{w} R₀} {N : SheafOfModules.{w} R}
    (g : M ⟶ (PresheafOfModules.restrictScalars a).obj N.val)
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map g)]
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map g)] :
    IsIso ((PresheafOfModules.sheafificationHomEquiv a).symm g) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf R)]
  rw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  rw [Adjunction.homEquiv_counit]
  haveI : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf R₀).map g)) :=
    (J.W_iff ((PresheafOfModules.toPresheaf R₀).map g)).mp
    (J.W_of_isLocallyBijective _)
  infer_instance

/-- Restricting a kernel class in the actual conormal sheaf gives the class of the
restricted kernel section. This includes both sheafification and extension of scalars. -/
theorem conormalSourcePresheafUnit_toCotangent_res
    (α : O₂ ⟶ O₃) {U V : Cᵒᵖ} (i : U ⟶ V) (x : conormalIdeal α U) :
    (((restrictionAlong α).obj (conormalSource α)).val.map i)
        ((conormalSourcePresheafUnit α).app U ((conormalIdeal α U).toCotangent x)) =
      (conormalSourcePresheafUnit α).app V
        ((conormalIdeal α V).toCotangent
          ⟨(O₂.obj.map i).hom x, conormalIdeal_le_comap α i x.2⟩) := by
  rw [← conormalRestriction_toCotangent α i]
  exact (PresheafOfModules.naturality_apply (conormalSourcePresheafUnit α) i _).symm

/-- The scalar-extended tensor term `O₃ ⊗[O₂] Ω(O₂/O₁)`. -/
@[stacks 08TF "base-changed differentials", stacks 08TS "conormal tensor term"]
abbrev conormalTensorTerm
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    SheafOfModules (ringSheaf J O₃) :=
  (extendAlong α).obj Ω(φ)

/-- The value `1 ⊗ d x` in the restricted scalar extension of relative differentials. -/
abbrev conormalGeneratorApply
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ)
    (x : conormalIdeal α U) :
    ((restrictionAlong α).obj (conormalTensorTerm φ α)).val.obj U :=
  ((extendRestrictAdj α).unit.app Ω(φ)).val.app U
    (((relativeDifferential φ).app U).d x.1)

/-- The generator formula `x ↦ 1 ⊗ d x` is additive. -/
theorem conormalGeneratorApply_add
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ)
    (x y : conormalIdeal α U) :
    conormalGeneratorApply φ α U (x + y) =
      conormalGeneratorApply φ α U x + conormalGeneratorApply φ α U y := by
  dsimp [conormalGeneratorApply]
  rw [map_add, map_add]
  rfl

/-- The generator formula `x ↦ 1 ⊗ d x` is linear over the middle ring. -/
theorem conormalGeneratorApply_smul
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ)
    (r : O₂.obj.obj U) (x : conormalIdeal α U) :
    conormalGeneratorApply φ α U (r • x) =
      r • conormalGeneratorApply φ α U x := sorry

/-- The linear map on the kernel ideal sending `x` to `1 ⊗ d x`. -/
def conormalIdealToDifferentials
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    conormalIdeal α U →ₗ[O₂.obj.obj U]
      ((restrictionAlong α).obj (conormalTensorTerm φ α)).val.obj U where
  toFun := conormalGeneratorApply φ α U
  map_add' := conormalGeneratorApply_add φ α U
  map_smul' := conormalGeneratorApply_smul φ α U

/-- The generator map vanishes on products in the kernel ideal. -/
theorem conormalIdealToDifferentials_mul
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ)
    (x y : conormalIdeal α U) :
    conormalIdealToDifferentials φ α U (x * y) = 0 := sorry

/-- The sectionwise conormal map sends a class in `Ker(α) / Ker(α) ^ 2` to `1 ⊗ d x`. -/
abbrev sectionConormalMap
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    conormalObj α U →ₗ[O₂.obj.obj U]
      ((restrictionAlong α).obj (conormalTensorTerm φ α)).val.obj U :=
  Ideal.Cotangent.lift (conormalIdealToDifferentials φ α U)
    (conormalIdealToDifferentials_mul φ α U)

/-- The sectionwise conormal map as a morphism of objectwise module categories. -/
private abbrev sectionConormalHom
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    conormalObj α U ⟶
      ((restrictionAlong α).obj (conormalTensorTerm φ α)).val.obj U :=
  ConcreteCategory.ofHom (C := ModuleCat (O₂.obj.obj U))
    (sectionConormalMap φ α U)

/-- Naturality of the sectionwise conormal map under restriction. -/
private theorem sectionConormalHom_naturality
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) {U V : Cᵒᵖ} (i : U ⟶ V) :
    (conormalPresheaf α).map i ≫
        (ModuleCat.restrictScalars
          (((ringSheaf J O₂).obj.map i).hom)).map
          (sectionConormalHom φ α V) =
      sectionConormalHom φ α U ≫
        ((restrictionAlong α).obj (conormalTensorTerm φ α)).val.map i := sorry

/-- The presheaf morphism underlying the conormal map. -/
private def conormalPresheafHom
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    conormalPresheaf α ⟶
      ((restrictionAlong α).obj (conormalTensorTerm φ α)).val where
  app U := sectionConormalHom φ α U
  naturality i := sectionConormalHom_naturality φ α i

/-- The conormal map viewed over the middle ring sheaf. -/
@[no_expose] noncomputable def conormalMapOverSource
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    conormalSourceOverSource α ⟶
      (restrictionAlong α).obj (conormalTensorTerm φ α) :=
  ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J O₂).obj)).homEquiv
      (conormalPresheaf α)
      ((restrictionAlong α).obj (conormalTensorTerm φ α))).symm
    (conormalPresheafHom φ α)

/-- The canonical conormal map
`Ker(α) / Ker(α) ^ 2 ⟶ O₃ ⊗[O₂] Ω(O₂/O₁)`. -/
@[stacks 08TF "left map", stacks 08TS "left map"]
noncomputable def conormalMap
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    conormalSource α ⟶ conormalTensorTerm φ α :=
  ((extendRestrictAdj α).homEquiv
      (conormalSourceOverSource α)
      (conormalTensorTerm φ α)).symm
    (conormalMapOverSource φ α)

/-- Under extension-restriction adjunction, the conormal map is the map induced by
`x ↦ 1 ⊗ d x` on the conormal presheaf. -/
@[simp]
theorem conormalMap_adj
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    (extendRestrictAdj α).homEquiv
        (conormalSourceOverSource α) (conormalTensorTerm φ α)
        (conormalMap φ α) =
      conormalMapOverSource φ α :=
  ((extendRestrictAdj α).homEquiv _ _).apply_symm_apply _

/-- The canonical commutative square comparing `φ` with `φ ≫ α`. -/
theorem conormalSquare
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    CommSq (𝟙 O₁) φ (φ ≫ α) α := ⟨by simp⟩

/-- The canonical map
`O₃ ⊗[O₂] Ω(O₂/O₁) ⟶ Ω(O₃/O₁)` in the conormal sequence. -/
@[stacks 08TF "right map", stacks 08TS "right map"]
noncomputable def conormalToDifferentials
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    conormalTensorTerm φ α ⟶ Ω(φ ≫ α) :=
  ((extendRestrictAdj α).homEquiv
      Ω(φ)
      Ω(φ ≫ α)).symm
    (RelativeDifferentials.map (conormalSquare φ α))

/-- Under extension-restriction adjunction, the right conormal morphism is the canonical map
on relative differentials induced by the square `conormalSquare φ α`. -/
@[simp]
theorem conormalToDifferentials_adj
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    (extendRestrictAdj α).homEquiv
        Ω(φ) Ω(φ ≫ α)
        (conormalToDifferentials φ α) =
      RelativeDifferentials.map (conormalSquare φ α) :=
  ((extendRestrictAdj α).homEquiv _ _).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The conormal projection sends the scalar-extended universal differential of `x`
to the universal differential of its image under the presentation map. -/
theorem conormalToDifferentials_unit_d
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ) (x : O₂.obj.obj U) :
    (conormalToDifferentials φ α).val.app U
      (((extendRestrictAdj α).unit.app Ω(φ)).val.app U
        (((relativeDifferential φ).app U).d x)) =
      ((relativeDifferential (φ ≫ α)).app U).d (α.hom.app U x) := by
  have h := congrArg
    (fun k : Ω(φ) ⟶ (restrictionAlong α).obj Ω(φ ≫ α) ↦
      k.val.app U (((relativeDifferential φ).app U).d x))
    (conormalToDifferentials_adj φ α)
  rw [Adjunction.homEquiv_unit] at h
  convert h.trans (RelativeDifferentials.map_d (conormalSquare φ α) U x) using 1 <;> rfl

/-- The conormal projection with a specified composite as its target. The map is descended
directly from the square of ring sheaves, so its section formula needs no dependent transport. -/
noncomputable def conormalToDifferentialsOfComposite
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (ψ : O₁ ⟶ O₃) (h : φ ≫ α = ψ) :
    conormalTensorTerm φ α ⟶ Ω(ψ) :=
  ((extendRestrictAdj α).homEquiv Ω(φ) Ω(ψ)).symm
    (RelativeDifferentials.map (⟨by simpa only [Category.id_comp] using h.symm⟩ :
      CommSq (𝟙 O₁) φ ψ α))

/-- The direct projection to a specified composite agrees with transport of the conormal
projection along that composite equality. -/
theorem conormalToDifferentialsOfComposite_eq
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (ψ : O₁ ⟶ O₃) (h : φ ≫ α = ψ) :
    conormalToDifferentialsOfComposite φ α ψ h =
      conormalToDifferentials φ α ≫ eqToHom (congrArg relativeDifferentials h) := by
  subst ψ
  rw [eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The projection to a specified composite has the usual universal differential formula. -/
theorem conormalToDifferentialsOfComposite_unit_d
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (ψ : O₁ ⟶ O₃) (h : φ ≫ α = ψ)
    (U : Cᵒᵖ) (x : O₂.obj.obj U) :
    (conormalToDifferentialsOfComposite φ α ψ h).val.app U
      (((extendRestrictAdj α).unit.app Ω(φ)).val.app U
        (((relativeDifferential φ).app U).d x)) =
      ((relativeDifferential ψ).app U).d (α.hom.app U x) := by
  subst ψ
  exact conormalToDifferentials_unit_d φ α U x

/-- The two canonical maps in the conormal sequence have zero composite. -/
@[stacks 08TF "complex", stacks 08TS "complex"]
theorem conormal_comp_zero
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    conormalMap φ α ≫ conormalToDifferentials φ α = 0 := sorry

/-- The canonical conormal short complex associated to `O₁ ⟶ O₂ ⟶ O₃`. -/
@[stacks 08TF "conormal short complex", stacks 08TS "conormal short complex"]
noncomputable def conormalSequence
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    ShortComplex (ringedSiteModuleCategory J O₃) :=
  ShortComplex.mk
      (conormalMap φ α)
      (conormalToDifferentials φ α)
      (conormal_comp_zero φ α)

/-- The conormal short complex of a locally surjective ring-sheaf morphism is exact. -/
@[stacks 08TF "exact conormal sequence", stacks 08TS "exact conormal sequence"]
theorem conormalSequence_exact
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) [Sheaf.IsLocallySurjective α] :
    (conormalSequence φ α).Exact := sorry

/-- The final map in the conormal sequence of a locally surjective morphism is epic. -/
@[stacks 08TF "conormal sequence epimorphism", stacks 08TS "conormal sequence epimorphism"]
instance conormalToDifferentials_epi
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) [Sheaf.IsLocallySurjective α] :
    Epi (conormalToDifferentials φ α) := sorry

/-- Explicit-hypothesis form of exactness of the conormal sequence. -/
theorem conormalSequence_exact_of_isLocallySurjective
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (hα : Sheaf.IsLocallySurjective α) :
    (conormalSequence φ α).Exact := sorry

/-- Explicit-hypothesis form of epimorphicity of the final conormal-sequence morphism. -/
theorem conormalToDifferentials_epi_of_isLocallySurjective
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (hα : Sheaf.IsLocallySurjective α) :
    Epi (conormalToDifferentials φ α) := sorry

/-- Sectionwise surjectivity is sufficient for exactness of the conormal sequence. -/
theorem conormalSequence_exact_of_sectionwiseSurjective
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃)
    (hα : ∀ U : Cᵒᵖ, Function.Surjective ((α.hom.app U).hom)) :
    (conormalSequence φ α).Exact := sorry

/-- Sectionwise surjectivity makes the final conormal-sequence morphism epic. -/
theorem conormalToDifferentials_epi_of_sectionwiseSurjective
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃)
    (hα : ∀ U : Cᵒᵖ, Function.Surjective ((α.hom.app U).hom)) :
    Epi (conormalToDifferentials φ α) := sorry

/-- The canonical tensor `1 ⊗ d x` associated to a cotangent generator. -/
@[stacks 08TF "generator tensor", stacks 08TS "generator tensor"]
abbrev conormalGenerator
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ)
    (x : conormalIdeal α U) :
    ((restrictionAlong α).obj (conormalTensorTerm φ α)).val.obj U :=
  conormalGeneratorApply φ α U x

/-- On a cotangent generator, the sectionwise conormal map is `x ↦ 1 ⊗ d x`. -/
@[stacks 08TF "generator formula", stacks 08TS "generator formula"]
theorem sectionConormalMap_toCotangent
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ)
    (x : conormalIdeal α U) :
    sectionConormalMap φ α U ((conormalIdeal α U).toCotangent x) =
      conormalGenerator φ α U x := rfl

/-- The middle-ring conormal map is the sheafification of the sectionwise map. -/
private theorem conormalMapOverSource_adj
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) :
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J O₂).obj)).homEquiv
        (conormalPresheaf α)
        ((restrictionAlong α).obj (conormalTensorTerm φ α))
        (conormalMapOverSource φ α) = conormalPresheafHom φ α :=
  ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf J O₂).obj)).homEquiv _ _).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- On generators, the sheafified and scalar-extended conormal map is still `x ↦ 1 ⊗ d x`. -/
theorem conormalMap_presheafUnit_toCotangent
    (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (U : Cᵒᵖ) (x : conormalIdeal α U) :
    (conormalMap φ α).val.app U
      ((conormalSourcePresheafUnit α).app U ((conormalIdeal α U).toCotangent x)) =
        conormalGenerator φ α U x := by
  let q := (conormalIdeal α U).toCotangent x
  let η := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf J O₂).obj)).unit.app (conormalPresheaf α)
  have h₁ := congrArg
    (fun k : conormalSourceOverSource α ⟶
        (restrictionAlong α).obj (conormalTensorTerm φ α) ↦ k.val.app U (η.app U q))
    (conormalMap_adj φ α)
  rw [Adjunction.homEquiv_unit] at h₁
  have h₂ := congrArg (fun k ↦ k.app U q) (conormalMapOverSource_adj φ α)
  rw [Adjunction.homEquiv_unit] at h₂
  exact (show (conormalMap φ α).val.app U
      ((conormalSourcePresheafUnit α).app U q) =
        (conormalMapOverSource φ α).val.app U (η.app U q) from h₁).trans
    (show (conormalMapOverSource φ α).val.app U (η.app U q) =
      conormalGenerator φ α U x from h₂)

end SheafOfModules.RingedSite


/-! ## The inverse kernel-class map for a split ring-sheaf morphism

The construction uses `b ↦ [b - σ(α(b))]` on the existing conormal owner.
It is independent of a geometric immersion or section.
-/

universe u

namespace SheafOfModules.RingedSite.Conormal

variable {C : Type u} [Category C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O₁ O₂ O₃ : Sheaf J CommRingCat.{u}}
variable (φ : O₁ ⟶ O₂) (α : O₂ ⟶ O₃) (σ : O₃ ⟶ O₂)
variable (hσ : σ ≫ α = 𝟙 O₃)

/-- Remove the component supplied by the ring section, obtaining a kernel element. -/
def splitDifference (U : Cᵒᵖ) (b : O₂.obj.obj U) : conormalIdeal α U :=
  ⟨b - σ.hom.app U (α.hom.app U b), by
    have h := congrArg (fun k : O₃ ⟶ O₃ ↦ k.hom.app U (α.hom.app U b)) hσ
    change α.hom.app U (b - σ.hom.app U (α.hom.app U b)) = 0
    rw [map_sub]
    change α.hom.app U b - _ = 0
    exact sub_eq_zero.mpr h.symm⟩

/-- The actual class of `b - σ(α(b))`, followed by the conormal sheaf unit. -/
def splitValue (U : Cᵒᵖ) (b : O₂.obj.obj U) :
    ((restrictionAlong α).obj (conormalSource α)).val.obj U :=
  (conormalSourcePresheafUnit α).app U
    ((conormalIdeal α U).toCotangent (splitDifference α σ hσ U b))

/-- The kernel-class formula is additive. -/
theorem splitValue_add (U : Cᵒᵖ) (a b : O₂.obj.obj U) :
    splitValue α σ hσ U (a + b) = splitValue α σ hσ U a + splitValue α σ hσ U b := by
  have h : splitDifference α σ hσ U (a + b) =
      splitDifference α σ hσ U a + splitDifference α σ hσ U b := by
    apply Subtype.ext
    dsimp [splitDifference]
    simp only [map_add]
    abel
  dsimp [splitValue]
  rw [h, map_add]
  exact ((conormalSourcePresheafUnit α).app U).hom.map_add _ _

/-- The kernel-class formula satisfies Leibniz modulo the square of the kernel. -/
theorem splitValue_mul (U : Cᵒᵖ) (a b : O₂.obj.obj U) :
    splitValue α σ hσ U (a * b) =
      a • splitValue α σ hσ U b + b • splitValue α σ hσ U a := by
  let I := conormalIdeal α U
  have h : I.toCotangent (splitDifference α σ hσ U (a * b)) =
      a • I.toCotangent (splitDifference α σ hσ U b) +
        b • I.toCotangent (splitDifference α σ hσ U a) := by
    rw [← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
    have heq : ((splitDifference α σ hσ U (a * b) -
        (a • splitDifference α σ hσ U b + b • splitDifference α σ hσ U a) : I) :
          O₂.obj.obj U) =
        -(splitDifference α σ hσ U a : O₂.obj.obj U) *
          (splitDifference α σ hσ U b : O₂.obj.obj U) := by
      dsimp [splitDifference]
      simp only [map_mul]
      ring
    change ((splitDifference α σ hσ U (a * b) -
      (a • splitDifference α σ hσ U b + b • splitDifference α σ hσ U a) : I) :
        O₂.obj.obj U) ∈ I ^ 2
    rw [heq, pow_two]
    exact Ideal.mul_mem_mul (I.neg_mem (splitDifference α σ hσ U a).2)
      (splitDifference α σ hσ U b).2
  dsimp only [splitValue]
  rw [h]
  exact ((conormalSourcePresheafUnit α).app U).hom.map_add _ _ |>.trans
    (congrArg₂ (· + ·)
      (((conormalSourcePresheafUnit α).app U).hom.map_smul _ _)
      (((conormalSourcePresheafUnit α).app U).hom.map_smul _ _))

/-- Kernel classes commute with restriction to another object of the site. -/
theorem splitValue_naturality {U V : Cᵒᵖ} (i : U ⟶ V) (b : O₂.obj.obj U) :
    splitValue α σ hσ V (O₂.obj.map i b) =
      (((restrictionAlong α).obj (conormalSource α)).val.map i)
        (splitValue α σ hσ U b) := by
  have hdiff : splitDifference α σ hσ V (O₂.obj.map i b) =
      ⟨O₂.obj.map i (splitDifference α σ hσ U b),
        conormalIdeal_le_comap α i (splitDifference α σ hσ U b).2⟩ := by
    apply Subtype.ext
    change O₂.obj.map i b - σ.hom.app V (α.hom.app V (O₂.obj.map i b)) =
      O₂.obj.map i (b - σ.hom.app U (α.hom.app U b))
    have hα := CategoryTheory.congr_fun (α.hom.naturality i) b
    have hσ' := CategoryTheory.congr_fun (σ.hom.naturality i) (α.hom.app U b)
    change α.hom.app V (O₂.obj.map i b) = O₃.obj.map i (α.hom.app U b) at hα
    change σ.hom.app V (O₃.obj.map i (α.hom.app U b)) =
      O₂.obj.map i (σ.hom.app U (α.hom.app U b)) at hσ'
    rw [map_sub, hα, hσ']
  dsimp only [splitValue]
  rw [hdiff, ← conormalRestriction_toCotangent α i]
  exact PresheafOfModules.naturality_apply (conormalSourcePresheafUnit α) i _

/-- The kernel-class formula vanishes on the relative base ring. -/
theorem splitValue_base (hφ : φ ≫ α ≫ σ = φ) (U : Cᵒᵖ) (a : O₁.obj.obj U) :
    splitValue α σ hσ U (φ.hom.app U a) = 0 := by
  have hφa := congrArg (fun k : O₁ ⟶ O₂ ↦ k.hom.app U a) hφ
  have h : splitDifference α σ hσ U (φ.hom.app U a) = 0 := by
    apply Subtype.ext
    change φ.hom.app U a - σ.hom.app U (α.hom.app U (φ.hom.app U a)) = 0
    exact sub_eq_zero.mpr hφa.symm
  dsimp [splitValue]
  rw [h, map_zero]
  exact ((conormalSourcePresheafUnit α).app U).hom.map_zero

/-- The split kernel-class derivation, with no choice of representatives. -/
def splitDerivation (hφ : φ ≫ α ≫ σ = φ) :
    SheafOfModules.RelativeDerivation φ ((restrictionAlong α).obj (conormalSource α)) where
  d := AddMonoidHom.mk' (splitValue α σ hσ _) (splitValue_add α σ hσ _)
  d_mul := splitValue_mul α σ hσ _
  d_map := splitValue_naturality α σ hσ
  d_app := splitValue_base φ α σ hσ hφ _

/-- Descend the kernel-class derivation and extend scalars using the canonical owners. -/
def splitInverse (hφ : φ ≫ α ≫ σ = φ) : conormalTensorTerm φ α ⟶ conormalSource α :=
  ((extendRestrictAdj α).homEquiv _ _).symm
    (relativeDifferentialDesc φ (splitDerivation φ α σ hσ hφ))

/-- Under scalar-extension adjunction the inverse is exactly the kernel-class derivation. -/
theorem splitInverse_adj (hφ : φ ≫ α ≫ σ = φ) :
    (extendRestrictAdj α).homEquiv _ _ (splitInverse φ α σ hσ hφ) =
      relativeDifferentialDesc φ (splitDerivation φ α σ hσ hφ) :=
  ((extendRestrictAdj α).homEquiv _ _).apply_symm_apply _

end SheafOfModules.RingedSite.Conormal
