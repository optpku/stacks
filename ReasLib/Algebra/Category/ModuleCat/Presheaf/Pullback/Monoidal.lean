module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.Final.Type
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Pushforward
public import ReasLib.CategoryTheory.Iso.Explicit
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback for presheaves of modules

Restriction of scalars is lax monoidal, so its left adjoint carries a canonical oplax
comparison. Representable flatness makes the unit and tensor comparisons invertible. The
forward comparison morphisms and the constructions from explicit invertibility certificates
are both named here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.OplaxMonoidal

noncomputable section

universe u uC vC uD vD

namespace PresheafOfModules.Pullback

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable (F : C ⥤ D)
variable {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
variable (b : O ⟶ F.op ⋙ O')

/-- The underlying morphism of ring presheaves used by module pullback. -/
@[stacks 03EL "underlying ring presheaf map"]
abbrev ringMap : ringPresheaf O ⟶ F.op ⋙ ringPresheaf O' :=
  PresheafOfModules.Pushforward.ringMap F b

variable [(PresheafOfModules.pushforward.{u} (ringMap F b)).IsRightAdjoint]

/-- Pullback of module presheaves carries the oplax structure transported across its
pullback-pushforward adjunction. -/
@[stacks 03EL "module-presheaf pullback oplax structure", implicit_reducible]
noncomputable instance pullbackOplaxMonoidal :
    (PresheafOfModules.pullback.{u} (ringMap F b)).OplaxMonoidal :=
  (PresheafOfModules.pullbackPushforwardAdjunction.{u}
    (ringMap F b)).leftAdjointOplaxMonoidal

/-- The canonical unit comparison for pullback of module presheaves. -/
@[stacks 03EL "module-presheaf pullback unit comparison"]
noncomputable abbrev unitComparison :
    (PresheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (PresheafOfModules.{u} (ringPresheaf O))) ⟶
      𝟙_ (PresheafOfModules.{u} (ringPresheaf O')) :=
  η (PresheafOfModules.pullback.{u} (ringMap F b))

/-- The pullback unit comparison is the adjunction transpose of the pushforward unit
comparison. -/
@[stacks 03EL "module-presheaf pullback unit comparison transpose"]
theorem unitComparison_eq :
    unitComparison F b =
      ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (ringMap F b)).homEquiv _ _).symm
        (PresheafOfModules.Pushforward.unitComparison F b) := rfl

/-- The canonical tensor comparison for pullback of module presheaves. -/
@[stacks 03EL "module-presheaf pullback tensor comparison"]
noncomputable abbrev tensorComparison
    (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    (PresheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ⟶
      ((PresheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (PresheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  δ (PresheafOfModules.pullback.{u} (ringMap F b)) M N

/-- The pullback tensor comparison is the adjunction transpose of the tensor of the two
adjunction units followed by the pushforward tensor comparison. -/
@[stacks 03EL "module-presheaf pullback tensor comparison transpose"]
theorem tensorComparison_eq
    (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    tensorComparison F b M N =
      ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (ringMap F b)).homEquiv _ _).symm
        (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
            (ringMap F b)).unit.app M ⊗ₘ
          (PresheafOfModules.pullbackPushforwardAdjunction.{u}
            (ringMap F b)).unit.app N) ≫
          PresheafOfModules.Pushforward.tensorComparison F b
            ((PresheafOfModules.pullback.{u} (ringMap F b)).obj M)
            ((PresheafOfModules.pullback.{u} (ringMap F b)).obj N)) := rfl

/-- Upgrade the unit comparison to an isomorphism from an explicit invertibility certificate. -/
@[stacks 03EL "module-presheaf pullback unit comparison isomorphism"]
noncomputable def unitIsoOf (hη : IsIso (unitComparison F b)) :
    (PresheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (PresheafOfModules.{u} (ringPresheaf O))) ≅
      𝟙_ (PresheafOfModules.{u} (ringPresheaf O')) :=
  hη.toIso

/-- The forward map of `unitIsoOf` is the original unit comparison. -/
@[simp, stacks 03EL "explicit unit isomorphism forward map"]
theorem unitIsoOf_hom (hη : IsIso (unitComparison F b)) :
    (unitIsoOf F b hη).hom = unitComparison F b := rfl

/-- Upgrade a tensor comparison to an isomorphism from an explicit invertibility certificate. -/
@[stacks 03EL "module-presheaf pullback tensor comparison isomorphism"]
noncomputable def tensorIsoOf
    (M N : PresheafOfModules.{u} (ringPresheaf O))
    (hδ : IsIso (tensorComparison F b M N)) :
    (PresheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ≅
      ((PresheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (PresheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  hδ.toIso

/-- The forward map of `tensorIsoOf` is the original tensor comparison. -/
@[simp, stacks 03EL "explicit tensor isomorphism forward map"]
theorem tensorIsoOf_hom
    (M N : PresheafOfModules.{u} (ringPresheaf O))
    (hδ : IsIso (tensorComparison F b M N)) :
    (tensorIsoOf F b M N hδ).hom = tensorComparison F b M N := rfl

/-- Build the strong-monoidal core from explicit unit and tensor invertibility certificates. -/
@[stacks 03EL "explicit monoidal core for module-presheaf pullback"]
noncomputable def pullbackCoreMonoidalOf
    (hη : IsIso (unitComparison F b))
    (hδ : ∀ M N : PresheafOfModules.{u} (ringPresheaf O),
      IsIso (tensorComparison F b M N)) :
    (PresheafOfModules.pullback.{u} (ringMap F b)).CoreMonoidal :=
  -- Local instance justification (noncanonical choice): the explicit supplied unit certificate is consumed by the core constructor.
  letI : IsIso (unitComparison F b) := hη
  -- Local instance justification (noncanonical choice): the explicit supplied tensor certificates are consumed by the core constructor.
  letI : ∀ M N : PresheafOfModules.{u} (ringPresheaf O),
      IsIso (tensorComparison F b M N) := hδ
  Functor.CoreMonoidal.ofOplaxMonoidal _

/-- The class-shaped strong-monoidal view of `pullbackCoreMonoidalOf`. -/
@[stacks 03EL "explicit monoidal structure for module-presheaf pullback", implicit_reducible]
noncomputable def pullbackMonoidalOf
    (hη : IsIso (unitComparison F b))
    (hδ : ∀ M N : PresheafOfModules.{u} (ringPresheaf O),
      IsIso (tensorComparison F b M N)) :
    (PresheafOfModules.pullback.{u} (ringMap F b)).Monoidal :=
  (pullbackCoreMonoidalOf F b hη hδ).toMonoidal

set_option backward.isDefEq.respectTransparency false in
/-- The unit comparison for representably flat pullback of module presheaves is invertible. -/
@[stacks 03EL "module-presheaf pullback unit comparison invertibility"]
instance pullbackUnitComparison_isIso [RepresentablyFlat F] :
    IsIso (unitComparison F b) := by
  letI : F.Final := final_of_representablyFlat F
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      (ringMap F b)).homEquiv _ _).bijective.of_comp_iff',
    ← (unitHomEquiv _).bijective.of_comp_iff']
  convert! (Functor.bijective_sectionsPrecomp F.op
    (M.presheaf ⋙ forget _)).comp (unitHomEquiv M).bijective using 1
  ext g U
  change (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      (ringMap F b)).homEquiv _ _)
      (unitComparison F b ≫ g)).app U (1 : O.obj U) = _
  rw [Adjunction.homEquiv_naturality_right, unitComparison_eq,
    Equiv.apply_symm_apply]
  change g.app (F.op.obj U)
      ((PresheafOfModules.Pushforward.unitComparison F b).app U (1 : O.obj U)) = _
  have h : (PresheafOfModules.Pushforward.unitComparison F b).app U (1 : O.obj U) =
      (1 : O'.obj (F.op.obj U)) := by
    change Functor.LaxMonoidal.ε
      (ModuleCat.restrictScalars (b.app U).hom) (1 : O.obj U) =
        (1 : O'.obj (F.op.obj U))
    simp
  erw [h]
  rfl

/-- The tensor comparison for representably flat pullback of module presheaves is invertible. -/
@[stacks 03EL "module-presheaf pullback tensor comparison invertibility"]
instance pullbackTensorComparison_isIso [RepresentablyFlat F]
    (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    IsIso (tensorComparison F b M N) := sorry

variable [RepresentablyFlat F]

/-- Representably flat pullback of module presheaves is strong monoidal. -/
@[stacks 03EL "representably flat module-presheaf pullback", implicit_reducible]
noncomputable instance pullbackMonoidal :
    (PresheafOfModules.pullback.{u} (ringMap F b)).Monoidal :=
  pullbackMonoidalOf F b (pullbackUnitComparison_isIso F b)
    (fun M N ↦ pullbackTensorComparison_isIso F b M N)

/-- The unit isomorphism for representably flat pullback of module presheaves. -/
@[stacks 03EL "module-presheaf pullback unit isomorphism"]
noncomputable abbrev unitIso :
    (PresheafOfModules.pullback.{u} (ringMap F b)).obj
        (𝟙_ (PresheafOfModules.{u} (ringPresheaf O))) ≅
      𝟙_ (PresheafOfModules.{u} (ringPresheaf O')) :=
  unitIsoOf F b (pullbackUnitComparison_isIso F b)

/-- The tensor isomorphism for representably flat pullback of module presheaves. -/
@[stacks 03EL "module-presheaf pullback-tensor comparison"]
noncomputable abbrev tensorIso
    (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    (PresheafOfModules.pullback.{u} (ringMap F b)).obj (M ⊗ N) ≅
      ((PresheafOfModules.pullback.{u} (ringMap F b)).obj M ⊗
        (PresheafOfModules.pullback.{u} (ringMap F b)).obj N) :=
  tensorIsoOf F b M N (pullbackTensorComparison_isIso F b M N)

end PresheafOfModules.Pullback

namespace PresheafOfModules.Pullback

open Opposite
open scoped ChangeOfRings TensorProduct
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O')
  [(PresheafOfModules.pushforward.{u} (ringMap F b)).IsRightAdjoint]

/-- The original comparison, before restriction to a neighbourhood, satisfies
its defining adjunction-unit equation. -/
theorem tensorComparison_unit (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    (PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N) ≫
        (PresheafOfModules.pushforward (ringMap F b)).map (tensorComparison F b M N) =
      ((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M ⊗ₘ
        (PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app N) ≫
      PresheafOfModules.Pushforward.tensorComparison F b
        ((PresheafOfModules.pullback (ringMap F b)).obj M)
        ((PresheafOfModules.pullback (ringMap F b)).obj N) := by
  erw [← Adjunction.homEquiv_unit, tensorComparison_eq]
  exact ((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).homEquiv _ _).apply_symm_apply _

/-- Computation of the prescribed comparison on the restricted unit generators.
This refers to `tensorComparison` itself, without choosing an isomorphism. -/
theorem tensorComparison_unitGenerator
    (M N : PresheafOfModules.{u} (ringPresheaf O)) (U : Dᵒᵖ)
    (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)) :
    (tensorComparison F b M N).app U
      (Pointwise.sectionMap F b U
        ((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N)) i
        (m ⊗ₜ[O.obj (op i.unop.right)] n)) =
      (Pointwise.sectionMap F b U
        ((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M) i m) ⊗ₜ[O'.obj U]
      (Pointwise.sectionMap F b U
        ((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app N) i n) := by
  have h := congrArg (fun k => k.app (op i.unop.right) (m ⊗ₜ[O.obj (op i.unop.right)] n))
    (tensorComparison_unit F b M N)
  change (tensorComparison F b M N).app U
    (((PresheafOfModules.pullback (ringMap F b)).obj (M ⊗ N)).map i.unop.hom.op
      (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N)).app _
        (m ⊗ₜ n))) = _
  rw [PresheafOfModules.naturality_apply]
  change (((PresheafOfModules.pullback (ringMap F b)).obj M) ⊗
    ((PresheafOfModules.pullback (ringMap F b)).obj N)).map i.unop.hom.op
    ((tensorComparison F b M N).app _
      (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N)).app _
        (m ⊗ₜ n))) = _
  change (tensorComparison F b M N).app _
      (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N)).app _
        (m ⊗ₜ n)) = _ at h
  erw [h]
  change (((PresheafOfModules.pullback (ringMap F b)).obj M) ⊗
      ((PresheafOfModules.pullback (ringMap F b)).obj N)).map i.unop.hom.op
    (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (b.app (op i.unop.right)).hom)
      (((PresheafOfModules.pullback (ringMap F b)).obj M).obj (op (F.obj i.unop.right)))
      (((PresheafOfModules.pullback (ringMap F b)).obj N).obj (op (F.obj i.unop.right)))
      ((((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app M).app
          (op i.unop.right) m) ⊗ₜ[O.obj (op i.unop.right)]
        (((PresheafOfModules.pullbackPushforwardAdjunction (ringMap F b)).unit.app N).app
          (op i.unop.right) n))) = _
  erw [ModuleCat.restrictScalars_μ_tmul]
  erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
  rfl

end PresheafOfModules.Pullback

namespace PresheafOfModules.Pullback

open Opposite
open CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O')
  [(PresheafOfModules.pushforward.{u} (ringMap F b)).IsRightAdjoint]

/-- At each neighbourhood the prescribed tensor comparison is the scalar-extension
comparison followed by the two actual pullback-unit cocones. -/
theorem stageDesc_tensorComparison
    (M N : PresheafOfModules.{u} (ringPresheaf O)) (U : Dᵒᵖ)
    (i : (StructuredArrow U.unop F)ᵒᵖ) :
    Pointwise.stageDesc F b U
        ((pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N)) i ≫
        (tensorComparison F b M N).app U =
      (Pointwise.stageTensorIso F b U M N i).hom ≫
        (Pointwise.stageDesc F b U ((pullbackPushforwardAdjunction (ringMap F b)).unit.app M) i ⊗ₘ
          Pointwise.stageDesc F b U ((pullbackPushforwardAdjunction (ringMap F b)).unit.app N) i) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (Pointwise.coefficient F b U i).hom).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change (tensorComparison F b M N).app U
      (Pointwise.stageDesc F b U
        ((pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N)) i
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (Pointwise.coefficient F b U i).hom]
          (m ⊗ₜ n))) =
    (Pointwise.stageDesc F b U ((pullbackPushforwardAdjunction (ringMap F b)).unit.app M) i ⊗ₘ
      Pointwise.stageDesc F b U ((pullbackPushforwardAdjunction (ringMap F b)).unit.app N) i)
      ((Pointwise.stageTensorIso F b U M N i).hom
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (Pointwise.coefficient F b U i).hom]
          (m ⊗ₜ n)))
  rw (config := { transparency := .all }) [Pointwise.stageDesc_one_tmul,
    tensorComparison_unitGenerator F b M N U i m n]
  erw [Pointwise.stageTensorIso_hom_one_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul,
    Pointwise.stageDesc_one_tmul, Pointwise.stageDesc_one_tmul]
  rfl

/-- The canonical comparison covers every tensor of actual pullback sections.
Generation by units and common refinement suffice; no bound on target homs is used. -/
theorem tensorComparison_app_surjective [RepresentablyFlat F]
    (M N : PresheafOfModules.{u} (ringPresheaf O)) (U : Dᵒᵖ) :
    Function.Surjective ((tensorComparison F b M N).app U) := by
  let d : ((PresheafOfModules.pullback (ringMap F b)).obj (M ⊗ N)).obj U →ₗ[O'.obj U]
      (((PresheafOfModules.pullback (ringMap F b)).obj M).obj U) ⊗[O'.obj U]
        (((PresheafOfModules.pullback (ringMap F b)).obj N).obj U) :=
    ((tensorComparison F b M N).app U).hom
  change Function.Surjective d
  rw [← LinearMap.range_eq_top]
  apply top_unique
  intro t ht
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact _root_.Submodule.zero_mem _
  | add x y hx hy => exact _root_.Submodule.add_mem _ hx hy
  | tmul x y =>
    have hx : x ∈ _root_.Submodule.span (O'.obj U) (Pointwise.unitGenerators F b U M) := by
      rw [Pointwise.unitGenerators_span]
      trivial
    induction hx using _root_.Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, m, rfl⟩ := hx
      have hy : y ∈ _root_.Submodule.span (O'.obj U) (Pointwise.unitGenerators F b U N) := by
        rw [Pointwise.unitGenerators_span]
        trivial
      induction hy using _root_.Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, n, rfl⟩ := hy
        obtain ⟨k, a, c, _⟩ := IsFilteredOrEmpty.cocone_objs i j
        rw [← Pointwise.sectionMap_unit_refinement F b U M a m,
          ← Pointwise.sectionMap_unit_refinement F b U N c n]
        exact ⟨Pointwise.sectionMap F b U
            ((pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N)) k
            ((M.map a.unop.right.op m) ⊗ₜ[O.obj (op k.unop.right)] (N.map c.unop.right.op n)),
          tensorComparison_unitGenerator F b M N U k _ _⟩
      | zero =>
        rw [TensorProduct.tmul_zero]
        exact _root_.Submodule.zero_mem _
      | add x y hx hy h₁ h₂ =>
        rw [TensorProduct.tmul_add]
        exact _root_.Submodule.add_mem _ h₁ h₂
      | smul a x hx h =>
        rw [TensorProduct.tmul_smul]
        exact _root_.Submodule.smul_mem _ a h
    | zero =>
      rw [TensorProduct.zero_tmul]
      exact _root_.Submodule.zero_mem _
    | add x y hx hy h₁ h₂ =>
      rw [TensorProduct.add_tmul]
      exact _root_.Submodule.add_mem _ h₁ h₂
    | smul a x hx h =>
      rw [← TensorProduct.smul_tmul']
      exact _root_.Submodule.smul_mem _ a h

/-- On a locally small target, the specified comparison is the unique map between
the two explicit colimit cocones. No inverse is chosen from an unproved certificate. -/
theorem tensorComparison_app_isIso_of_locallySmall
    [LocallySmall.{u} D] [RepresentablyFlat F]
    (M N : PresheafOfModules.{u} (ringPresheaf O)) (U : Dᵒᵖ) :
    IsIso ((tensorComparison F b M N).app U) := by
  let cM := Pointwise.coconeOfHom F b U
    ((pullbackPushforwardAdjunction (ringMap F b)).unit.app M)
  let cN := Pointwise.coconeOfHom F b U
    ((pullbackPushforwardAdjunction (ringMap F b)).unit.app N)
  let cMN := Pointwise.coconeOfHom F b U
    ((pullbackPushforwardAdjunction (ringMap F b)).unit.app (M ⊗ N))
  let hM : IsColimit cM := Pointwise.pullbackCoconeIsColimit U F b M
  let hN : IsColimit cN := Pointwise.pullbackCoconeIsColimit U F b N
  let hMN : IsColimit cMN := Pointwise.pullbackCoconeIsColimit U F b (M ⊗ N)
  letI : IsSifted (StructuredArrow U.unop F)ᵒᵖ := IsFiltered.isSifted (C := _)
  let e : Pointwise.diagram F b U (M ⊗ N) ≅
      Pointwise.diagram F b U M ⊗ Pointwise.diagram F b U N :=
    NatIso.ofComponents (Pointwise.stageTensorIso F b U M N)
      (fun a ↦ Pointwise.stageTensorIso_naturality F b U M N a)
  let c := (Cocone.precompose e.hom).obj (cM.tensor cN)
  let hc : IsColimit c := (IsColimit.precomposeHomEquiv e (cM.tensor cN)).symm (hM.tensor hN)
  let q := hMN.coconePointUniqueUpToIso hc
  have hq : q.hom = (tensorComparison F b M N).app U := by
    apply hMN.hom_ext
    intro i
    exact (hMN.comp_coconePointUniqueUpToIso_hom hc i).trans
      (stageDesc_tensorComparison F b M N U i).symm
  rw [← hq]
  exact q.isIso_hom

/-- The specified comparison is invertible when target homs fit the section universe.
The statement is separate from the protected unrestricted certificate. -/
theorem tensorComparison_isIso_of_locallySmall
    [LocallySmall.{u} D] [RepresentablyFlat F]
    (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    IsIso (tensorComparison F b M N) := by
  letI : ∀ U, IsIso ((tensorComparison F b M N).app U) :=
    tensorComparison_app_isIso_of_locallySmall F b M N
  let e : (PresheafOfModules.pullback (ringMap F b)).obj (M ⊗ N) ≅
      (PresheafOfModules.pullback (ringMap F b)).obj M ⊗
        (PresheafOfModules.pullback (ringMap F b)).obj N :=
    PresheafOfModules.isoMk (fun U ↦ asIso ((tensorComparison F b M N).app U))
      (fun {_ _} a ↦ (tensorComparison F b M N).naturality a)
  have he : e.hom = tensorComparison F b M N := by
    ext U
    rfl
  rw [← he]
  exact e.isIso_hom

/-- The existing tensor-isomorphism owner, supplied with the fully proved
pointwise certificate rather than the unrestricted deferred certificate. -/
noncomputable def tensorIsoOfLocallySmall
    [LocallySmall.{u} D] [RepresentablyFlat F]
    (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    (PresheafOfModules.pullback (ringMap F b)).obj (M ⊗ N) ≅
      (PresheafOfModules.pullback (ringMap F b)).obj M ⊗
        (PresheafOfModules.pullback (ringMap F b)).obj N :=
  tensorIsoOf F b M N (tensorComparison_isIso_of_locallySmall F b M N)

/-- The proved comparison has the prescribed forward map. -/
@[simp]
theorem tensorIsoOfLocallySmall_hom
    [LocallySmall.{u} D] [RepresentablyFlat F]
    (M N : PresheafOfModules.{u} (ringPresheaf O)) :
    (tensorIsoOfLocallySmall F b M N).hom = tensorComparison F b M N := rfl

/-- The existing core constructor with both invertibility certificates fully proved.
This is a value, so geometric callers can supply the canonical core explicitly. -/
noncomputable def pullbackCoreMonoidalOfLocallySmall
    [LocallySmall.{u} D] [RepresentablyFlat F] :
    (PresheafOfModules.pullback (ringMap F b)).CoreMonoidal :=
  pullbackCoreMonoidalOf F b (pullbackUnitComparison_isIso F b)
    (fun M N ↦ tensorComparison_isIso_of_locallySmall F b M N)

end PresheafOfModules.Pullback
