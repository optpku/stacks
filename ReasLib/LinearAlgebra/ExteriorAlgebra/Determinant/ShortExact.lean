module

public import ReasLib.Algebra.Category.ModuleCat.Determinant.Exact
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Map
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Prod
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import ReasLib.Algebra.Category.ModuleCat.Determinant.Prod
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Determinant lines of short exact rows

This leaf owns the determinant comparison attached to a short exact row of finite projective
modules.  The bundled short-complex API is the canonical owner; the presentation API below is a
thin bridge for ordinary linear maps.

@stack 0FJB
-/

noncomputable section

universe u v w x

open CategoryTheory
open scoped Module.Determinant TensorProduct

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R]
variable {S : ShortComplex (ModuleCat R)}
variable [Module.Finite R S.X₁] [Module.Projective R S.X₁]
variable [Module.Finite R S.X₂] [Module.Projective R S.X₂]
variable [Module.Finite R S.X₃] [Module.Projective R S.X₃]

/-- Lemma 15.119.2: the determinant comparison of a finite-projective short exact row is uniquely
characterized by the exterior-algebra wedge formula. -/
@[stacks 0FJB "Lemma 15.119.2: determinant comparison of a short exact row"]
theorem existsUnique_determinantTensorIso (hS : S.ShortExact) :
    ∃! γ : (det[R](S.X₁) ⊗[R] det[R](S.X₃)) ≃ₗ[R] det[R](S.X₂),
      ∀ (x₁ : det[R](S.X₁)) (x₃ : det[R](S.X₃)) (y₃ : ExteriorAlgebra R S.X₂)
        (hy₃ : ExteriorAlgebra.map S.g.hom y₃ = (x₃ : ExteriorAlgebra R S.X₃)),
          (γ (x₁ ⊗ₜ[R] x₃) : ExteriorAlgebra R S.X₂) =
            ExteriorAlgebra.map S.f.hom (x₁ : ExteriorAlgebra R S.X₁) * y₃ := by
  let γ := Module.Determinant.prodIso R S.X₁ S.X₃ ≪≫ₗ
    Module.Determinant.mapIso hS.splittingOfProjective.prodIso.toLinearEquiv
  have hγ : ∀ (x₁ : det[R](S.X₁)) (x₃ : det[R](S.X₃)) (y : ExteriorAlgebra R S.X₂),
      ExteriorAlgebra.map S.g.hom y = (x₃ : ExteriorAlgebra R S.X₃) →
        (γ (x₁ ⊗ₜ[R] x₃) : ExteriorAlgebra R S.X₂) =
          ExteriorAlgebra.map S.f.hom (x₁ : ExteriorAlgebra R S.X₁) * y := by
    intro x₁ x₃ y hy
    exact ModuleCat.Determinant.ι_exactHom_tmul_of_lift R hS x₁ x₃ y hy
  refine ⟨γ, hγ, ?_⟩
  intro δ hδ
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x₁ x₃ =>
      apply Subtype.ext
      let y := ExteriorAlgebra.map hS.splittingOfProjective.s.hom
        (x₃ : ExteriorAlgebra R S.X₃)
      have hy : ExteriorAlgebra.map S.g.hom y = (x₃ : ExteriorAlgebra R S.X₃) := by
        have hg : S.g.hom.comp hS.splittingOfProjective.s.hom = LinearMap.id :=
          congrArg ModuleCat.Hom.hom hS.splittingOfProjective.s_g
        change ExteriorAlgebra.map S.g.hom
          (ExteriorAlgebra.map hS.splittingOfProjective.s.hom _) = _
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hg,
          ExteriorAlgebra.map_id, AlgHom.id_apply]
      exact (hδ x₁ x₃ y hy).trans (hγ x₁ x₃ y hy).symm

/-- The canonical determinant comparison, selected by its unique wedge-and-arbitrary-lift
characterization.  The data definition does not select a splitting. -/
@[stacks 0FJB "canonical determinant comparison of a short exact row"]
noncomputable def determinantTensorIso (hS : S.ShortExact) :
    (det[R](S.X₁) ⊗[R] det[R](S.X₃)) ≃ₗ[R] det[R](S.X₂) :=
  (existsUnique_determinantTensorIso hS).exists.choose

/-- The determinant comparison map satisfies its defining wedge formula. -/
@[stacks 0FJB "determinant comparison wedge formula"]
theorem determinantTensorIso_spec (hS : S.ShortExact)
    (x₁ : det[R](S.X₁)) (x₃ : det[R](S.X₃)) (y₃ : ExteriorAlgebra R S.X₂)
    (hy₃ : ExteriorAlgebra.map S.g.hom y₃ = (x₃ : ExteriorAlgebra R S.X₃)) :
    (hS.determinantTensorIso (x₁ ⊗ₜ[R] x₃) : ExteriorAlgebra R S.X₂) =
      ExteriorAlgebra.map S.f.hom (x₁ : ExteriorAlgebra R S.X₁) * y₃ := by
  exact (existsUnique_determinantTensorIso hS).exists.choose_spec x₁ x₃ y₃ hy₃

/-- The forward map of the determinant comparison is the bundled exact morphism. -/
theorem determinantTensorIso_toLinearMap (hS : S.ShortExact) :
    hS.determinantTensorIso.toLinearMap = (ModuleCat.Determinant.exactHom R hS).hom := by
  apply TensorProduct.ext'
  intro x₁ x₃
  apply Subtype.ext
  let s := hS.splittingOfProjective
  have hy : ExteriorAlgebra.map S.g.hom
      (ExteriorAlgebra.map s.s.hom (x₃ : ExteriorAlgebra R S.X₃)) = x₃ := by
    have hg : S.g.hom.comp s.s.hom = LinearMap.id := congrArg ModuleCat.Hom.hom s.s_g
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hg,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  exact (hS.determinantTensorIso_spec x₁ x₃ _ hy).trans
    (ModuleCat.Determinant.ι_exactHom_tmul_of_lift R hS x₁ x₃ _ hy).symm

/-- Every splitting computes the same determinant equivalence, including its inverse. -/
theorem determinantTensorIso_eq_of_splitting (hS : S.ShortExact) (s : S.Splitting) :
    hS.determinantTensorIso = Module.Determinant.prodIso R S.X₁ S.X₃ ≪≫ₗ
      Module.Determinant.mapIso s.prodIso.toLinearEquiv := by
  apply LinearEquiv.toLinearMap_injective
  change hS.determinantTensorIso.toLinearMap = (ModuleCat.Determinant.splitHom R s).hom
  rw [determinantTensorIso_toLinearMap]
  exact congrArg ModuleCat.Hom.hom (ModuleCat.Determinant.exactHom_eq_splitHom R hS s)

/-- Lemma 15.119.3: pointwise naturality of the determinant comparison under an isomorphism of
short exact rows. The component type ascriptions keep the three projected module structures
definitionally aligned with the target row. -/
@[stacks 0FJC "pointwise naturality of determinant comparison"]
theorem determinantTensorIso_naturality_apply {T : ShortComplex (ModuleCat R)}
    [Module.Finite R T.X₁] [Module.Projective R T.X₁]
    [Module.Finite R T.X₂] [Module.Projective R T.X₂]
    [Module.Finite R T.X₃] [Module.Projective R T.X₃]
    (hS : S.ShortExact) (e : S ≅ T)
    (x₁ : det[R](S.X₁)) (x₃ : det[R](S.X₃)) :
    Module.Determinant.mapIso
        ((π₂.mapIso e).toLinearEquiv : S.X₂ ≃ₗ[R] T.X₂)
      (hS.determinantTensorIso (x₁ ⊗ₜ[R] x₃)) =
      (shortExact_of_iso e hS).determinantTensorIso
        (TensorProduct.congr
          (Module.Determinant.mapIso
            ((π₁.mapIso e).toLinearEquiv : S.X₁ ≃ₗ[R] T.X₁))
          (Module.Determinant.mapIso
            ((π₃.mapIso e).toLinearEquiv : S.X₃ ≃ₗ[R] T.X₃))
          (x₁ ⊗ₜ[R] x₃)) := by
  let e₁ : S.X₁ ≃ₗ[R] T.X₁ := (π₁.mapIso e).toLinearEquiv
  let e₂ : S.X₂ ≃ₗ[R] T.X₂ := (π₂.mapIso e).toLinearEquiv
  let e₃ : S.X₃ ≃ₗ[R] T.X₃ := (π₃.mapIso e).toLinearEquiv
  have hf : T.f.hom.comp e₁.toLinearMap = e₂.toLinearMap.comp S.f.hom :=
    congrArg ModuleCat.Hom.hom e.hom.comm₁₂
  have hg : T.g.hom.comp e₂.toLinearMap = e₃.toLinearMap.comp S.g.hom :=
    congrArg ModuleCat.Hom.hom e.hom.comm₂₃
  let s := hS.splittingOfProjective
  let y := ExteriorAlgebra.map s.s.hom (x₃ : ExteriorAlgebra R S.X₃)
  have hy : ExteriorAlgebra.map S.g.hom y = (x₃ : ExteriorAlgebra R S.X₃) := by
    have hs : S.g.hom.comp s.s.hom = LinearMap.id := congrArg ModuleCat.Hom.hom s.s_g
    change ExteriorAlgebra.map S.g.hom (ExteriorAlgebra.map s.s.hom _) = _
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hs,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hyT : ExteriorAlgebra.map T.g.hom (ExteriorAlgebra.map e₂.toLinearMap y) =
      (Module.Determinant.mapIso e₃ x₃ : ExteriorAlgebra R T.X₃) := by
    change _ = ExteriorAlgebra.map e₃.toLinearMap (x₃ : ExteriorAlgebra R S.X₃)
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hg,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hy]
  apply Subtype.ext
  change ExteriorAlgebra.map e₂.toLinearMap
      (hS.determinantTensorIso (x₁ ⊗ₜ[R] x₃) : ExteriorAlgebra R S.X₂) = _
  rw [hS.determinantTensorIso_spec x₁ x₃ y hy, map_mul]
  rw [TensorProduct.congr_tmul]
  change _ = ((shortExact_of_iso e hS).determinantTensorIso
    (Module.Determinant.mapIso e₁ x₁ ⊗ₜ[R] Module.Determinant.mapIso e₃ x₃) :
      ExteriorAlgebra R T.X₂)
  rw [(shortExact_of_iso e hS).determinantTensorIso_spec _ _ _ hyT]
  change _ = ExteriorAlgebra.map T.f.hom
    (ExteriorAlgebra.map e₁.toLinearMap (x₁ : ExteriorAlgebra R S.X₁)) * _
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← hf,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

end CategoryTheory.ShortComplex.ShortExact

namespace Module.Determinant

variable {R : Type u} [CommRing R]
variable {M' : Type v} [AddCommGroup M'] [Module R M']
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {M'' : Type x} [AddCommGroup M''] [Module R M'']

/-- The universe-lifted maps attached to an exact pair still compose to zero.  This Prop-valued
law keeps the proof obligation separate from the concrete short-complex data. -/
@[stacks 0FJB "zero composite for the universe-lifted exact pair"]
theorem shortComplexOfExact_zero
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hexact : Function.Exact f g) :
    (((ULift.moduleEquiv : ULift.{max v (max w x), x} M'' ≃ₗ[R] M'').symm.toLinearMap :
          M'' →ₗ[R] ULift.{max v (max w x), x} M'').comp
        (g.comp ((ULift.moduleEquiv : ULift.{max v (max w x), w} M ≃ₗ[R] M).toLinearMap :
          ULift.{max v (max w x), w} M →ₗ[R] M))).comp
      (((ULift.moduleEquiv : ULift.{max v (max w x), w} M ≃ₗ[R] M).symm.toLinearMap :
          M →ₗ[R] ULift.{max v (max w x), w} M).comp
        (f.comp ((ULift.moduleEquiv : ULift.{max v (max w x), v} M' ≃ₗ[R] M').toLinearMap :
          ULift.{max v (max w x), v} M' →ₗ[R] M'))) = 0 := by
  apply LinearMap.ext
  intro x
  apply ULift.ext
  exact hexact.apply_apply_eq_zero x.down
-- Proof strategy: reassociate the composite, cancel each adjacent `ULift.moduleEquiv` inverse
-- pair, and use `hexact.map_eq_zero` for `g.comp f`.

/-- The common-universe short complex attached to an exact pair of linear maps. -/
@[stacks 0FJB "common-universe short complex of an exact pair"]
noncomputable abbrev shortComplexOfExact
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hexact : Function.Exact f g) :
    ShortComplex (ModuleCat.{max v (max w x)} R) :=
  ShortComplex.moduleCatMk
    ((((ULift.moduleEquiv : ULift.{max v (max w x), w} M ≃ₗ[R] M).symm.toLinearMap :
        M →ₗ[R] ULift.{max v (max w x), w} M).comp
      (f.comp ((ULift.moduleEquiv : ULift.{max v (max w x), v} M' ≃ₗ[R] M').toLinearMap :
        ULift.{max v (max w x), v} M' →ₗ[R] M'))))
    ((((ULift.moduleEquiv : ULift.{max v (max w x), x} M'' ≃ₗ[R] M'').symm.toLinearMap :
        M'' →ₗ[R] ULift.{max v (max w x), x} M'').comp
      (g.comp ((ULift.moduleEquiv : ULift.{max v (max w x), w} M ≃ₗ[R] M).toLinearMap :
        ULift.{max v (max w x), w} M →ₗ[R] M))))
    (shortComplexOfExact_zero f g hexact)

/-- An injective, surjective, exact presentation gives a short exact complex after universe
lifting. -/
@[stacks 0FJB "exact presentation gives a short exact complex"]
theorem shortComplexOfExact_shortExact
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hexact : Function.Exact f g) :
    (shortComplexOfExact f g hexact).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    have hy' : g y.down = 0 := congrArg ULift.down hy
    obtain ⟨x, hx⟩ := (hexact y.down).mp hy'
    refine ⟨ULift.up x, ?_⟩
    apply ULift.ext
    exact hx
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    apply ULift.ext
    exact hf (congrArg ULift.down h)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨y, hy⟩ := hg z.down
    refine ⟨ULift.up y, ?_⟩
    apply ULift.ext
    exact hy
-- Proof strategy: use `ShortComplex.shortExact_iff_exact`; transport injectivity of `f`,
-- surjectivity of `g`, and `hexact` across the three `ULift.moduleEquiv` equivalences.

variable {M' : Type v} [AddCommGroup M'] [Module R M'] [Module.Finite R M']
  [Module.Projective R M']
variable {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
variable {M'' : Type x} [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
  [Module.Projective R M'']

/-- The canonical determinant comparison for an exact pair of linear maps. -/
@[stacks 0FJB "canonical determinant comparison for an exact pair"]
noncomputable def tensorIsoOfExact
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hexact : Function.Exact f g) :
    (det[R](M') ⊗[R] det[R](M'')) ≃ₗ[R] det[R](M) :=
  letI : Module.Finite R (shortComplexOfExact f g hexact).X₁ :=
    inferInstanceAs (Module.Finite R (ULift.{max v (max w x), v} M'))
  letI : Module.Projective R (shortComplexOfExact f g hexact).X₁ :=
    inferInstanceAs (Module.Projective R (ULift.{max v (max w x), v} M'))
  letI : Module.Finite R (shortComplexOfExact f g hexact).X₂ :=
    inferInstanceAs (Module.Finite R (ULift.{max v (max w x), w} M))
  letI : Module.Projective R (shortComplexOfExact f g hexact).X₂ :=
    inferInstanceAs (Module.Projective R (ULift.{max v (max w x), w} M))
  letI : Module.Finite R (shortComplexOfExact f g hexact).X₃ :=
    inferInstanceAs (Module.Finite R (ULift.{max v (max w x), x} M''))
  letI : Module.Projective R (shortComplexOfExact f g hexact).X₃ :=
    inferInstanceAs (Module.Projective R (ULift.{max v (max w x), x} M''))
  TensorProduct.congr
      (mapIso (ULift.moduleEquiv : ULift.{max v (max w x), v} M' ≃ₗ[R] M').symm)
      (mapIso (ULift.moduleEquiv : ULift.{max v (max w x), x} M'' ≃ₗ[R] M'').symm) ≪≫ₗ
    (shortComplexOfExact_shortExact f g hf hg hexact).determinantTensorIso ≪≫ₗ
    mapIso (ULift.moduleEquiv : ULift.{max v (max w x), w} M ≃ₗ[R] M)

/-- The presentation-level determinant comparison satisfies the wedge formula. -/
@[stacks 0FJB "presentation determinant comparison wedge formula"]
theorem tensorIsoOfExact_spec
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hexact : Function.Exact f g)
    (x' : det[R](M')) (x'' : det[R](M'')) (y'' : ExteriorAlgebra R M)
    (hy'' : ExteriorAlgebra.map g y'' = (x'' : ExteriorAlgebra R M'')) :
    (tensorIsoOfExact f g hf hg hexact (x' ⊗ₜ[R] x'') : ExteriorAlgebra R M) =
      ExteriorAlgebra.map f (x' : ExteriorAlgebra R M') * y'' := by
  letI : Module.Finite R (shortComplexOfExact f g hexact).X₁ :=
    inferInstanceAs (Module.Finite R (ULift.{max v (max w x), v} M'))
  letI : Module.Projective R (shortComplexOfExact f g hexact).X₁ :=
    inferInstanceAs (Module.Projective R (ULift.{max v (max w x), v} M'))
  letI : Module.Finite R (shortComplexOfExact f g hexact).X₂ :=
    inferInstanceAs (Module.Finite R (ULift.{max v (max w x), w} M))
  letI : Module.Projective R (shortComplexOfExact f g hexact).X₂ :=
    inferInstanceAs (Module.Projective R (ULift.{max v (max w x), w} M))
  letI : Module.Finite R (shortComplexOfExact f g hexact).X₃ :=
    inferInstanceAs (Module.Finite R (ULift.{max v (max w x), x} M''))
  letI : Module.Projective R (shortComplexOfExact f g hexact).X₃ :=
    inferInstanceAs (Module.Projective R (ULift.{max v (max w x), x} M''))
  let e₁ : ULift.{max v (max w x), v} M' ≃ₗ[R] M' := ULift.moduleEquiv
  let e₂ : ULift.{max v (max w x), w} M ≃ₗ[R] M := ULift.moduleEquiv
  let e₃ : ULift.{max v (max w x), x} M'' ≃ₗ[R] M'' := ULift.moduleEquiv
  have hy : ExteriorAlgebra.map (shortComplexOfExact f g hexact).g.hom
      (ExteriorAlgebra.map e₂.symm.toLinearMap y'') =
        (mapIso e₃.symm x'' : ExteriorAlgebra R (ULift.{max v (max w x), x} M'')) := by
    change ExteriorAlgebra.map (e₃.symm.toLinearMap.comp (g.comp e₂.toLinearMap))
      (ExteriorAlgebra.map e₂.symm.toLinearMap y'') =
        ExteriorAlgebra.map e₃.symm.toLinearMap (x'' : ExteriorAlgebra R M'')
    simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc,
      LinearEquiv.comp_symm, LinearMap.comp_id]
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hy'']
  have h := (shortComplexOfExact_shortExact f g hf hg hexact).determinantTensorIso_spec
    (mapIso e₁.symm x') (mapIso e₃.symm x'')
    (ExteriorAlgebra.map e₂.symm.toLinearMap y'') hy
  change ExteriorAlgebra.map e₂.toLinearMap
    ((shortComplexOfExact_shortExact f g hf hg hexact).determinantTensorIso
      (TensorProduct.congr (mapIso e₁.symm) (mapIso e₃.symm) (x' ⊗ₜ[R] x'')) :
        ExteriorAlgebra R (shortComplexOfExact f g hexact).X₂) = _
  erw [TensorProduct.congr_tmul, h, map_mul]
  change ExteriorAlgebra.map e₂.toLinearMap
      (ExteriorAlgebra.map (e₂.symm.toLinearMap.comp (f.comp e₁.toLinearMap))
        (ExteriorAlgebra.map e₁.symm.toLinearMap (x' : ExteriorAlgebra R M'))) *
      ExteriorAlgebra.map e₂.toLinearMap (ExteriorAlgebra.map e₂.symm.toLinearMap y'') = _
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc,
    LinearEquiv.comp_symm_assoc, LinearEquiv.comp_symm, LinearMap.comp_id,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- The finite-projective determinant comparison for an exact pair of linear maps. -/
@[stacks 0FJB "presentation-level determinant comparison"]
theorem existsTensorIsoOfExact
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hf : Function.Injective f)
    (hg : Function.Surjective g) (hexact : Function.Exact f g) :
    ∃ γ : (det[R](M') ⊗[R] det[R](M'')) ≃ₗ[R] det[R](M),
      ∀ (x' : det[R](M')) (x'' : det[R](M'')) (y'' : ExteriorAlgebra R M)
        (hy'' : ExteriorAlgebra.map g y'' = (x'' : ExteriorAlgebra R M'')),
          (γ (x' ⊗ₜ[R] x'') : ExteriorAlgebra R M) =
            ExteriorAlgebra.map f (x' : ExteriorAlgebra R M') * y'' := by
  exact ⟨tensorIsoOfExact f g hf hg hexact, tensorIsoOfExact_spec f g hf hg hexact⟩

end Module.Determinant

end
