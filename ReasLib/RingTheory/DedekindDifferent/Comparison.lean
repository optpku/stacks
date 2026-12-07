module

public import Mathlib.RingTheory.Etale.Basic
public import ReasLib.Algebra.Module.RelativeDualizing
public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.DedekindDifferent.Integrality
public import ReasLib.RingTheory.DedekindDifferent.TraceDual

@[expose] public section

open scoped Algebra.DualModule TensorProduct Algebra.TensorProduct.Right

universe u v

namespace Algebra.RelativeDualizingModule

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- The unique value in `A` whose image in `FractionRing A` is the trace pairing
of `x` with `b`. -/
noncomputable def dedekindTraceValue
    (x : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) (b : B) : A :=
  Classical.choose (x.property b)

/-- The chosen trace value maps to the trace pairing in `FractionRing A`. -/
theorem dedekindTraceValue_spec
    (x : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) (b : B) :
    algebraMap A (FractionRing A) (dedekindTraceValue A B x b) =
      Algebra.FiniteProjective.traceOrZero (FractionRing A) (B ⊗[A] FractionRing A)
        (algebraMap B (B ⊗[A] FractionRing A) b * x) :=
  Classical.choose_spec (x.property b)

/-- The trace value is additive in its argument from `B`. -/
theorem dedekindTraceValue_add_right
    (x : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) (b₁ b₂ : B) :
    dedekindTraceValue A B x (b₁ + b₂) =
      dedekindTraceValue A B x b₁ + dedekindTraceValue A B x b₂ := by
  apply IsFractionRing.injective A (FractionRing A)
  simp only [map_add, dedekindTraceValue_spec, add_mul]

/-- The trace value is `A`-linear in its argument from `B`. -/
theorem dedekindTraceValue_smul_right
    (x : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) (a : A) (b : B) :
    dedekindTraceValue A B x (a • b) = a • dedekindTraceValue A B x b := by
  apply IsFractionRing.injective A (FractionRing A)
  change algebraMap A (FractionRing A) (dedekindTraceValue A B x (a • b)) =
    algebraMap A (FractionRing A) (a * dedekindTraceValue A B x b)
  rw [map_mul, dedekindTraceValue_spec, dedekindTraceValue_spec]
  have h : algebraMap B (B ⊗[A] FractionRing A) (a • b) * x =
      algebraMap A (FractionRing A) a •
        (algebraMap B (B ⊗[A] FractionRing A) b * x) := by
    simp only [Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply A B (B ⊗[A] FractionRing A),
      ← IsScalarTower.algebraMap_apply A (FractionRing A) (B ⊗[A] FractionRing A),
      mul_assoc]
  rw [h, map_smul, smul_eq_mul]

/-- The trace pairing with a complementary element, regarded as an `A`-linear functional. -/
noncomputable def dedekindTraceFunctional
    (x : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) : Module.Dual A B where
  toFun := fun b ↦ dedekindTraceValue A B x b
  map_add' := dedekindTraceValue_add_right A B x
  map_smul' := dedekindTraceValue_smul_right A B x

/-- The trace functional is additive in its complementary-module argument. -/
theorem dedekindTraceFunctional_add
    (x y : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) :
    dedekindTraceFunctional A B (x + y) =
      dedekindTraceFunctional A B x + dedekindTraceFunctional A B y := by
  ext b
  change dedekindTraceValue A B (x + y) b =
    dedekindTraceValue A B x b + dedekindTraceValue A B y b
  apply IsFractionRing.injective A (FractionRing A)
  simp only [map_add, dedekindTraceValue_spec, Submodule.coe_add, mul_add]

/-- The trace functional respects the `B`-action on the complementary module. -/
theorem dedekindTraceFunctional_smul
    (b : B) (x : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) :
    dedekindTraceFunctional A B (b • x) = b • dedekindTraceFunctional A B x := by
  ext c
  change dedekindTraceValue A B (b • x) c = dedekindTraceValue A B x (b • c)
  apply IsFractionRing.injective A (FractionRing A)
  simp only [dedekindTraceValue_spec, Submodule.coe_smul_of_tower,
    Algebra.smul_def, map_mul, algebraMap_self, RingHom.id_apply]
  congr 1
  ring

/-- The canonical trace-pairing map from the Dedekind complementary module to
the `A`-linear dual of `B`. -/
noncomputable def dedekindComparison :
    Submodule.dedekindComplementary A (FractionRing A) B
        (B ⊗[A] FractionRing A) →ₗ[B] Module.Dual A B where
  toFun := dedekindTraceFunctional A B
  map_add' := dedekindTraceFunctional_add A B
  map_smul' := dedekindTraceFunctional_smul A B

/-- The comparison map evaluates by the trace pairing after mapping its value to
`FractionRing A`. -/
theorem dedekindComparison_apply
    (x : Submodule.dedekindComplementary A (FractionRing A) B
      (B ⊗[A] FractionRing A)) (b : B) :
    algebraMap A (FractionRing A) (dedekindComparison A B x b) =
      Algebra.FiniteProjective.traceOrZero (FractionRing A) (B ⊗[A] FractionRing A)
        (algebraMap B (B ⊗[A] FractionRing A) b * x) :=
  dedekindTraceValue_spec A B x b

section ComparisonBijective

variable {A B}
variable [h_noetherian : IsNoetherianRing A] [h_finite : Module.Finite A B]
variable
  (h_regular : ∀ a ∈ nonZeroDivisors A,
    algebraMap A B a ∈ nonZeroDivisors B)
variable
  [h_etale : Algebra.Etale (FractionRing A) (B ⊗[A] FractionRing A)]

include h_noetherian h_finite h_regular h_etale

/-- If `A` is noetherian, `B` is finite over `A`, non-zero-divisors of `A`
remain non-zero-divisors in `B`, and the generic fibre is etale, then the
canonical trace-pairing comparison is bijective. -/
theorem dedekindComparison_bijective :
    Function.Bijective (dedekindComparison A B) := sorry

end ComparisonBijective

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [h_noetherian_A : IsNoetherianRing A] [h_noetherian_B : IsNoetherianRing B]
variable [h_finite : Module.Finite A B] [h_flat : Module.Flat A B]
variable (h_regular : ∀ a ∈ nonZeroDivisors A,
  algebraMap A B a ∈ nonZeroDivisors B)
variable [h_etale : Algebra.Etale (FractionRing A) (B ⊗[A] FractionRing A)]

include h_noetherian_A h_noetherian_B h_finite h_flat h_regular h_etale

/-- For a finite flat map with etale generic fibre, the canonical comparison
map sends the canonical complementary element to the finite-flat trace element. -/
theorem dedekindComparison_one_eq_traceElement :
    let one : Submodule.dedekindComplementary A (FractionRing A) B
        (B ⊗[A] FractionRing A) :=
      ⟨1, (_root_.dedekindTrace_mem_base_iff_one_mem_complementary
        (A := A) (B := B) h_regular).mp
        (_root_.dedekindTrace_mem_base_of_flat (A := A) (B := B) h_regular)⟩
    (dedekindComparison A B one) ⊗ₜ[B] (1 : B) =
      finiteFlatTraceElement A B := sorry

/-- An element lies in the fractional Dedekind different exactly when its
scalar action carries the relative dualizing module into the trace-element span. -/
theorem mem_dedekindDifferent_iff_smul_mem_span (b : B) :
    algebraMap B (B ⊗[A] FractionRing A) b ∈
        Submodule.dedekindDifferent A (FractionRing A) B
          (B ⊗[A] FractionRing A) ↔
      ∀ ω : RelativeDualizingModule.of A B B (.of_moduleFinite) inferInstance,
        b • ω ∈ Submodule.span B {finiteFlatTraceElement A B} := by
  dsimp +instances only [RelativeDualizingModule.of, Algebra.DualModule.of, ModuleCat.of]
  -- Keep the module and scalar action aligned with the chosen right-factor action.
  letI rightModule : Module B (Module.Dual A B ⊗[B] B) :=
    _root_.TensorProduct.Right.module
  letI : SMul B (Module.Dual A B ⊗[B] B) := rightModule.toSMul
  let τ : Module.Dual A B ⊗[B] B :=
    (@Algebra.FiniteProjective.trace A B _ _ _ _
      (Module.projectiveOfFiniteFlat A B)) ⊗ₜ[B] (1 : B)
  change algebraMap B (B ⊗[A] FractionRing A) b ∈
      Submodule.dedekindDifferent A (FractionRing A) B (B ⊗[A] FractionRing A) ↔
    ∀ ω : Module.Dual A B ⊗[B] B, b • ω ∈ Submodule.span B {τ}
  let C := Submodule.dedekindComplementary A (FractionRing A) B
    (B ⊗[A] FractionRing A)
  let one : C :=
    ⟨1, (_root_.dedekindTrace_mem_base_iff_one_mem_complementary
      (A := A) (B := B) h_regular).mp
      (_root_.dedekindTrace_mem_base_of_flat (A := A) (B := B) h_regular)⟩
  let f := dedekindComparison A B
  have hf : Function.Bijective f := dedekindComparison_bijective h_regular
  let e := _root_.TensorProduct.rid B (Module.Dual A B)
  have tensor_smul (c : B) (l : Module.Dual A B) :
      c • (l ⊗ₜ[B] (1 : B) : Module.Dual A B ⊗[B] B) =
        (c • l) ⊗ₜ[B] (1 : B) := by
    change (_root_.TensorProduct.comm B (Module.Dual A B) B).symm
      (c • (_root_.TensorProduct.comm B (Module.Dual A B) B)
        (l ⊗ₜ[B] (1 : B))) = _
    simp only [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, _root_.TensorProduct.comm_symm_tmul]
    simpa only [smul_eq_mul, mul_one] using
      (_root_.TensorProduct.smul_tmul c l (1 : B)).symm
  have hone : (f one) ⊗ₜ[B] (1 : B) = τ :=
    dedekindComparison_one_eq_traceElement h_regular
  have tensor_mem_span (l : Module.Dual A B) :
      (l ⊗ₜ[B] (1 : B) : Module.Dual A B ⊗[B] B) ∈
          Submodule.span B {τ} ↔
        l ∈ Submodule.span B {f one} := by
    rw [← hone, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, e.symm.injective ?_⟩
      change ((c • f one) ⊗ₜ[B] (1 : B)) = l ⊗ₜ[B] (1 : B)
      rw [← tensor_smul]
      exact hc
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [tensor_smul, hc]
  rw [Submodule.dedekindDifferent, Submodule.mem_div_iff_forall_mul_mem]
  constructor
  · intro h ω
    obtain ⟨x, hx⟩ := hf.2 (e ω)
    have hω : (f x) ⊗ₜ[B] (1 : B) = ω := by
      change e.symm (f x) = ω
      rw [hx, e.symm_apply_apply]
    rw [← hω, tensor_smul, tensor_mem_span]
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp (h x x.property)
    have hcx : c • one = b • x := by
      apply Subtype.ext
      simpa only [Submodule.coe_smul_of_tower, Algebra.smul_def, one, mul_one] using hc
    exact Submodule.mem_span_singleton.mpr
      ⟨c, by simpa only [map_smul] using congrArg f hcx⟩
  · intro h y hy
    let x : C := ⟨y, hy⟩
    have hmem := h ((f x) ⊗ₜ[B] (1 : B))
    rw [tensor_smul, tensor_mem_span] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcx : c • one = b • x := hf.1 (by simpa only [map_smul] using hc)
    apply Submodule.mem_one.mpr
    refine ⟨c, ?_⟩
    simpa only [Submodule.coe_smul_of_tower, Algebra.smul_def, one, x, mul_one] using
      congrArg (fun z : C ↦ (z : B ⊗[A] FractionRing A)) hcx

end Algebra.RelativeDualizingModule
