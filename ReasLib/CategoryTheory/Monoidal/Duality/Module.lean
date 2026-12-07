module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Exact pairings of modules

An exact pairing of modules over a commutative ring makes both modules finite projective and
identifies either chosen dual with the corresponding linear dual.  Over a field, the associated
bilinear form is finite-dimensional and nondegenerate.  The API takes the exact pairing explicitly,
so consumers do not need to alter the local instance environment.

@stack 0FNJ
-/

@[expose] public section

universe u

namespace CategoryTheory.ExactPairing

open CategoryTheory.MonoidalCategory
open scoped TensorProduct

section CommRing

variable {R : Type u} [CommRing R]
variable {M N : ModuleCat R}

/-- The closed-monoidal dual of a module is its ordinary linear dual. -/
@[stacks 0FNJ "closed-monoidal dual of a module"]
noncomputable def closedDualIso (M : ModuleCat R) :
    MonoidalClosed.dual M ≅ ModuleCat.of R (Module.Dual R M) :=
  (ModuleCat.homLinearEquiv :
    (M ⟶ 𝟙_ (ModuleCat R)) ≃ₗ[R] Module.Dual R M).toModuleIso

/-- Applying a functional to the first tensor factor of a raw coevaluation element. -/
@[stacks 0FNJ "module dual comparison on elements"]
def fromCoevaluationFn (η : 𝟙_ (ModuleCat R) ⟶ M ⊗ N) (φ : Module.Dual R M) : N :=
  (TensorProduct.lid R N)
    ((TensorProduct.map φ (LinearMap.id : N →ₗ[R] N))
      (η (1 : R)))

/-- The raw coevaluation formula is additive in the functional. -/
@[stacks 0FNJ "additivity of the coevaluation comparison"]
theorem fromCoevaluationFn_add
    (η : 𝟙_ (ModuleCat R) ⟶ M ⊗ N) (φ ψ : Module.Dual R M) :
    fromCoevaluationFn η (φ + ψ) = fromCoevaluationFn η φ + fromCoevaluationFn η ψ := by
  simp [fromCoevaluationFn, TensorProduct.map_add_left]

/-- The raw coevaluation formula commutes with scalar multiplication. -/
@[stacks 0FNJ "scalar compatibility of the coevaluation comparison"]
theorem fromCoevaluationFn_smul
    (η : 𝟙_ (ModuleCat R) ⟶ M ⊗ N) (r : R) (φ : Module.Dual R M) :
    fromCoevaluationFn η (r • φ) = r • fromCoevaluationFn η φ := by
  simp [fromCoevaluationFn, TensorProduct.map_smul_left]

/-- A raw coevaluation determines a linear map from `Module.Dual R M` to `N`. -/
@[stacks 0FNJ "linear map induced by coevaluation"]
def fromCoevaluationLinear (η : 𝟙_ (ModuleCat R) ⟶ M ⊗ N) :
    Module.Dual R M →ₗ[R] N where
  toFun := fromCoevaluationFn η
  map_add' := fromCoevaluationFn_add η
  map_smul' := fromCoevaluationFn_smul η

/-- A raw coevaluation determines a morphism from `Module.Dual R M` to `N`. -/
@[stacks 0FNJ "module morphism induced by coevaluation"]
def fromCoevaluation (η : 𝟙_ (ModuleCat R) ⟶ M ⊗ N) :
    ModuleCat.of R (Module.Dual R M) ⟶ N :=
  ModuleCat.ofHom (fromCoevaluationLinear η)

/-- Applying a functional to the first tensor factor of an exact-pairing coevaluation. -/
@[stacks 0FNJ "module dual comparison on elements"]
def fromModuleDualFn (p : ExactPairing M N) (phi : Module.Dual R M) : N :=
  fromCoevaluationFn p.coevaluation' phi

/-- The coevaluation formula as a linear map from the linear dual of `M` to `N`. -/
@[stacks 0FNJ "module dual comparison"]
def fromModuleDualLinear (p : ExactPairing M N) : Module.Dual R M →ₗ[R] N where
  toFun := p.fromModuleDualFn
  map_add' := fromCoevaluationFn_add p.coevaluation'
  map_smul' := fromCoevaluationFn_smul p.coevaluation'

/-- The canonical map from the linear dual of `M` to its chosen left dual `N`. -/
@[stacks 0FNJ "module dual comparison"]
def fromModuleDual (p : ExactPairing M N) :
    ModuleCat.of R (Module.Dual R M) ⟶ N :=
  fromCoevaluation p.coevaluation'

/-- A raw evaluation determines a morphism from `N` to `Module.Dual R M`. -/
@[stacks 0FNJ "module morphism induced by evaluation"]
noncomputable def toModuleDualOfEvaluation (ε : N ⊗ M ⟶ 𝟙_ (ModuleCat R)) :
    N ⟶ ModuleCat.of R (Module.Dual R M) :=
  MonoidalClosed.curry ((β_ M N).hom ≫ ε) ≫ (closedDualIso M).hom

/-- The inverse comparison from a chosen left dual `N` to the linear dual of `M`. -/
@[stacks 0FNJ "inverse module dual comparison"]
noncomputable def toModuleDual (p : ExactPairing M N) :
    N ⟶ ModuleCat.of R (Module.Dual R M) :=
  toModuleDualOfEvaluation p.evaluation'

/-- The canonical source-order identification `Module.Dual R M ≅ N` associated to
`p : ExactPairing M N`.  Its maps are the explicit coevaluation and evaluation formulas; only
their inverse laws use the triangle identities. -/
@[stacks 0FNJ "module dual identification"]
noncomputable def moduleDualIso (p : ExactPairing M N) :
    ModuleCat.of R (Module.Dual R M) ≅ N where
  hom := p.fromModuleDual
  inv := p.toModuleDual
  hom_inv_id := by
    ext φ m
    change p.evaluation' (fromCoevaluationFn p.coevaluation' φ ⊗ₜ[R] m) = φ m
    have ht := congrArg (fun f : (𝟙_ (ModuleCat R) ⊗ M : ModuleCat R) ⟶
        (M ⊗ 𝟙_ (ModuleCat R) : ModuleCat R) ↦
      φ ((ρ_ M).hom (f ((1 : R) ⊗ₜ[R] m)))) p.evaluation_coevaluation'
    have h (t : M ⊗[R] N) :
        p.evaluation' ((TensorProduct.lid R N)
          (TensorProduct.map φ (LinearMap.id : N →ₗ[R] N) t) ⊗ₜ[R] m) =
        φ ((ρ_ M).hom ((M ◁ p.evaluation') ((α_ M N M).hom (t ⊗ₜ[R] m)))) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
          change p.evaluation'.hom ((φ x • y) ⊗ₜ[R] m) =
            φ (p.evaluation'.hom (y ⊗ₜ[R] m) • x)
          rw [← TensorProduct.smul_tmul', map_smul, map_smul]
          exact mul_comm _ _
      | add t₁ t₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
    simpa [ModuleCat.comp_apply, fromCoevaluationFn, ← h] using ht
  inv_hom_id := by
    ext n
    change fromCoevaluationFn p.coevaluation' (p.toModuleDual n) = n
    have ht := congrArg (fun f : (N ⊗ 𝟙_ (ModuleCat R) : ModuleCat R) ⟶
        (𝟙_ (ModuleCat R) ⊗ N : ModuleCat R) ↦
      (λ_ N).hom (f (n ⊗ₜ[R] (1 : R)))) p.coevaluation_evaluation'
    have h (t : M ⊗[R] N) :
        (TensorProduct.lid R N)
          (TensorProduct.map (p.toModuleDual n) (LinearMap.id : N →ₗ[R] N) t) =
        (λ_ N).hom ((p.evaluation' ▷ N) ((α_ N M N).inv (n ⊗ₜ[R] t))) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rfl
      | add t₁ t₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    simpa [ModuleCat.comp_apply, fromCoevaluationFn, ← h] using ht

/-- The first member of an exact pairing of modules is finite projective. -/
@[stacks 0FNJ "left duals are finite projective"]
theorem left_finiteProjective (p : ExactPairing M N) :
    Module.FiniteProjective R M := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (p.coevaluation' (1 : R))
  let f : (s → R) →ₗ[R] M :=
    ∑ i : s, (LinearMap.proj i).smulRight i.val.1
  let g : M →ₗ[R] (s → R) :=
    LinearMap.pi fun i => TensorProduct.curry p.evaluation'.hom i.val.2
  have hfg : f.comp g = LinearMap.id := by
    ext m
    have ht := congrArg (fun h : (𝟙_ (ModuleCat R) ⊗ M : ModuleCat R) ⟶
        (M ⊗ 𝟙_ (ModuleCat R) : ModuleCat R) ↦
      (ρ_ M).hom (h ((1 : R) ⊗ₜ[R] m))) p.evaluation_coevaluation'
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply] at ht
    rw [hs] at ht
    have he (x : M) (y : N) :
        (ρ_ M).hom ((M ◁ p.evaluation') (x ⊗ₜ[R] (y ⊗ₜ[R] m))) =
          p.evaluation'.hom (y ⊗ₜ[R] m) • x := rfl
    calc
      f (g m) = ∑ i : s, p.evaluation'.hom (i.val.2 ⊗ₜ[R] m) • i.val.1 := by
        simp [f, g]
      _ = ∑ i ∈ s, p.evaluation'.hom (i.2 ⊗ₜ[R] m) • i.1 :=
        Finset.sum_coe_sort s (fun i : M × N => p.evaluation'.hom (i.2 ⊗ₜ[R] m) • i.1)
      _ = m := by simpa [TensorProduct.sum_tmul, he] using ht
  exact ⟨Module.Finite.of_surjective f (LinearMap.surjective_of_comp_eq_id g f hfg),
    Module.Projective.of_split g f hfg⟩

/-- The second member of an exact pairing of modules is finite projective. -/
@[stacks 0FNJ "right duals are finite projective"]
theorem right_finiteProjective (p : ExactPairing M N) :
    Module.FiniteProjective R N :=
  p.braidedSwap.left_finiteProjective

/-- The canonical map `Module.Dual R M ⟶ N` applies a functional to the first tensor factor
of the coevaluation element. -/
@[stacks 0FNJ "module dual comparison on elements"]
theorem fromModuleDual_apply (p : ExactPairing M N) (φ : Module.Dual R M) :
    p.fromModuleDual φ = p.fromModuleDualFn φ := rfl

/-- Evaluating the inverse module-dual comparison recovers the original exact-pairing
evaluation `ε(n,m)`. -/
@[stacks 0FNJ "module dual comparison on elements"]
theorem toModuleDual_apply (p : ExactPairing M N) (n : N) (m : M) :
    p.evaluation' (n ⊗ₜ[R] m) = p.toModuleDual n m := rfl

end CommRing

variable {F : Type u} [Field F]
variable {M N : ModuleCat F}

/-- The curried linear evaluation associated to an explicit exact pairing of modules. -/
@[stacks 0FNJ "curried evaluation over a field"]
def evaluationLinear (p : ExactPairing M N) : N →ₗ[F] M →ₗ[F] F :=
  TensorProduct.curry p.evaluation'.hom

/-- Evaluation of the curried pairing on a pair of vectors agrees with evaluation on their pure
tensor. -/
@[stacks 0FNJ "pure-tensor evaluation formula over a field"]
theorem evaluationLinear_apply (p : ExactPairing M N) (n : N) (m : M) :
    p.evaluationLinear n m = p.evaluation'.hom (n ⊗ₜ[F] m) := rfl

/-- The first member of an exact pairing of vector spaces is finite dimensional. -/
@[stacks 0FNJ "left finite-dimensional field specialization"]
theorem left_finiteDimensional (p : ExactPairing M N) : FiniteDimensional F M :=
  p.left_finiteProjective.finite

/-- The second member of an exact pairing of vector spaces is finite dimensional. -/
@[stacks 0FNJ "right finite-dimensional field specialization"]
theorem right_finiteDimensional (p : ExactPairing M N) : FiniteDimensional F N :=
  p.right_finiteProjective.finite

/-- The evaluation of an exact pairing of vector spaces is nondegenerate. -/
@[stacks 0FNJ "nondegenerate field evaluation"]
theorem evaluationLinear_nondegenerate (p : ExactPairing M N) :
    p.evaluationLinear.Nondegenerate := by
  constructor
  · intro y hy
    have h (x : M) : p.evaluation' (y ⊗ₜ[F] x) = 0 := hy x
    have hz (t : M ⊗[F] N) :
        (p.evaluation' ▷ N) ((α_ N M N).inv (y ⊗ₜ[F] t)) = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y' =>
          change p.evaluation' (y ⊗ₜ[F] x) ⊗ₜ[F] y' = 0
          simp [h]
      | add t₁ t₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    have hs := congrArg (fun f : (N ⊗ 𝟙_ (ModuleCat F) : ModuleCat F) ⟶
        (𝟙_ (ModuleCat F) ⊗ N : ModuleCat F) ↦
      (λ_ N).hom (f (y ⊗ₜ[F] (1 : F)))) p.coevaluation_evaluation'
    simpa [ModuleCat.comp_apply, hz] using hs.symm
  · intro x hx
    have h (y : N) : p.evaluation' (y ⊗ₜ[F] x) = 0 := hx y
    have hz (t : M ⊗[F] N) :
        (M ◁ p.evaluation') ((α_ M N M).hom (t ⊗ₜ[F] x)) = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x' y =>
          change x' ⊗ₜ[F] p.evaluation' (y ⊗ₜ[F] x) = 0
          simp [h]
      | add t₁ t₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
    have hs := congrArg (fun f : (𝟙_ (ModuleCat F) ⊗ M : ModuleCat F) ⟶
        (M ⊗ 𝟙_ (ModuleCat F) : ModuleCat F) ↦
      (ρ_ M).hom (f ((1 : F) ⊗ₜ[F] x))) p.evaluation_coevaluation'
    simpa [ModuleCat.comp_apply, hz] using hs.symm

end CategoryTheory.ExactPairing
