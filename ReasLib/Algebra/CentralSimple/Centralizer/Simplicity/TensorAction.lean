module

public import ReasLib.Algebra.CentralSimple.SimpleModule.SimpleModule
public import ReasLib.Algebra.CentralSimple.TensorProduct
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-! # Tensor action on a simple module

The commuting subalgebra and module-endomorphism actions induce a tensor-product action.
This module also contains the simple-module and finite-module endomorphism lemmas used
by the centralizer theorem.
-/

@[expose] public section

universe u v

namespace Subalgebra

open scoped TensorProduct

section

variable {k : Type u} [Field k]
variable (A : CSA.{u, v} k) (B : Subalgebra k A)
variable [IsSimpleRing B]

local notation "C" => centralizer k (B : Set A)

private theorem exists_simple_regular_submodule
    {R : Type v} [Ring R] [Algebra k R] [FiniteDimensional k R] [Nontrivial R] :
    ∃ M : Submodule R R, IsSimpleModule R M := by
  -- Reuse the earlier finite-algebra existence theorem rather than rebuilding the Artinian
  -- argument locally.
  simpa using FiniteDimensional.exists_simpleSubmodule_regular (k := k) (A := R)

/-- A simple left module over the finite-dimensional algebra `A`
is finite dimensional over `k`. -/
private theorem simple_module_finite_dimensional
    {R : Type v} [Ring R] [Algebra k R] [FiniteDimensional k R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [IsSimpleModule R M] :
    FiniteDimensional k M := by
  -- This is exactly the finite-dimensionality statement already proved for simple modules over
  -- finite-dimensional algebras.
  simpa using IsSimpleModule.finiteDimensional (k := k) (A := R) (M := M)

/-- Under the simple-module double-centralizer equivalence, an element
of `A` acts on `M` by its original scalar action. -/
private theorem simple_module_double_centralizer_apply
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] (a : A) (m : M) :
    IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) a m = a • m := by
  -- The imported double-centralizer equivalence is definitionally the original `A`-action.
  rfl

/-- Under the simple-module double-centralizer equivalence,
multiplication in `A` acts by composition on `M`. -/
private theorem simple_module_double_centralizer_mul_apply
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] (a b : A) (m : M) :
    IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) (a * b) m =
      a • (IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) b m) := by
  -- Evaluate the multiplicativity of the double-centralizer map at the vector `m`.
  have hmul :=
    congrArg (fun f : Module.End (Module.End A M) M ↦ f m)
      ((IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)).map_mul a b)
  simpa [simple_module_double_centralizer_apply] using hmul

/-- If the endomorphism ring of a nonzero module is central over `k`,
then the coefficient division ring is central over `k` as well. -/
private theorem endomorphism_ring_isCentral_of_central
    {D : Type v} {M : Type v} [DivisionRing D] [AddCommGroup M] [Module D M] [Nontrivial M]
    [Algebra k D] [Module k M] [IsScalarTower k D M]
    [Algebra.IsCentral k (Module.End D M)] :
    Algebra.IsCentral k D := by
  refine ⟨fun x hx ↦ ?_⟩
  -- Turn a central element of `D` into the corresponding scalar endomorphism of `M`.
  have hxD : x ∈ Set.center D := by
    rw [Semigroup.mem_center_iff]
    rw [Subalgebra.mem_center_iff] at hx
    intro y
    exact hx y
  let fx : Module.End D M := Module.End.smulLeft x hxD
  have hfx : fx ∈ Subalgebra.center k (Module.End D M) := by
    -- Every `D`-linear endomorphism commutes with scalar multiplication by `x`.
    rw [Subalgebra.mem_center_iff]
    intro f
    ext m
    simp [fx]
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff k).1 hfx
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine ⟨a, ?_⟩
  -- Evaluate the equality of scalar endomorphisms on one nonzero vector to recover the scalar.
  apply smul_left_injective D hm
  have hEval := congrArg (fun f : Module.End D M ↦ f m) ha
  simp [fx, Algebra.algebraMap_eq_smul_one] at hEval
  simpa using hEval.symm

/-- If `L = Module.End A M` for a simple `A`-module `M`, then `L` is
central over `k` whenever `A` is central over `k`. -/
private theorem simple_module_end_isCentral
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [Algebra.IsCentral k A] :
    Algebra.IsCentral k (Module.End A M) := by
  -- First transfer centrality from `A` to the double-centralizer endomorphism ring of `M`.
  let e := IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)
  letI : Algebra.IsCentral k (Module.End (Module.End A M) M) :=
    Algebra.IsCentral.of_algEquiv k A (Module.End (Module.End A M) M) e
  letI : Nontrivial M := IsSimpleModule.nontrivial A M
  letI : DecidableEq (Module.End A M) := Classical.decEq _
  letI : DivisionRing (Module.End A M) := Module.End.instDivisionRing
  -- Then descend centrality from that endomorphism ring back to `Module.End A M`.
  exact endomorphism_ring_isCentral_of_central (k := k) (D := Module.End A M) (M := M)

omit [IsSimpleRing B] in
/-- The left action of `B` commutes with every `A`-linear
endomorphism of the chosen simple module. -/
private theorem subalgebra_action_commutes
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] (b : B) (l : Module.End A M) (m : M) :
    (b : A) • (l m) = l ((b : A) • m) := by
  -- This is the `A`-linearity of `l` specialized to the scalar `b`.
  exact (l.map_smul (b : A) m).symm

/-- The subalgebra `B` acts on the chosen simple `A`-module by
restriction of the ambient `A`-action. -/
private noncomputable def subalgebra_action_to_End
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    B →ₐ[k] Module.End k M :=
  { toFun := fun b ↦
      { toFun := fun m ↦ (b : A) • m
        map_add' := fun m n ↦ smul_add (b : A) m n
        map_smul' := fun c m ↦ by
          -- The `B`-action is `k`-linear because it comes from the `A`-module structure.
          simpa using (smul_comm c (b : A) m).symm }
    map_one' := by
      ext m
      simp
    map_mul' := by
      intro b₁ b₂
      ext m
      simp [mul_smul]
    map_zero' := by
      ext m
      simp
    map_add' := by
      intro b₁ b₂
      ext m
      simp [add_smul]
    commutes' := by
      intro c
      ext m
      simp }

/-- Every `A`-linear endomorphism of `M` is naturally `k`-linear. -/
private noncomputable def moduleEnd_action_to_End
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    Module.End A M →ₐ[k] Module.End k M :=
  { toFun := fun l ↦ LinearMap.restrictScalars k l
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := by
      intro c
      ext m
      simp [Algebra.algebraMap_eq_smul_one] }

/-- The commuting `B`- and `End_A(M)`-actions on `M` induce the
canonical tensor-product action. -/
private noncomputable def tensor_product_action_to_End
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    TensorProduct k B (Module.End A M) →ₐ[k] Module.End k M :=
  Algebra.TensorProduct.lift
    (subalgebra_action_to_End (k := k) (A := A) (B := B))
    (moduleEnd_action_to_End (k := k) (A := A))
    (fun b l ↦ by
      -- The two generator actions commute because every `A`-linear endomorphism commutes with the
      -- ambient `A`-action restricted to `B`.
      ext m
      exact subalgebra_action_commutes (k := k) (A := A) (B := B) b l m)

omit [IsSimpleRing B] in
/-- On a pure tensor, the tensor-product action is the expected
composition of the `B`-action and the `End_A(M)`-action. -/
private theorem tensor_product_action_to_End_tmul_apply
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] (b : B) (l : Module.End A M) (m : M) :
    tensor_product_action_to_End (k := k) (A := A) (B := B) (M := M) (b ⊗ₜ[k] l) m =
      (b : A) • l m := by
  -- Evaluate the defining tensor-product lift on a pure tensor.
  rw [tensor_product_action_to_End, Algebra.TensorProduct.lift_tmul]
  simp [subalgebra_action_to_End, moduleEnd_action_to_End]

/-- The tensor-product action on `M` obtained from the commuting
`B`- and `Module.End A M`-actions. -/
private noncomputable abbrev tensor_product_module
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    Module (TensorProduct k B (Module.End A M)) M :=
  Module.compHom M (tensor_product_action_to_End (k := k) (A := A) (B := B) (M := M)).toRingHom

omit [IsSimpleRing B] in
/-- The tensor-product action on `M` is compatible with the ambient
`k`-scalar action. -/
private theorem tensor_product_module_isScalarTower
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    IsScalarTower k (TensorProduct k B (Module.End A M)) M := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  refine ⟨?_⟩
  intro c x m
  -- Evaluate the scalar-compatibility of the tensor-product action at the vector `x • m`.
  change tensor_product_action_to_End (k := k) (A := A) (B := B) (M := M) (c • x) m =
    c • (tensor_product_action_to_End (k := k) (A := A) (B := B) (M := M) x m)
  -- Route correction: use the built-in `k`-linearity of the tensor-product action map, which
  -- avoids rewriting the tensor scalar action through multiplication by hand.
  simpa using
    congrArg
      (fun f : Module.End k M ↦ f m)
      ((tensor_product_action_to_End (k := k) (A := A) (B := B) (M := M)).map_smul c x)

/-- The tensor-linear endomorphism ring attached to the action of
`B ⊗[k] Module.End A M` on `M`. -/
private noncomputable abbrev tensor_product_moduleEnd
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] : Type v :=
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  Module.End (TensorProduct k B (Module.End A M)) M

omit [IsSimpleRing B] in
/-- The tensor-linear endomorphism type inherits its ring structure
from the ambient endomorphism ring once the tensor action on `M` is fixed. -/
private noncomputable instance tensor_product_moduleEnd_ring
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    Ring (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  infer_instance

omit [IsSimpleRing B] in
/-- Tensor-linear endomorphisms are naturally a `k`-module via the
ambient scalar action on endomorphisms. -/
private noncomputable instance tensor_product_moduleEnd_module
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    Module k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  infer_instance

omit [IsSimpleRing B] in
/-- Tensor-linear endomorphisms form a `k`-algebra under scalar
multiplication by endomorphisms of `M`. -/
private noncomputable instance tensor_product_moduleEnd_algebra
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    Algebra k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  infer_instance

omit [IsSimpleRing B] in
/-- Tensor-linear endomorphisms of `M` form a finite-dimensional
`k`-vector space. -/
private theorem tensor_product_moduleEnd_finiteDimensional
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    FiniteDimensional k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) := by
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  let forgetEnd :
      tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M) →ₗ[k] Module.End k M :=
    { toFun := fun f ↦
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun c x ↦ by
            simpa [Algebra.smul_def] using f.map_smul ((algebraMap k R) c) x }
      map_add' := fun f g ↦ rfl
      map_smul' := fun c f ↦ rfl }
  have hforget : Function.Injective forgetEnd := by
    intro f g hfg
    ext x
    exact congrArg (fun h : Module.End k M ↦ h x) hfg
  exact FiniteDimensional.of_injective forgetEnd hforget

omit [IsSimpleRing B] in
/-- The tensor action on `M` sends a pure tensor `b ⊗ l` to the
expected composite of the `B`-action and the endomorphism `l`. -/
private theorem tensor_product_tmul_smul_apply
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] (b : B) (l : Module.End A M) (m : M) :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ((b ⊗ₜ[k] l : TensorProduct k B (Module.End A M)) • m) = (b : A) • l m := by
  -- Unfold the module structure only once and then use the pure-tensor evaluation lemma.
  change tensor_product_action_to_End (k := k) (A := A) (B := B) (M := M)
    (b ⊗ₜ[k] l) m = (b : A) • l m
  exact tensor_product_action_to_End_tmul_apply (k := k) (A := A) (B := B) b l m


omit [IsSimpleRing B] in
/-- The left tensor generator acts through the original `B`-action on
the simple `A`-module. -/
private theorem tensor_product_action_to_End_includeLeft_apply
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] (b : B) (m : M) :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ((Algebra.TensorProduct.includeLeft :
        B →ₐ[k] TensorProduct k B (Module.End A M)) b) • m =
      (b : A) • m := by
  -- Rewrite `includeLeft b` as `b ⊗ 1` and evaluate the tensor action on that generator.
  dsimp [tensor_product_module]
  simpa [Algebra.TensorProduct.includeLeft_apply] using
    tensor_product_tmul_smul_apply (k := k) (A := A) (B := B) (M := M) b
      (1 : Module.End A M) m

omit [IsSimpleRing B] in
/-- The right tensor generator acts through evaluation by
`Module.End A M`. -/
private theorem tensor_product_action_to_End_includeRight_apply
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] (l : Module.End A M) (m : M) :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ((Algebra.TensorProduct.includeRight :
        Module.End A M →ₐ[k] TensorProduct k B (Module.End A M)) l) • m = l m := by
  -- Rewrite `includeRight l` as `1 ⊗ l` and evaluate the tensor action on that generator.
  dsimp [tensor_product_module]
  simpa [Algebra.TensorProduct.includeRight_apply] using
    tensor_product_tmul_smul_apply (k := k) (A := A) (B := B) (M := M) (1 : B) l m

-- Restriction-of-scalars is proved by checking commutation with the right tensor generator.
omit [IsSimpleRing B] in
/-- A tensor-linear endomorphism commutes with the right tensor
generator, so it is linear over `Module.End A M`. -/
private theorem tensor_linear_endomorphism_restricts_to_moduleEnd_map_smul
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ∀ f : Module.End (TensorProduct k B (Module.End A M)) M,
      ∀ l : Module.End A M, ∀ m : M, f (l • m) = l • f m := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  intro f l m
  -- Restrict the tensor-linear map along the generator `1 ⊗ l`.
  have hsmul :=
    f.map_smul
      ((Algebra.TensorProduct.includeRight :
          Module.End A M →ₐ[k] TensorProduct k B (Module.End A M)) l) m
  change
    f ((((Algebra.TensorProduct.includeRight :
        Module.End A M →ₐ[k] TensorProduct k B (Module.End A M)) l) :
          TensorProduct k B (Module.End A M)) • m) =
      (((Algebra.TensorProduct.includeRight :
        Module.End A M →ₐ[k] TensorProduct k B (Module.End A M)) l) :
          TensorProduct k B (Module.End A M)) • f m at hsmul
  rw [tensor_product_action_to_End_includeRight_apply,
    tensor_product_action_to_End_includeRight_apply] at hsmul
  simpa using hsmul

private noncomputable def tensor_linear_endomorphism_restricts_to_moduleEnd
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    Module.End (TensorProduct k B (Module.End A M)) M → Module.End (Module.End A M) M :=
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  fun f ↦
    { toFun := f
      map_add' := f.map_add
      map_smul' :=
        tensor_linear_endomorphism_restricts_to_moduleEnd_map_smul
          (k := k) (A := A) (B := B) (M := M) f }

omit [IsSimpleRing B] in
/-- A tensor-linear endomorphism also commutes with the left tensor
generator coming from the subalgebra `B`. -/
private theorem tensor_linear_endomorphism_commutes_with_subalgebra_action
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ∀ f : Module.End (TensorProduct k B (Module.End A M)) M,
      ∀ b : B, ∀ m : M, f ((b : A) • m) = (b : A) • f m := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  intro f b m
  -- Restrict the tensor-linear map along the generator `b ⊗ 1`.
  have hsmul :=
    f.map_smul
      ((Algebra.TensorProduct.includeLeft :
          B →ₐ[k] TensorProduct k B (Module.End A M)) b) m
  change
    f ((((Algebra.TensorProduct.includeLeft :
        B →ₐ[k] TensorProduct k B (Module.End A M)) b) :
          TensorProduct k B (Module.End A M)) • m) =
      (((Algebra.TensorProduct.includeLeft :
        B →ₐ[k] TensorProduct k B (Module.End A M)) b) :
          TensorProduct k B (Module.End A M)) • f m at hsmul
  rw [tensor_product_action_to_End_includeLeft_apply,
    tensor_product_action_to_End_includeLeft_apply] at hsmul
  simpa using hsmul

omit [IsSimpleRing B] in
/-- A linear equivalence with `Fin n → S` rewrites the
`k`-dimension as `n * dim_k(S)`. -/
private theorem finrank_eq_mul_finrank_of_linearEquivPi
    {R : Type v} [Ring R] [Algebra k R] {n : ℕ}
    {S : Type*} [AddCommGroup S] [Module R S] [Module k S] [IsScalarTower k R S]
    {N : Type*} [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    [FiniteDimensional k S] [FiniteDimensional k N]
    (e : N ≃ₗ[R] (Fin n → S)) :
    Module.finrank k N = n * Module.finrank k S := by
  -- Compare `k`-dimensions by forgetting the `R`-action and using the standard finrank formula
  -- for a finite product of `n` copies of `S`.
  calc
    Module.finrank k N = Module.finrank k (Fin n → S) := by
      simpa using (e.restrictScalars k).finrank_eq
    _ = n * Module.finrank k S := by rw [Module.finrank_pi_fintype]; simp

omit [IsSimpleRing B] in
/-- Over a finite-dimensional simple `k`-algebra `R`, the
endomorphism ring of any finite nontrivial left `R`-module is simple. -/
private theorem finiteModuleEndIsSimpleRing
    {R : Type v} [Ring R] [Algebra k R] [FiniteDimensional k R] [IsSimpleRing R]
    {N : Type*} [AddCommGroup N] [Module R N] [Nontrivial N] [Module.Finite R N]
    [Module k N] [IsScalarTower k R N] [FiniteDimensional k N] :
    IsSimpleRing (Module.End R N) := by
  classical
  letI : IsArtinianRing R := IsArtinianRing.of_finite k R
  obtain ⟨S, hS⟩ := exists_simple_regular_submodule (k := k) (R := R)
  letI : IsSimpleModule R ↥S := hS
  letI : DivisionRing (Module.End R ↥S) := Module.End.instDivisionRing
  letI : IsSimpleRing (Module.End R ↥S) := inferInstance
  letI : FiniteDimensional k ↥S := simple_module_finite_dimensional (k := k) (R := R) (M := ↥S)
  obtain ⟨n, ⟨eN⟩⟩ := IsSimpleModule.nonempty_linearEquiv_fin_fun (A := R) (M := ↥S) (N := N)
  have hN :
      Module.finrank k N = n * Module.finrank k ↥S :=
    finrank_eq_mul_finrank_of_linearEquivPi (k := k) eN
  have hNpos : 0 < Module.finrank k N := Module.finrank_pos
  have hnpos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [hn0, zero_mul] at hN
    exact (Nat.ne_of_gt hNpos) hN
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hnpos⟩
  let eEnd :
      Module.End R N ≃ₐ[k] Matrix (Fin n) (Fin n) (Module.End R ↥S) :=
    (eN.conjAlgEquiv k).trans (endVecAlgEquivMatrixEnd (Fin n) k R ↥S)
  -- Transport simplicity from the explicit matrix model, where the coefficient ring is the
  -- division algebra `Module.End R S`.
  have hMatrix : IsSimpleRing (Matrix (Fin n) (Fin n) (Module.End R ↥S)) :=
    IsSimpleRing.matrix (Fin n) (Module.End R ↥S)
  exact IsSimpleRing.of_ringEquiv eEnd.toRingEquiv.symm hMatrix

omit [IsSimpleRing B] in
/-- Over a finite-dimensional simple `k`-algebra `R`, a finite
nontrivial left `R`-module `N` satisfies `[R : k] [End_R(N) : k] = dim_k(N)^2`. -/
private theorem finiteModuleEndFinrankFormula
    {R : Type v} [Ring R] [Algebra k R] [FiniteDimensional k R] [IsSimpleRing R]
    {N : Type*} [AddCommGroup N] [Module R N] [Nontrivial N] [Module.Finite R N]
    [Module k N] [IsScalarTower k R N] [FiniteDimensional k N] :
    Module.finrank k R * Module.finrank k (Module.End R N) = (Module.finrank k N) ^ 2 := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite k R
  obtain ⟨S, hS⟩ := exists_simple_regular_submodule (k := k) (R := R)
  letI : IsSimpleModule R ↥S := hS
  letI : FiniteDimensional k ↥S := simple_module_finite_dimensional (k := k) (R := R) (M := ↥S)
  letI : FiniteDimensional k (Module.End R ↥S) :=
    IsSimpleModule.finiteDimensional_end (k := k) (A := R) (M := ↥S)
  obtain ⟨n, ⟨eN⟩⟩ := IsSimpleModule.nonempty_linearEquiv_fin_fun (A := R) (M := ↥S) (N := N)
  let eEnd :
      Module.End R N ≃ₐ[k] Matrix (Fin n) (Fin n) (Module.End R ↥S) :=
    (eN.conjAlgEquiv k).trans (endVecAlgEquivMatrixEnd (Fin n) k R ↥S)
  have hN :
      Module.finrank k N = n * Module.finrank k ↥S :=
    finrank_eq_mul_finrank_of_linearEquivPi (k := k) eN
  have hEnd :
      Module.finrank k (Module.End R N) = n * n * Module.finrank k (Module.End R ↥S) := by
    calc
      Module.finrank k (Module.End R N) =
          Module.finrank k (Matrix (Fin n) (Fin n) (Module.End R ↥S)) := by
        exact eEnd.toLinearEquiv.finrank_eq
      _ = n * n * Module.finrank k (Module.End R ↥S) := by
        simpa using (Module.finrank_matrix k (Module.End R ↥S) (Fin n) (Fin n))
  -- Compute both dimensions in the same simple-module model and then normalize the arithmetic.
  calc
    Module.finrank k R * Module.finrank k (Module.End R N)
        = Module.finrank k R * (n * n * Module.finrank k (Module.End R ↥S)) := by
            rw [hEnd]
    _ = n * n * (Module.finrank k R * Module.finrank k (Module.End R ↥S)) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm]
    _ = n * n * (Module.finrank k ↥S) ^ 2 := by
          rw [IsSimpleModule.finrank_mul_finrank_end (k := k) (A := R) (M := ↥S)]
    _ = (n * Module.finrank k ↥S) ^ 2 := by
          simp [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = (Module.finrank k N) ^ 2 := by
          simpa [hN]

end

end Subalgebra

end
