module

public import ReasLib.Algebra.CentralSimple.Centralizer.Simplicity.TensorAction
import all ReasLib.Algebra.CentralSimple.Centralizer.Simplicity.TensorAction

/-! # The centralizer as a tensor-linear endomorphism algebra

The forward and inverse maps identify the centralizer with the endomorphisms of the
simple module for its tensor-product action.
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

omit [IsSimpleRing B] in
/-- The endomorphism of `M` coming from a tensor-linear map commutes
with the `B`-action, hence arises from the centralizer of `B` in `A`. -/
private theorem tensor_linear_endomorphism_centralizes_subalgebra
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ∀ f : Module.End (TensorProduct k B (Module.End A M)) M,
      let a :=
        (IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)).symm
          ((tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M)) f)
      a ∈ centralizer k (B : Set A) := by
  intro f
  let e := IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)
  let a : A :=
    e.symm
      ((tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M)) f)
  have ha :
      e a =
        (tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M)) f := by
    -- The chosen `a` is defined by pulling the restricted endomorphism back through `e`.
    simp [a, e]
  rw [Subalgebra.mem_centralizer_iff]
  intro b hb
  -- Pull the commutation relation back through the injective double-centralizer equivalence.
  apply e.injective
  ext m
  let b' : B := ⟨b, hb⟩
  have ha_apply : ∀ m : M, e a m = f m := by
    -- Evaluating the defining equality of `a` recovers the original tensor-linear map.
    intro m
    have hEval :=
      congrArg (fun g : Module.End (Module.End A M) M ↦ g m) ha
    simpa [tensor_linear_endomorphism_restricts_to_moduleEnd] using hEval
  calc
    e (b * a) m = b • e a m := by
      rw [simple_module_double_centralizer_mul_apply]
    _ = b • f m := by rw [ha_apply]
    _ = f (b • m) := by
      symm
      simpa [b'] using
        tensor_linear_endomorphism_commutes_with_subalgebra_action
          (k := k) (A := A) (B := B) (M := M) f b' m
    _ = e a (b • m) := by rw [ha_apply]
    _ = e (a * b) m := by
      simp only [e, simple_module_double_centralizer_apply, mul_smul]


-- Tensor-linearity of a centralizing element is checked first on pure tensors and then extended
-- by tensor induction.
omit [IsSimpleRing B] in
/-- An element of the centralizer acts linearly for the tensor-product
module structure on `M`. -/
private theorem centralizer_to_tensor_end_map_smul
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ∀ c : C, ∀ x : TensorProduct k B (Module.End A M), ∀ m : M,
      IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1 (x • m) =
        x • IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1 m := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  intro c x
  -- Check tensor-linearity on generators and extend by tensor induction.
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · intro m
    -- The zero tensor acts by the zero endomorphism on both sides.
    change (IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1) 0 = 0
    exact map_zero _
  · intro b l m
    have hc' : c.1 ∈ centralizer k (B : Set A) := c.2
    rw [Subalgebra.mem_centralizer_iff] at hc'
    have hc : c.1 * (b : A) = (b : A) * c.1 := (hc' b b.2).symm
    calc
      IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1
          (((b ⊗ₜ[k] l : TensorProduct k B (Module.End A M)) : TensorProduct k B (Module.End A M)) • m) =
          c.1 • ((b : A) • l m) := by
            rw [tensor_product_tmul_smul_apply]
            rw [simple_module_double_centralizer_apply]
      _ = ((c.1 * (b : A)) : A) • l m := by
        simp [mul_smul]
      _ = (((b : A) * c.1) : A) • l m := by
        rw [hc]
      _ = (b : A) • (c.1 • l m) := by
        simp [mul_smul]
      _ = (b : A) • l
          (IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1 m) := by
            congr 1
            -- Route correction: restate the goal in the native `Module.End A M`-linear form
            -- before invoking `map_smul`, so instance search stays on the endomorphism action.
            change
              IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1 (l • m) =
                l • IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1 m
            exact
              (IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1).map_smul l m
      _ = ((b ⊗ₜ[k] l : TensorProduct k B (Module.End A M)) : TensorProduct k B (Module.End A M)) •
          IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1 m := by
            rw [tensor_product_tmul_smul_apply]
  · intro x y hx hy m
    rw [add_smul, map_add, hx m, hy m, add_smul]

private noncomputable def centralizer_to_tensor_end
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    C → Module.End (TensorProduct k B (Module.End A M)) M :=
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  fun c ↦
    { toFun := IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1
      map_add' :=
        (IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M) c.1).map_add
      map_smul' :=
        centralizer_to_tensor_end_map_smul (k := k) (A := A) (B := B) (M := M) c }

/-- The inverse bridge from tensor-linear endomorphisms back to the
centralizer of `B` in `A`. -/
private noncomputable def tensor_end_to_centralizer
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    Module.End (TensorProduct k B (Module.End A M)) M → C :=
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  fun f ↦
    let a :=
      (IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)).symm
        ((tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M)) f)
    ⟨a, tensor_linear_endomorphism_centralizes_subalgebra (k := k) (A := A) (B := B) (M := M) f⟩

omit [IsSimpleRing B] in
/-- Sending a centralizer element to a tensor-linear endomorphism and
then pulling it back recovers the original centralizer element. -/
private theorem tensor_end_to_centralizer_left_inv
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M]
    (c : C) :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    tensor_end_to_centralizer (k := k) (A := A) (B := B) (M := M)
        (centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) c) = c := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  let e := IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)
  apply Subtype.ext
  change
    e.symm
        ((tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M))
          (centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) c)) = c.1
  have hRestrict :
      (tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M))
        (centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) c) =
        e c.1 := by
    -- Both endomorphisms act on `M` by the original `A`-action of `c`.
    ext m
    rfl
  rw [hRestrict, e.symm_apply_apply]

omit [IsSimpleRing B] in
/-- Every tensor-linear endomorphism is recovered after passing to the
centralizer and back through the bridge. -/
private theorem centralizer_to_tensor_end_right_inv
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    ∀ f : tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M),
      centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M)
        (tensor_end_to_centralizer (k := k) (A := A) (B := B) (M := M) f) = f := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  intro f
  let e := IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)
  let a : A :=
    e.symm
      ((tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M)) f)
  have ha :
      e a =
        (tensor_linear_endomorphism_restricts_to_moduleEnd (k := k) (A := A) (B := B) (M := M)) f := by
    -- The element `a` was defined by pulling `f` back through the double-centralizer equivalence.
    simp [a, e]
  ext m
  -- Evaluate the defining equality of `a` at `m` and then unfold the two bridge maps.
  have hEval := congrArg (fun g : Module.End (Module.End A M) M ↦ g m) ha
  simpa [a, tensor_end_to_centralizer, centralizer_to_tensor_end,
    tensor_linear_endomorphism_restricts_to_moduleEnd] using hEval

omit [IsSimpleRing B] in
/-- The bridge from the centralizer to tensor-linear endomorphisms
respects multiplication. -/
private theorem centralizer_to_tensor_end_map_mul
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    ∀ c d : C,
      centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) (c * d) =
        centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) c *
          centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) d := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  intro c d
  -- Compare the two endomorphisms pointwise on `M`.
  ext m
  simpa [centralizer_to_tensor_end] using
    simple_module_double_centralizer_mul_apply (k := k) (A := A) (M := M) c.1 d.1 m

omit [IsSimpleRing B] in
/-- The bridge from the centralizer to tensor-linear endomorphisms
respects addition. -/
private theorem centralizer_to_tensor_end_map_add
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    ∀ c d : C,
      centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) (c + d) =
        centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) c +
          centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) d := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  intro c d
  -- The bridge is defined from the additive algebra equivalence `A ≃ₐ[k] End_{End_A(M)}(M)`.
  ext m
  simpa [centralizer_to_tensor_end] using
    congrArg
      (fun f : Module.End (Module.End A M) M ↦ f m)
      ((IsSimpleModule.doubleCentralizerAlgEquiv (k := k) (A := A) (M := M)).map_add c.1 d.1)

omit [IsSimpleRing B] in
/-- The bridge from the centralizer to tensor-linear endomorphisms
commutes with the scalar `k`-action. -/
private theorem centralizer_to_tensor_end_commutes
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    ∀ c : k,
      centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M)
          (algebraMap k C c) =
        algebraMap k (Module.End (TensorProduct k B (Module.End A M)) M) c := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  intro c
  -- Both sides act on `M` by scalar multiplication with `c`.
  ext m
  simp [centralizer_to_tensor_end, Algebra.algebraMap_eq_smul_one]

omit [IsSimpleRing B] in
/-- The bridge from the centralizer to tensor-linear endomorphisms
preserves the identity element. -/
private theorem centralizer_to_tensor_end_map_one
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) (1 : C) =
      1 := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  -- The unit in the centralizer acts on `M` as the identity map.
  ext m
  simp [centralizer_to_tensor_end]

omit [IsSimpleRing B] in
/-- The bridge from the centralizer to tensor-linear endomorphisms
preserves zero. -/
private theorem centralizer_to_tensor_end_map_zero
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M) (0 : C) =
      0 := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  -- The zero element acts on `M` by the zero endomorphism.
  ext m
  simp [centralizer_to_tensor_end]

/-- The bridge from the centralizer to tensor-linear endomorphisms
bundles into a `k`-algebra homomorphism. -/
private noncomputable def centralizer_to_tensor_end_as_algHom
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    C →ₐ[k] Module.End (TensorProduct k B (Module.End A M)) M :=
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  { toFun := centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M)
    map_one' := centralizer_to_tensor_end_map_one (k := k) (A := A) (B := B) (M := M)
    map_mul' := centralizer_to_tensor_end_map_mul (k := k) (A := A) (B := B) (M := M)
    map_zero' := centralizer_to_tensor_end_map_zero (k := k) (A := A) (B := B) (M := M)
    map_add' := centralizer_to_tensor_end_map_add (k := k) (A := A) (B := B) (M := M)
    commutes' := centralizer_to_tensor_end_commutes (k := k) (A := A) (B := B) (M := M) }

omit [IsSimpleRing B] in
/-- The bridge from the centralizer to tensor-linear endomorphisms is
bijective, with inverse given by `tensor_end_to_centralizer`. -/
private theorem centralizer_to_tensor_end_bijective
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    Function.Bijective (centralizer_to_tensor_end (k := k) (A := A) (B := B) (M := M)) := by
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  refine ⟨?_ , ?_⟩
  · -- Injectivity is exactly the proved left-inverse identity.
    exact Function.LeftInverse.injective
      (tensor_end_to_centralizer_left_inv (k := k) (A := A) (B := B) (M := M))
  · -- Surjectivity is exactly the proved right-inverse identity.
    exact Function.RightInverse.surjective
      (centralizer_to_tensor_end_right_inv (k := k) (A := A) (B := B) (M := M))

omit [IsSimpleRing B] in
/-- The packaged algebra-hom version of the bridge is bijective. -/
private theorem centralizer_to_tensor_end_as_algHom_bijective
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    Function.Bijective ⇑(centralizer_to_tensor_end_as_algHom (k := k) (A := A) (B := B) (M := M)) := by
  -- The bundled algebra hom has the same underlying function as the raw bridge map.
  simpa [centralizer_to_tensor_end_as_algHom] using
    (centralizer_to_tensor_end_bijective (k := k) (A := A) (B := B) (M := M))

/-- The centralizer of `B` identifies with the tensor-linear
endomorphism algebra of `M`. -/
private noncomputable def centralizer_algEquiv_tensor_end
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    C ≃ₐ[k] tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M) :=
  letI : Module (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  AlgEquiv.ofBijective
    (centralizer_to_tensor_end_as_algHom (k := k) (A := A) (B := B) (M := M))
    (centralizer_to_tensor_end_as_algHom_bijective (k := k) (A := A) (B := B) (M := M))

omit [IsSimpleRing B] in
/-- The tensor-linear endomorphism ring `tensor_product_moduleEnd` is definitionally
`Module.End R M` for `R = B ⊗[k] Module.End A M`. -/
private noncomputable abbrev tensorProductModuleEndAlgEquiv
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M) ≃ₐ[k]
      Module.End (TensorProduct k B (Module.End A M)) M := by
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  change Module.End R M ≃ₐ[k] Module.End R M
  refine
    { __ := RingEquiv.refl (Module.End R M)
      commutes' := ?_ }
  intro c
  rfl

omit [IsSimpleRing B] in
/-- The endomorphism ring of `M` over `B ⊗[k] Module.End A M`. -/
private noncomputable abbrev tensorEndDirectType
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] : Type v :=
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  Module.End R M

end

end Subalgebra

end
