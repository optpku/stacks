module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Map
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.FiniteFree
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of binary direct sums

This module exposes the canonical product equivalence and the explicit principal-minor inverse.

Tensor coordinates give a separate bijectivity proof using finite projectivity of determinant
lines, proved by localization and explicit exterior bases.
The product equivalence uses the proved bijectivity certificate; its principal-minor
comparison remains a separate property.

The forward determinant product map is defined for arbitrary modules by the exterior-algebra
direct-sum equivalence and the determinant kernel's universal property.  For finite projective
modules, its comparison with the tensor range provides separate infrastructure for proving that
the map is an isomorphism without using such a proof to define the forward map.
@stack 0FJB
-/

@[expose] public section

noncomputable section

open scoped TensorProduct Module.Determinant

universe u v w

namespace Module.Determinant

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]
variable (N : Type w) [AddCommGroup N] [Module R N]

/-- The canonical map from the tensor product of determinant submodules into the tensor product
of the ambient exterior algebras. -/
@[stacks 0FJB "tensor map on determinant submodules"]
abbrev tensorMap :
    det[R](M) ⊗[R] det[R](N) →ₗ[R]
      ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N :=
  TensorProduct.mapIncl det[R](M) det[R](N)

/-- The ambient exterior-algebra map underlying the determinant product map. -/
@[stacks 0FJB "ambient determinant product map"]
noncomputable def prodAmbientMap :
    det[R](M) ⊗[R] det[R](N) →ₗ[R] ExteriorAlgebra R (M × N) :=
  (ExteriorAlgebra.prodEquiv R M N).symm.toLinearMap.comp (tensorMap R M N)

/-- The ambient determinant product map takes values in the determinant submodule of the product
module. -/
@[stacks 0FJB "ambient determinant product map lands in the determinant"]
theorem range_prodAmbientMap_le :
    LinearMap.range (prodAmbientMap R M N) ≤ det[R](M × N) := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero =>
      simpa using (det[R](M × N)).zero_mem
  | add z w hz hw =>
      simpa using (det[R](M × N)).add_mem hz hw
  | tmul x y =>
      change (ExteriorAlgebra.prodEquiv R M N).symm
        ((x : ExteriorAlgebra R M) ⊗ₜ[R] (y : ExteriorAlgebra R N)) ∈ det[R](M × N)
      rw [ExteriorAlgebra.prodEquiv_symm_apply_tmul]
      have hx (m : M) : ExteriorAlgebra.ι R m * (x : ExteriorAlgebra R M) = 0 := by
        exact (Submodule.mem_iInf _).mp x.property m
      have hy (n : N) : ExteriorAlgebra.ι R n * (y : ExteriorAlgebra R N) = 0 := by
        exact (Submodule.mem_iInf _).mp y.property n
      apply (Submodule.mem_iInf _).mpr
      intro p
      change ExteriorAlgebra.ι R p *
        (ExteriorAlgebra.map (LinearMap.inl R M N) (x : ExteriorAlgebra R M) *
          ExteriorAlgebra.map (LinearMap.inr R M N) (y : ExteriorAlgebra R N)) = 0
      have hl : ExteriorAlgebra.ι R (p.1, (0 : N)) *
          (ExteriorAlgebra.map (LinearMap.inl R M N) (x : ExteriorAlgebra R M) *
            ExteriorAlgebra.map (LinearMap.inr R M N) (y : ExteriorAlgebra R N)) = 0 := by
        have hι : ExteriorAlgebra.map (LinearMap.inl R M N) (ExteriorAlgebra.ι R p.1) =
            ExteriorAlgebra.ι R (p.1, (0 : N)) := by simp
        rw [← hι, ← mul_assoc,
          ← map_mul, hx, map_zero, zero_mul]
      have hright (a : ExteriorAlgebra R M) : ∀ b : ExteriorAlgebra R (M × N),
          ExteriorAlgebra.ι R ((0 : M), p.2) * b = 0 →
            ExteriorAlgebra.ι R ((0 : M), p.2) *
              (ExteriorAlgebra.map (LinearMap.inl R M N) a * b) = 0 := by
        induction a using ExteriorAlgebra.induction with
        | algebraMap r =>
            intro b hb
            rw [AlgHom.commutes, ← mul_assoc,
              (Algebra.commutes r (ExteriorAlgebra.ι R ((0 : M), p.2))).symm,
              mul_assoc, hb, mul_zero]
        | ι m =>
            intro b hb
            have hswap : ExteriorAlgebra.ι R ((0 : M), p.2) *
                ExteriorAlgebra.ι R (m, (0 : N)) =
                  -(ExteriorAlgebra.ι R (m, (0 : N)) *
                    ExteriorAlgebra.ι R ((0 : M), p.2)) :=
              eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
            rw [ExteriorAlgebra.map_apply_ι, LinearMap.inl_apply, ← mul_assoc, hswap, neg_mul,
              mul_assoc, hb, mul_zero, neg_zero]
        | mul a b ha hb =>
            intro c hc
            rw [map_mul, mul_assoc]
            exact ha _ (hb c hc)
        | add a b ha hb =>
            intro c hc
            rw [map_add, add_mul, mul_add, ha c hc, hb c hc, add_zero]
      have hr : ExteriorAlgebra.ι R ((0 : M), p.2) *
          (ExteriorAlgebra.map (LinearMap.inl R M N) (x : ExteriorAlgebra R M) *
            ExteriorAlgebra.map (LinearMap.inr R M N) (y : ExteriorAlgebra R N)) = 0 := by
        apply hright
        have hι : ExteriorAlgebra.map (LinearMap.inr R M N) (ExteriorAlgebra.ι R p.2) =
            ExteriorAlgebra.ι R ((0 : M), p.2) := by simp
        rw [← hι,
          ← map_mul, hy, map_zero]
      have hp : p = (p.1, (0 : N)) + ((0 : M), p.2) := by
        ext <;> simp
      rw [hp, map_add, add_mul, hl, hr, add_zero]

/-- The canonical determinant product map, defined for arbitrary modules. -/
@[stacks 0FJB "determinant product map"]
noncomputable def prodMap :
    det[R](M) ⊗[R] det[R](N) →ₗ[R] det[R](M × N) :=
  @Module.Determinant.lift R _ (M × N) _ _
    (det[R](M) ⊗[R] det[R](N)) _ _
      (prodAmbientMap R M N) (range_prodAmbientMap_le R M N)

/-- The determinant product map recovers its ambient exterior-algebra map after inclusion. -/
@[stacks 0FJB "determinant product map inclusion equation"]
theorem prodMap_ι :
    (ι R (M × N)).comp (prodMap R M N) = prodAmbientMap R M N := by
  rfl

/-- The ambient image of a pure determinant tensor is the wedge product of the two canonical
product inclusions. -/
@[simp, stacks 0FJB "pure tensor formula for the determinant product map"]
theorem ι_prodMap_tmul (x : det[R](M)) (y : det[R](N)) :
    ι R (M × N) (prodMap R M N (x ⊗ₜ[R] y)) =
      ExteriorAlgebra.map (LinearMap.inl R M N) (x : ExteriorAlgebra R M) *
        ExteriorAlgebra.map (LinearMap.inr R M N) (y : ExteriorAlgebra R N) := by
  exact ExteriorAlgebra.prodEquiv_symm_apply_tmul R M N (x : ExteriorAlgebra R M)
    (y : ExteriorAlgebra R N)

/-- The image of the tensor product of determinant submodules in the ambient tensor product. -/
@[stacks 0FJB "tensor range of determinant submodules"]
abbrev tensorRange :
    Submodule R (ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) :=
  LinearMap.range (tensorMap R M N)

/-- The canonical inclusion of the determinant tensor range into the ambient tensor product. -/
@[stacks 0FJB "determinant tensor range inclusion"]
abbrev tensorRangeι :
    tensorRange R M N →ₗ[R] ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N :=
  Submodule.subtype (tensorRange R M N)

/-- The canonical surjection from the tensor product of determinant submodules onto its range. -/
@[stacks 0FJB "lift to the determinant tensor range"]
def tensorLift : det[R](M) ⊗[R] det[R](N) →ₗ[R] tensorRange R M N :=
  (tensorMap R M N).codRestrict (tensorRange R M N)
    (LinearMap.mem_range_self (tensorMap R M N))

/-- The tensor-range lift recovers the canonical ambient tensor map after inclusion. -/
@[stacks 0FJB "determinant tensor range lift equation"]
theorem tensorLift_ι :
    (tensorRangeι R M N).comp (tensorLift R M N) = tensorMap R M N := by
  rfl

/-- The canonical map from the tensor product of determinant submodules onto its range is
surjective. -/
theorem tensorLift_surjective : Function.Surjective (tensorLift R M N) := by
  intro z
  rcases z.property with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  exact hx

/-- The inverse ambient exterior-algebra map takes the determinant tensor range into the
determinant of the product.  This direction does not require finite projectivity. -/
theorem prodEquiv_symm_mem (z : tensorRange R M N) :
    (ExteriorAlgebra.prodEquiv R M N).symm z ∈ det[R](M × N) := by
  rcases z.property with ⟨x, hx⟩
  rw [← hx]
  exact range_prodAmbientMap_le R M N (LinearMap.mem_range_self _ x)

/-- The explicit map from the determinant tensor range to the determinant of the product.
Its underlying function is the inverse ambient exterior-algebra map, for arbitrary modules. -/
def prodRangeInv : tensorRange R M N →ₗ[R] det[R](M × N) :=
  (((ExteriorAlgebra.prodEquiv R M N).symm.toLinearMap).comp
    (tensorRangeι R M N)).codRestrict det[R](M × N) (prodEquiv_symm_mem R M N)

/-- The range inverse is the restriction of the inverse ambient exterior-algebra map. -/
theorem prodRangeInv_ι :
    (ι R (M × N)).comp (prodRangeInv R M N) =
      (ExteriorAlgebra.prodEquiv R M N).symm.toLinearMap.comp (tensorRangeι R M N) := by
  rfl

/-- The determinant product map factors through its tensor range by the explicit inverse
ambient map. -/
theorem prodRangeInv_comp_tensorLift :
    (prodRangeInv R M N).comp (tensorLift R M N) = prodMap R M N := by
  rfl

/-- The determinant tensor range is contained in the image of the product determinant under
the ambient equivalence, without any finiteness or projectivity assumptions. -/
theorem tensorRange_le_prodEquiv_map :
    tensorRange R M N ≤
      Submodule.map (ExteriorAlgebra.prodEquiv R M N).toLinearMap det[R](M × N) := by
  intro z hz
  refine ⟨(ExteriorAlgebra.prodEquiv R M N).symm z,
    prodEquiv_symm_mem R M N ⟨z, hz⟩, ?_⟩
  exact (ExteriorAlgebra.prodEquiv R M N).apply_symm_apply z

private theorem exterior_flat_of_projective
    [Module.Finite R M] [Module.Projective R M] :
    Module.Flat R (ExteriorAlgebra R M) := by
  let p := LinearMap.splitFreePresentation R M
  letI := Module.Free.of_basis (Pi.basisFun R (Fin p.rank)).ExteriorAlgebra
  apply Module.Flat.of_retract (ExteriorAlgebra.map p.iota).toLinearMap
    (ExteriorAlgebra.map p.pi).toLinearMap
  change ((ExteriorAlgebra.map p.pi).comp (ExteriorAlgebra.map p.iota)).toLinearMap = _
  rw [ExteriorAlgebra.map_comp_map, p.pi_comp_iota, ExteriorAlgebra.map_id]
  rfl

/-- The explicit inverse on the full tensor product: apply the ambient direct-sum equivalence
and then the two principal-minor projections.  Neither a tensor representative nor an inverse
of `tensorMap` is selected. -/
def prodInv
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    det[R](M × N) →ₗ[R] det[R](M) ⊗[R] det[R](N) :=
  (TensorProduct.map (projection R M) (projection R N)).comp
    ((ExteriorAlgebra.prodEquiv R M N).toLinearMap.comp (ι R (M × N)))

/-- The explicit full inverse is a left inverse of the determinant product map. -/
theorem prodInv_comp_prodMap
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    (prodInv R M N).comp (prodMap R M N) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  change prodInv R M N (prodMap R M N z) = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x y =>
      change TensorProduct.map (projection R M) (projection R N)
        ((ExteriorAlgebra.prodEquiv R M N)
          ((ExteriorAlgebra.prodEquiv R M N).symm
            ((x : ExteriorAlgebra R M) ⊗ₜ[R] (y : ExteriorAlgebra R N)))) = x ⊗ₜ[R] y
      rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
      change projection R M (ι R M x) ⊗ₜ[R] projection R N (ι R N y) = x ⊗ₜ[R] y
      rw [projection_ι, projection_ι]

/-- The tensor inclusion is injective by flatness of the ambient exterior algebra and of
the other determinant line.  In particular, this proof does not use the principal-minor
projection laws. -/
theorem tensorMap_injective
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    Function.Injective (tensorMap R M N) := by
  letI := exterior_flat_of_projective R M
  letI := (finite_projective (R := R) (M := N)).2
  exact TensorProduct.map_injective_of_flat_flat (ι R M) (ι R N)
    Subtype.val_injective Subtype.val_injective

section TensorProjectionProof

variable {R M N}

-- Work in a split free module only to read tensor coordinates.  No tensor preimage is chosen.
private theorem tensor_coeff_map {A F J : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup F] [Module R F] [DecidableEq J]
    (b : Module.Basis J R F) (f : A →ₗ[R] A) (z : A ⊗[R] F) (j : J) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map f LinearMap.id z) j =
      f (TensorProduct.equivFinsuppOfBasisRight b z j) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp
  | add x y hx hy => simp [hx, hy]

-- A split finite-free presentation of the second factor lets us read the first-factor
-- annihilation equations coefficientwise.  The lift is a finite sum of these actual
-- coefficients, rather than a projection of arbitrary exterior elements to the socle.
private theorem tensor_mem_range_of_split {A P F J T : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P]
    [AddCommGroup F] [Module R F] [Fintype J]
    (D : Submodule R A) (b : Module.Basis J R F)
    (s : P →ₗ[R] F) (r : F →ₗ[R] P) (hs : r.comp s = LinearMap.id)
    (f : T → Module.End R A)
    (hmem : ∀ a, (∀ t, f t a = 0) → a ∈ D)
    (z : A ⊗[R] P) (hz : ∀ t, TensorProduct.map (f t) LinearMap.id z = 0) :
    ∃ u : D ⊗[R] P, TensorProduct.map D.subtype LinearMap.id u = z := by
  classical
  let w := TensorProduct.map LinearMap.id s z
  have hw (t : T) : TensorProduct.map (f t) LinearMap.id w = 0 := by
    calc
      _ = TensorProduct.map LinearMap.id s
          (TensorProduct.map (f t) LinearMap.id z) := by
        simp only [w, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
      _ = 0 := by rw [hz, map_zero]
  have hc (j : J) : TensorProduct.equivFinsuppOfBasisRight b w j ∈ D := by
    apply hmem
    intro t
    rw [← tensor_coeff_map b (f t), hw, map_zero, Finsupp.zero_apply]
  let v : D ⊗[R] F := ∑ j : J,
    (⟨TensorProduct.equivFinsuppOfBasisRight b w j, hc j⟩ : D) ⊗ₜ[R] b j
  have hv : TensorProduct.map D.subtype LinearMap.id v = w := by
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    ext j
    simp [v]
  refine ⟨TensorProduct.map LinearMap.id r v, ?_⟩
  calc
    _ = TensorProduct.map LinearMap.id r
        (TensorProduct.map D.subtype LinearMap.id v) := by
      simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    _ = z := by
      rw [hv]
      simp only [w, TensorProduct.map_map, LinearMap.id_comp, hs,
        TensorProduct.map_id, LinearMap.id_apply]

private theorem tensor_retraction_fix
    [Module.Finite R M] [Module.Projective R M]
    {P F J T : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup F] [Module R F]
    (b : Module.Basis J R F) (s : P →ₗ[R] F) (r : F →ₗ[R] P)
    (hs : r.comp s = LinearMap.id)
    (f : T → Module.End R (ExteriorAlgebra R M))
    (hmem : ∀ a, (∀ t, f t a = 0) → a ∈ det[R](M))
    (z : ExteriorAlgebra R M ⊗[R] P)
    (hz : ∀ t, TensorProduct.map (f t) LinearMap.id z = 0) :
    TensorProduct.map ((ι R M).comp (projection R M)) LinearMap.id z = z := by
  classical
  let w := TensorProduct.map LinearMap.id s z
  have hw (t : T) : TensorProduct.map (f t) LinearMap.id w = 0 := by
    calc
      _ = TensorProduct.map LinearMap.id s
          (TensorProduct.map (f t) LinearMap.id z) := by
        simp only [w, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
      _ = 0 := by rw [hz, map_zero]
  have hc (j : J) : TensorProduct.equivFinsuppOfBasisRight b w j ∈ det[R](M) := by
    apply hmem
    intro t
    rw [← tensor_coeff_map b (f t), hw, map_zero, Finsupp.zero_apply]
  have he : TensorProduct.map ((ι R M).comp (projection R M)) LinearMap.id w = w := by
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    ext j
    rw [tensor_coeff_map]
    exact congrArg (fun v : det[R](M) ↦ (v : ExteriorAlgebra R M)) (projection_ι R M
      ⟨TensorProduct.equivFinsuppOfBasisRight b w j, hc j⟩)
  have hback : TensorProduct.map LinearMap.id r w = z := by
    simp only [w, TensorProduct.map_map, LinearMap.id_comp, hs, TensorProduct.map_id,
      LinearMap.id_apply]
  calc
    _ = TensorProduct.map LinearMap.id r
        (TensorProduct.map ((ι R M).comp (projection R M)) LinearMap.id w) := by
      rw [TensorProduct.map_map]
      simpa only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id] using
        congrArg (TensorProduct.map ((ι R M).comp (projection R M)) LinearMap.id) hback.symm
    _ = z := by rw [he, hback]

private theorem mul_ι_involute (x : ExteriorAlgebra R M) (m : M) :
    x * ExteriorAlgebra.ι R m =
      ExteriorAlgebra.ι R m * CliffordAlgebra.involute x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r _
  | ι n =>
      rw [CliffordAlgebra.involute_ι, mul_neg]
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap n m)
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]

private theorem mem_iff_right (x : ExteriorAlgebra R M) :
    x ∈ det[R](M) ↔ ∀ m, x * ExteriorAlgebra.ι R m = 0 := by
  have h (a : ExteriorAlgebra R M) :
      (∀ m, a * ExteriorAlgebra.ι R m = 0) →
        ∀ m, ExteriorAlgebra.ι R m * a = 0 := by
    intro ha m
    have he := congrArg CliffordAlgebra.involute (ha m)
    rw [map_mul, CliffordAlgebra.involute_ι, map_zero, mul_neg, neg_eq_zero] at he
    rwa [mul_ι_involute, CliffordAlgebra.involute_involute] at he
  constructor
  · intro hx m
    have hi : CliffordAlgebra.involute x ∈ det[R](M) := by
      apply (Submodule.mem_iInf _).mpr
      intro n
      change ExteriorAlgebra.ι R n * CliffordAlgebra.involute x = 0
      have hxn : ExteriorAlgebra.ι R n * x = 0 :=
        (Submodule.mem_iInf _).mp hx n
      have he := congrArg CliffordAlgebra.involute hxn
      simpa only [map_mul, CliffordAlgebra.involute_ι, map_zero, neg_mul,
        neg_eq_zero] using he
    rw [mul_ι_involute]
    exact (Submodule.mem_iInf _).mp hi m
  · intro hx
    exact (Submodule.mem_iInf _).mpr (h x hx)

private theorem prod_symm_left (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N)
    (m : M) :
    (ExteriorAlgebra.prodEquiv R M N).symm
      (TensorProduct.map (action R M m) LinearMap.id z) =
    ExteriorAlgebra.ι R (m, (0 : N)) * (ExteriorAlgebra.prodEquiv R M N).symm z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        ExteriorAlgebra.prodEquiv_symm_apply_tmul, action, LinearMap.mulLeft_apply,
        map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.inl_apply, mul_assoc]

private theorem prod_symm_right (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N)
    (n : N) :
    (ExteriorAlgebra.prodEquiv R M N).symm
      (TensorProduct.map LinearMap.id (LinearMap.mulRight R (ExteriorAlgebra.ι R n)) z) =
    (ExteriorAlgebra.prodEquiv R M N).symm z * ExteriorAlgebra.ι R ((0 : M), n) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        ExteriorAlgebra.prodEquiv_symm_apply_tmul, LinearMap.mulRight_apply,
        map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.inr_apply, mul_assoc]

private theorem exterior_split [Module.Finite R M] [Module.Projective R M]
    (p : LinearMap.SplitFreePresentation R M) :
    (ExteriorAlgebra.map p.pi).toLinearMap.comp
      (ExteriorAlgebra.map p.iota).toLinearMap = LinearMap.id := by
  change ((ExteriorAlgebra.map p.pi).comp (ExteriorAlgebra.map p.iota)).toLinearMap = _
  rw [ExteriorAlgebra.map_comp_map, p.pi_comp_iota, ExteriorAlgebra.map_id]
  rfl

end TensorProjectionProof

/-- The canonical determinant product map is bijective.  Split-free tensor coordinates
first put the left coefficients in the left determinant, and then put the right
coefficients in the right determinant.  The second step uses finite projectivity of the
determinant line, proved by localization, not a principal-minor projection. -/
theorem prodMap_bijective
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    Function.Bijective (prodMap R M N) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    apply tensorMap_injective R M N
    apply (ExteriorAlgebra.prodEquiv R M N).symm.injective
    exact congrArg (fun z : det[R](M × N) => (z : ExteriorAlgebra R (M × N))) h
  · intro x
    let y := ExteriorAlgebra.prodEquiv R M N (x : ExteriorAlgebra R (M × N))
    have hl (m : M) : TensorProduct.map (action R M m) LinearMap.id y = 0 := by
      apply (ExteriorAlgebra.prodEquiv R M N).symm.injective
      rw [prod_symm_left, map_zero]
      change ExteriorAlgebra.ι R (m, (0 : N)) *
        (ExteriorAlgebra.prodEquiv R M N).symm
          (ExteriorAlgebra.prodEquiv R M N (x : ExteriorAlgebra R (M × N))) = 0
      rw [LinearEquiv.symm_apply_apply]
      exact (Submodule.mem_iInf _).mp x.property _
    have hr (n : N) : TensorProduct.map LinearMap.id
        (LinearMap.mulRight R (ExteriorAlgebra.ι R n)) y = 0 := by
      apply (ExteriorAlgebra.prodEquiv R M N).symm.injective
      rw [prod_symm_right, map_zero]
      change (ExteriorAlgebra.prodEquiv R M N).symm
        (ExteriorAlgebra.prodEquiv R M N (x : ExteriorAlgebra R (M × N))) *
          ExteriorAlgebra.ι R ((0 : M), n) = 0
      rw [LinearEquiv.symm_apply_apply]
      exact (mem_iff_right _).mp x.property _
    let pN := LinearMap.splitFreePresentation R N
    obtain ⟨u, hu⟩ := tensor_mem_range_of_split det[R](M)
      (Pi.basisFun R (Fin pN.rank)).ExteriorAlgebra
      (ExteriorAlgebra.map pN.iota).toLinearMap (ExteriorAlgebra.map pN.pi).toLinearMap
      (exterior_split pN) (action R M) (fun a ha => (Submodule.mem_iInf _).mpr ha) y hl
    letI := exterior_flat_of_projective R N
    have hu_right (n : N) : TensorProduct.map LinearMap.id
        (LinearMap.mulRight R (ExteriorAlgebra.ι R n)) u = 0 := by
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := ExteriorAlgebra R N)
        (ι R M) Subtype.val_injective
      rw [map_zero]
      calc
        _ = TensorProduct.map LinearMap.id (LinearMap.mulRight R (ExteriorAlgebra.ι R n))
            (TensorProduct.map (ι R M) LinearMap.id u) := by
          simp only [LinearMap.rTensor_def, TensorProduct.map_map,
            LinearMap.id_comp, LinearMap.comp_id]
        _ = 0 := by rw [hu, hr]
    let v := TensorProduct.comm R det[R](M) (ExteriorAlgebra R N) u
    have hv (n : N) : TensorProduct.map
        (LinearMap.mulRight R (ExteriorAlgebra.ι R n)) LinearMap.id v = 0 := by
      rw [TensorProduct.map_comm, hu_right, map_zero]
    letI := (finite_projective (R := R) (M := M)).1
    letI := (finite_projective (R := R) (M := M)).2
    let pD := LinearMap.splitFreePresentation R det[R](M)
    obtain ⟨t, ht⟩ := tensor_mem_range_of_split det[R](N) (Pi.basisFun R (Fin pD.rank))
      pD.iota pD.pi pD.pi_comp_iota
      (fun n => LinearMap.mulRight R (ExteriorAlgebra.ι R n))
      (fun a ha => (mem_iff_right a).mpr ha) v hv
    refine ⟨TensorProduct.comm R det[R](N) det[R](M) t, ?_⟩
    apply Subtype.ext
    apply (ExteriorAlgebra.prodEquiv R M N).injective
    change (ExteriorAlgebra.prodEquiv R M N)
      ((ExteriorAlgebra.prodEquiv R M N).symm
        (tensorMap R M N (TensorProduct.comm R det[R](N) det[R](M) t))) = y
    rw [LinearEquiv.apply_symm_apply]
    calc
      _ = TensorProduct.map (ι R M) LinearMap.id
          (TensorProduct.comm R (ExteriorAlgebra R N) det[R](M)
            (TensorProduct.map (ι R N) LinearMap.id t)) := by
        rw [TensorProduct.map_comm, TensorProduct.map_comm, TensorProduct.map_map]
        simp only [LinearMap.id_comp, LinearMap.comp_id]
      _ = y := by
        rw [ht]
        change TensorProduct.map (ι R M) LinearMap.id
          ((TensorProduct.comm R det[R](M) (ExteriorAlgebra R N)).symm
            (TensorProduct.comm R det[R](M) (ExteriorAlgebra R N) u)) = y
        rwa [LinearEquiv.symm_apply_apply]

/-- On the product determinant, the two explicit degree projections preserve the ambient
image.  Split-free tensor coordinates turn each annihilation condition into determinant
membership in one factor; the retraction equations then fix the image. -/
theorem tensorMap_prodInv
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (x : det[R](M × N)) :
    tensorMap R M N (prodInv R M N x) =
      ExteriorAlgebra.prodEquiv R M N (x : ExteriorAlgebra R (M × N)) := by
  let y := ExteriorAlgebra.prodEquiv R M N (x : ExteriorAlgebra R (M × N))
  have hl (m : M) : TensorProduct.map (action R M m) LinearMap.id y = 0 := by
    apply (ExteriorAlgebra.prodEquiv R M N).symm.injective
    rw [prod_symm_left, map_zero]
    change ExteriorAlgebra.ι R (m, (0 : N)) *
      (ExteriorAlgebra.prodEquiv R M N).symm
        (ExteriorAlgebra.prodEquiv R M N (x : ExteriorAlgebra R (M × N))) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact (Submodule.mem_iInf _).mp x.property _
  have hr (n : N) : TensorProduct.map LinearMap.id
      (LinearMap.mulRight R (ExteriorAlgebra.ι R n)) y = 0 := by
    apply (ExteriorAlgebra.prodEquiv R M N).symm.injective
    rw [prod_symm_right, map_zero]
    change (ExteriorAlgebra.prodEquiv R M N).symm
      (ExteriorAlgebra.prodEquiv R M N (x : ExteriorAlgebra R (M × N))) *
        ExteriorAlgebra.ι R ((0 : M), n) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact (mem_iff_right _).mp x.property _
  let pN := LinearMap.splitFreePresentation R N
  have hleft := tensor_retraction_fix (M := M)
    ((Pi.basisFun R (Fin pN.rank)).ExteriorAlgebra)
    (ExteriorAlgebra.map pN.iota).toLinearMap (ExteriorAlgebra.map pN.pi).toLinearMap
    (exterior_split pN) (action R M) (fun a ha ↦ (Submodule.mem_iInf _).mpr ha) y hl
  let pM := LinearMap.splitFreePresentation R M
  have hswap (n : N) : TensorProduct.map
      (LinearMap.mulRight R (ExteriorAlgebra.ι R n)) LinearMap.id
      (TensorProduct.comm R _ _ y) = 0 := by
    rw [TensorProduct.map_comm, hr, map_zero]
  have hright := tensor_retraction_fix (M := N)
    ((Pi.basisFun R (Fin pM.rank)).ExteriorAlgebra)
    (ExteriorAlgebra.map pM.iota).toLinearMap (ExteriorAlgebra.map pM.pi).toLinearMap
    (exterior_split pM) (fun n ↦ LinearMap.mulRight R (ExteriorAlgebra.ι R n))
    (fun a ha ↦ (mem_iff_right a).mpr ha) (TensorProduct.comm R _ _ y) hswap
  have hright' : TensorProduct.map LinearMap.id ((ι R N).comp (projection R N)) y = y := by
    apply (TensorProduct.comm R _ _).injective
    simpa only [TensorProduct.map_comm] using hright
  change TensorProduct.map (ι R M) (ι R N)
    (TensorProduct.map (projection R M) (projection R N) y) = y
  rw [TensorProduct.map_map]
  calc
    _ = TensorProduct.map ((ι R M).comp (projection R M)) LinearMap.id
        (TensorProduct.map LinearMap.id ((ι R N).comp (projection R N)) y) := by
      simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    _ = y := by rw [hright', hleft]

/-- The explicit full inverse is a right inverse of the determinant product map. -/
theorem prodMap_comp_prodInv
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    (prodMap R M N).comp (prodInv R M N) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (ExteriorAlgebra.prodEquiv R M N).symm
    (tensorMap R M N (prodInv R M N x)) = (x : ExteriorAlgebra R (M × N))
  rw [tensorMap_prodInv, LinearEquiv.symm_apply_apply]

/-- The explicit inverse is uniquely determined by the specified canonical product map.
In particular, its value cannot depend on auxiliary presentations used to compute it. -/
theorem prodInv_unique
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (g : det[R](M × N) →ₗ[R] det[R](M) ⊗[R] det[R](N))
    (hg : (prodMap R M N).comp g = LinearMap.id) :
    g = prodInv R M N := by
  calc
    g = ((prodInv R M N).comp (prodMap R M N)).comp g := by
      rw [prodInv_comp_prodMap, LinearMap.id_comp]
    _ = prodInv R M N := by
      rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]

/-- The canonical product equivalence, with its unique inverse certified by the fully
proved bijectivity of the specified product map. -/
def prodIso
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    det[R](M) ⊗[R] det[R](N) ≃ₗ[R] det[R](M × N) :=
  LinearEquiv.ofBijective (prodMap R M N) (prodMap_bijective R M N)

/-- The proved product equivalence has the original canonical product map as its forward map. -/
@[simp]
theorem prodIso_toLinearMap
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    (prodIso R M N).toLinearMap = prodMap R M N := rfl

/-- Comparison with the principal-minor inverse; this property is not used to construct
the canonical equivalence. -/
theorem prodIso_symm_toLinearMap
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    (prodIso R M N).symm.toLinearMap = prodInv R M N := by
  exact prodInv_unique R M N _ (LinearEquiv.comp_symm (prodIso R M N))

/-- For finite projective modules, the direct-sum exterior-algebra equivalence carries the
determinant of `M × N` onto the tensor range of the two determinant submodules. -/
@[stacks 0FJB "determinant of a direct sum as a tensor range"]
theorem prodEquiv_map_eq_tensorRange
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    Submodule.map (ExteriorAlgebra.prodEquiv R M N).toLinearMap det[R](M × N) =
      tensorRange R M N := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := (prodMap_bijective R M N).surjective ⟨x, hx⟩
    refine ⟨z, ?_⟩
    have he := congrArg (fun t : det[R](M × N) =>
      ExteriorAlgebra.prodEquiv R M N (t : ExteriorAlgebra R (M × N))) hz
    simpa only [prodMap, lift, LinearMap.codRestrict_apply, prodAmbientMap,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using he
  · exact tensorRange_le_prodEquiv_map R M N

/-- The determinant of a direct sum of finite projective modules is explicitly equivalent to the
range of the tensor product of their determinant submodules. -/
@[stacks 0FJB "determinant direct-sum range equivalence"]
noncomputable def prodRangeIso
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    det[R](M × N) ≃ₗ[R] tensorRange R M N :=
  (ExteriorAlgebra.prodEquiv R M N).ofSubmodules
    det[R](M × N) (tensorRange R M N) (prodEquiv_map_eq_tensorRange R M N)

/-- The direct-sum determinant range equivalence is the restriction of the ambient exterior
direct-sum equivalence. -/
@[stacks 0FJB "determinant direct-sum range inclusion equation"]
theorem prodRangeIso_ι
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    (tensorRangeι R M N).comp (prodRangeIso R M N).toLinearMap =
      (ExteriorAlgebra.prodEquiv R M N).toLinearMap.comp (ι R (M × N)) := by
  rfl

/-- On pure determinant tensors, the inverse direct-sum comparison is characterized by the
wedge product of the two canonical exterior-algebra inclusions. -/
@[stacks 0FJB "inverse determinant direct-sum range formula"]
theorem prodRangeIso_inv_tmul
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (x : det[R](M)) (y : det[R](N)) :
    ι R (M × N) ((prodRangeIso R M N).symm (tensorLift R M N (x ⊗ₜ[R] y))) =
      ExteriorAlgebra.map (LinearMap.inl R M N) (x : ExteriorAlgebra R M) *
        ExteriorAlgebra.map (LinearMap.inr R M N) (y : ExteriorAlgebra R N) := by
  exact ExteriorAlgebra.prodEquiv_symm_apply_tmul R M N (x : ExteriorAlgebra R M)
    (y : ExteriorAlgebra R N)

end Module.Determinant
