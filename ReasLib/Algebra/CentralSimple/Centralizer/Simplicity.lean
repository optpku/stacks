module

public import ReasLib.Algebra.CentralSimple.Centralizer.Simplicity.TensorAction
public import ReasLib.Algebra.CentralSimple.Centralizer.Simplicity.EndomorphismEquiv
import all ReasLib.Algebra.CentralSimple.Centralizer.Simplicity.TensorAction
import all ReasLib.Algebra.CentralSimple.Centralizer.Simplicity.EndomorphismEquiv

/-! # Simplicity of the Centralizer

The centralizer of a simple subalgebra of a finite-dimensional central simple algebra is simple.

## Main declarations

- `Subalgebra.isSimpleRing_centralizer` -- if `A` is a finite central simple `k`-algebra and
  `B` is a simple subalgebra of `A`, then `Subalgebra.centralizer k (B : Set A)` is simple.

## References

- [Stacks Project, Tag 074T](https://stacks.math.columbia.edu/tag/074T)

@stack 074T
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
/-- Once
`R = B ⊗[k] Module.End A M` is simple, the direct endomorphism ring `Module.End R M` is simple. -/
private theorem tensorEndDirect_isSimpleRing
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M]
    (hR : IsSimpleRing (TensorProduct k B (Module.End A M))) :
    IsSimpleRing (tensorEndDirectType (k := k) (A := A) (B := B) (M := M)) := by
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  letI : IsSimpleRing R := hR
  letI : Module.Finite R M := Module.Finite.of_restrictScalars_finite k R M
  letI : Nontrivial M := IsSimpleModule.nontrivial A M
  -- Route correction: discharge the heavy matrix-model argument once in the generic
  -- `Module.End R N` theorem and specialize it here through a single `change`.
  change IsSimpleRing (Module.End R M)
  exact finiteModuleEndIsSimpleRing (k := k) (R := R) (N := M)

omit [IsSimpleRing B] in
/-- For
`R = B ⊗[k] Module.End A M`, the direct endomorphism ring `Module.End R M` satisfies the
dimension identity `[R : k] [End_R(M) : k] = dim_k(M)^2`. -/
private theorem tensorEndDirect_finrankFormula
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M]
    (hR : IsSimpleRing (TensorProduct k B (Module.End A M))) :
    Module.finrank k (TensorProduct k B (Module.End A M)) *
        Module.finrank k (tensorEndDirectType (k := k) (A := A) (B := B) (M := M)) =
      (Module.finrank k M) ^ 2 := by
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M :=
    tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
  letI : IsSimpleRing R := hR
  letI : Module.Finite R M := Module.Finite.of_restrictScalars_finite k R M
  letI : Nontrivial M := IsSimpleModule.nontrivial A M
  -- Route correction: keep the dimension argument in the canonical spelling `Module.End R M`
  -- and only transport back to the public alias at the theorem boundary.
  change Module.finrank k R * Module.finrank k (Module.End R M) = (Module.finrank k M) ^ 2
  exact finiteModuleEndFinrankFormula (k := k) (R := R) (N := M)

omit [IsSimpleRing B] in
/-- The centralizer and the direct endomorphism ring
`Module.End (B ⊗[k] Module.End A M) M` have the same `k`-dimension. -/
private theorem centralizerFinrank_eq_tensorEndDirect
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] :
    let R := TensorProduct k B (Module.End A M)
    letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k R M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    Module.finrank k C = Module.finrank k (Module.End R M) := by
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M := tensor_product_module_isScalarTower
    (k := k) (A := A) (B := B) (M := M)
  let e :=
    (centralizer_algEquiv_tensor_end (k := k) (A := A) (B := B) (M := M)).trans
      (tensorProductModuleEndAlgEquiv (k := k) (A := A) (B := B) (M := M))
  -- Compare finite dimensions across the single explicit centralizer-to-endomorphism bridge.
  exact e.toLinearEquiv.finrank_eq

omit [IsSimpleRing B] in
/-- Once `R = B ⊗[k] Module.End A M` is simple, the tensor-linear
endomorphism ring of the finite `R`-module `M` is simple as well. -/
private theorem tensor_end_isSimpleRing
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M]
    (hR : IsSimpleRing (TensorProduct k B (Module.End A M))) :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    IsSimpleRing (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) := by
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M := tensor_product_module_isScalarTower
    (k := k) (A := A) (B := B) (M := M)
  have hDirect :
      IsSimpleRing (tensorEndDirectType (k := k) (A := A) (B := B) (M := M)) :=
    tensorEndDirect_isSimpleRing (k := k) (A := A) (B := B) (M := M) hR
  change IsSimpleRing (Module.End R M) at hDirect
  -- Route correction: prove simplicity in the direct `Module.End R M` normal form and transport
  -- back to the public alias only once.
  exact IsSimpleRing.of_ringEquiv
    (tensorProductModuleEndAlgEquiv (k := k) (A := A) (B := B) (M := M)).toRingEquiv.symm
    hDirect

omit [IsSimpleRing B] in
/-- For `R = B ⊗[k] Module.End A M`, the dimension identity
`[R : k] [End_R(M) : k] = dim_k(M)^2` follows from the matrix model over a simple `R`-module. -/
private theorem tensor_end_finrank_formula
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M]
    (hR : IsSimpleRing (TensorProduct k B (Module.End A M))) :
    letI : Module (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module (k := k) (A := A) (B := B) (M := M)
    letI : IsScalarTower k (TensorProduct k B (Module.End A M)) M :=
      tensor_product_module_isScalarTower (k := k) (A := A) (B := B) (M := M)
    Module.finrank k (TensorProduct k B (Module.End A M)) *
        Module.finrank k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) =
      (Module.finrank k M) ^ 2 := by
  let R := TensorProduct k B (Module.End A M)
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M := tensor_product_module_isScalarTower
    (k := k) (A := A) (B := B) (M := M)
  have hDirect :
      Module.finrank k R * Module.finrank k
          (tensorEndDirectType (k := k) (A := A) (B := B) (M := M)) =
        (Module.finrank k M) ^ 2 :=
    tensorEndDirect_finrankFormula (k := k) (A := A) (B := B) (M := M) hR
  change Module.finrank k R * Module.finrank k (Module.End R M) = (Module.finrank k M) ^ 2 at hDirect
  have hEnd :
      Module.finrank k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) =
        Module.finrank k (Module.End R M) :=
    (tensorProductModuleEndAlgEquiv (k := k) (A := A) (B := B) (M := M)).toLinearEquiv.finrank_eq
  -- Rewrite the endomorphism finrank through the explicit alias bridge and reuse the direct formula.
  calc
    Module.finrank k R *
        Module.finrank k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M))
      = Module.finrank k R * Module.finrank k (Module.End R M) := by rw [hEnd]
    _ = (Module.finrank k M) ^ 2 := hDirect

/-- For a simple `A`-module `M`, the tensor product
`B ⊗[k] Module.End_A(M)` is simple because the endomorphism algebra is finite-central over `k`. -/
private theorem tensorProductWithModuleEnd_isSimpleRing
    {M : Type v} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] :
    IsSimpleRing (TensorProduct k B (Module.End A M)) := by
  let L := Module.End A M
  letI : DecidableEq L := Classical.decEq _
  letI : DivisionRing L := Module.End.instDivisionRing
  letI : FiniteDimensional k L :=
    IsSimpleModule.finiteDimensional_end (k := k) (A := A) (M := M)
  letI : Algebra.IsCentral k L := simple_module_end_isCentral (k := k) (A := A) (M := M)
  -- The tensor-product factor `L = End_A(M)` is the finite-central division algebra used in the source argument.
  exact
    isSimpleRing_tensorProduct_of_finite_central_factor
      (k := k) (A := B) (A' := L) (Or.inr ⟨inferInstance, inferInstance⟩)

-- Proof sketch: choose a simple left `A`-module `M`, let `L := Module.End A M`, and rewrite the
-- centralizer of `B` as the endomorphism ring of `M` as a right `B ⊗[k] Lᵐᵒᵖ`-module. The tensor
-- product algebra is simple by the earlier tensor-product lemma, so the endomorphism ring is
-- simple by the finite-module structure theorem for simple algebras.
/-- If `A` is a finite central simple `k`-algebra and `B` is a
simple subalgebra of `A`, then the centralizer of `B` in `A` is simple. -/
@[stacks 074T]
theorem isSimpleRing_centralizer :
    IsSimpleRing C := by
  obtain ⟨M, hM⟩ := exists_simple_regular_submodule (k := k) (R := A)
  letI : IsSimpleModule A M := hM
  letI : FiniteDimensional k M := simple_module_finite_dimensional (k := k) (R := A) (M := M)
  let L := Module.End A M
  letI : DecidableEq L := Classical.decEq _
  letI : DivisionRing L := Module.End.instDivisionRing
  letI : FiniteDimensional k L :=
    IsSimpleModule.finiteDimensional_end (k := k) (A := A) (M := M)
  letI : Algebra.IsCentral k L := simple_module_end_isCentral (k := k) (A := A) (M := M)
  let R := TensorProduct k B L
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M := tensor_product_module_isScalarTower
    (k := k) (A := A) (B := B) (M := M)
  have hTensorSimple : IsSimpleRing R := by
    -- Reuse the file-local tensor-product simplicity package instead of rebuilding the endomorphism factor.
    simpa [R, L] using
      (tensorProductWithModuleEnd_isSimpleRing (k := k) (A := A) (B := B) (M := M))
  have hEndSimple :
      IsSimpleRing (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) :=
    tensor_end_isSimpleRing (k := k) (A := A) (B := B) (M := M) hTensorSimple
  let e := centralizer_algEquiv_tensor_end (k := k) (A := A) (B := B) (M := M)
  -- Transport simplicity across the already-constructed centralizer equivalence.
  exact IsSimpleRing.of_ringEquiv e.toRingEquiv.symm hEndSimple

/-- The dimension formula: if `A` is a finite central simple `k`-algebra and `B` is a simple
subalgebra, then `[A : k] = [B : k] * [C_A(B) : k]`. -/
@[stacks 074T]
theorem finrank_centralizer :
    Module.finrank k A =
      Module.finrank k B * Module.finrank k C := by
  obtain ⟨M, hM⟩ := exists_simple_regular_submodule (k := k) (R := A)
  letI : IsSimpleModule A M := hM
  letI : FiniteDimensional k M := simple_module_finite_dimensional (k := k) (R := A) (M := M)
  let L := Module.End A M
  letI : DecidableEq L := Classical.decEq _
  letI : DivisionRing L := Module.End.instDivisionRing
  letI : FiniteDimensional k L :=
    IsSimpleModule.finiteDimensional_end (k := k) (A := A) (M := M)
  letI : Algebra.IsCentral k L := simple_module_end_isCentral (k := k) (A := A) (M := M)
  let R := TensorProduct k B L
  letI : Module R M := tensor_product_module (k := k) (A := A) (B := B) (M := M)
  letI : IsScalarTower k R M := tensor_product_module_isScalarTower
    (k := k) (A := A) (B := B) (M := M)
  have hTensorSimple : IsSimpleRing R := by
    simpa [R, L] using
      (tensorProductWithModuleEnd_isSimpleRing (k := k) (A := A) (B := B) (M := M))
  have hAformula :
      Module.finrank k A * Module.finrank k L = (Module.finrank k M) ^ 2 := by
    simpa [L] using (IsSimpleModule.finrank_mul_finrank_end (k := k) (A := A) (M := M))
  have hRformula :
      Module.finrank k R *
          Module.finrank k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) =
        (Module.finrank k M) ^ 2 :=
    tensor_end_finrank_formula (k := k) (A := A) (B := B) (M := M) hTensorSimple
  have hCformula :
      Module.finrank k C = Module.finrank k (Module.End R M) :=
    centralizerFinrank_eq_tensorEndDirect (k := k) (A := A) (B := B) (M := M)
  have hMain :
      Module.finrank k A * Module.finrank k L =
        Module.finrank k B * Module.finrank k L * Module.finrank k C := by
    calc
      Module.finrank k A * Module.finrank k L = (Module.finrank k M) ^ 2 := hAformula
      _ = Module.finrank k R *
            Module.finrank k (tensor_product_moduleEnd (k := k) (A := A) (B := B) (M := M)) := by
        symm
        exact hRformula
      _ = (Module.finrank k B * Module.finrank k L) * Module.finrank k C := by
        rw [Module.finrank_tensorProduct, hCformula]
      _ = Module.finrank k B * Module.finrank k L * Module.finrank k C := by
        simp [Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos <| by
    calc
      Module.finrank k L * Module.finrank k A = Module.finrank k A * Module.finrank k L := by
        rw [Nat.mul_comm]
      _ = Module.finrank k B * Module.finrank k L * Module.finrank k C := hMain
      _ = Module.finrank k L * (Module.finrank k B * Module.finrank k C) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm]

end

end Subalgebra

end
