module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.BaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.IntegralClosure
public import ReasLib.RingTheory.Henselian.IntegralClosure.PrimeFiber
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.IntegralClosure.Pi
public import ReasLib.RingTheory.LocalRing.Product
public import ReasLib.RingTheory.Normal.Nagata.Quotient
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Normalization consequences of DVR base change

This module owns the finite, Henselian, purely inseparable, separable, and Nagata consequences of
the integral-closure comparison map.  The reduced tensor product is kept as a ring; a field or DVR
appears only after the corresponding branch or factor is selected.

@stack 09EM
-/

open Ideal IsLocalRing
open scoped TensorProduct

universe u v w x y z

namespace integralClosure.BaseChange

section TensorComparison

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Algebra A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

/-- Remark 15.115.1: the source-order tensor comparison map into the target integral closure. -/
@[stacks 09EM "tensor-to-integral-closure comparison map"]
noncomputable def tensorMap :
    B ⊗[A] integralClosure A K1 →ₐ[A]
      integralClosure B (FieldExtension.TensorProduct.reduced K L K1) :=
  ((IsScalarTower.toAlgHom A B
      (integralClosure B (FieldExtension.TensorProduct.reduced K L K1))).liftEquiv
      A (integralClosure A K1) B
      (integralClosure B (FieldExtension.TensorProduct.reduced K L K1))).restrictScalars A |>.comp
    (Algebra.TensorProduct.comm A B (integralClosure A K1)).toAlgHom

/-- Remark 15.115.1: the tensor comparison map on a pure tensor. -/
@[stacks 09EM "tensor comparison on pure tensors"]
theorem tensorMap_tmul (b : B) (a : integralClosure A K1) :
    tensorMap (A := A) (B := B) (K := K) (L := L) (K1 := K1) (TensorProduct.tmul A b a) =
      algebraMap B (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)) b *
        integralClosure.BaseChange.map (A := A) (B := B) (K := K) (L := L) (K1 := K1) a := by
  simp [tensorMap, Algebra.smul_def, mul_comm]
  rfl

end TensorComparison

section FactorComparison

variable {B : Type u} {C : Type v} {L : Type w} {M : Type x} {F : Type y}
variable [CommRing B] [CommRing C] [Algebra B C]
variable [Field L] [Algebra B L]
variable [Field M] [Algebra B M] [Algebra C M] [Algebra L M]
variable [IsScalarTower B C M] [IsScalarTower B L M]
variable [Field F] [Algebra B F] [Algebra L F] [IsScalarTower B L F]

/-- The canonical normalized map for a selected tensor-product factor.  It is obtained by including
the normalized `B`-algebra on the right tensor factor and applying the comparison map for
`B ⟶ C`; the target is the integral closure of `C` in the reduced `M ⊗[L] F`. -/
@[stacks 09ES "normalized factor comparison map", stacks 09EY
  "normalized factor comparison map"]
noncomputable def factorMap :
    integralClosure B F →ₐ[B]
      integralClosure C (FieldExtension.TensorProduct.reduced L M F) :=
  (tensorMap (A := B) (B := C) (K := L) (L := M) (K1 := F)).comp
    Algebra.TensorProduct.includeRight

/-- Applying the normalized factor map is the same as first including the right tensor factor and
then applying the comparison map. -/
@[simp, stacks 09ES "normalized factor comparison application", stacks 09EY
  "normalized factor comparison application"]
theorem factorMap_apply (x : integralClosure B F) :
    (factorMap (B := B) (C := C) (L := L) (M := M) (F := F) x :
        FieldExtension.TensorProduct.reduced L M F) =
      tensorMap (A := B) (B := C) (K := L) (L := M) (K1 := F)
        (Algebra.TensorProduct.includeRight x) := by
  rfl

end FactorComparison

end integralClosure.BaseChange

namespace DVR.BaseChange

section FactorBranch

variable {B : Type u} {C : Type v} {K : Type w} {L : Type x} {M : Type y} {K1 : Type z}
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
variable [Algebra B C] [IsExtensionOfDiscreteValuationRings B C]
variable [Field K] [Field L] [Algebra K L]
variable [Field M] [Algebra B L] [Algebra B M] [Algebra C M] [Algebra L M]
variable [IsFractionRing B L] [IsFractionRing C M]
variable [IsScalarTower B C M] [IsScalarTower B L M]
variable [Field K1] [Algebra K K1] [FiniteDimensional K K1]

/-- The canonical map on the integral closures selected by a maximal reduced-tensor branch.  The
quotient field and its two scalar actions are installed only for this map, so no branch-dependent
algebra becomes a global instance. -/
@[stacks 09ES "branchwise normalized comparison map", stacks 09EY
  "branchwise normalized comparison map"]
noncomputable def branchMap
    (m : MaximalSpectrum (FieldExtension.TensorProduct.reduced K L K1)) :
    let F := FieldExtension.TensorProduct.reduced K L K1 ⧸ m.asIdeal
    -- Local instance justification (defeq pin): use the field structure attached to this maximal
    -- quotient before exposing the reduced tensor target.
    let _ : Field F := Ideal.Quotient.field m.asIdeal
    -- Local instance justification (instance diamond): choose the quotient's canonical scalar
    -- actions only for this branch map.
    let _ : Algebra B F := inferInstance
    let _ : Algebra L F := inferInstance
    -- Local instance justification (proof-local temporary data): expose the scalar tower needed
    -- by the integral-closure comparison map without exporting it to other branches.
    let _ : IsScalarTower B L F := inferInstance
    integralClosure B F →ₐ[B] integralClosure C
      (FieldExtension.TensorProduct.reduced L M F) :=
  let F := FieldExtension.TensorProduct.reduced K L K1 ⧸ m.asIdeal
  -- Local instance justification (defeq pin): use the field structure attached to this maximal
  -- quotient while constructing the map.
  let _ : Field F := Ideal.Quotient.field m.asIdeal
  -- Local instance justification (instance diamond): choose the quotient's canonical scalar
  -- actions only for this branch map.
  let _ : Algebra B F := inferInstance
  let _ : Algebra L F := inferInstance
  -- Local instance justification (proof-local temporary data): expose the scalar tower needed by
  -- the integral-closure comparison map without exporting it to other branches.
  let _ : IsScalarTower B L F := inferInstance
  integralClosure.BaseChange.factorMap

/-- The branch map is the generic normalized factor map for the quotient field selected by `m`. -/
@[simp, stacks 09ES "branchwise normalized comparison application", stacks 09EY
  "branchwise normalized comparison application"]
theorem branchMap_apply
    (m : MaximalSpectrum (FieldExtension.TensorProduct.reduced K L K1)) :
    let F := FieldExtension.TensorProduct.reduced K L K1 ⧸ m.asIdeal
    -- Local instance justification (defeq pin): use the field structure attached to this maximal
    -- quotient while stating the application law.
    let _ : Field F := Ideal.Quotient.field m.asIdeal
    -- Local instance justification (instance diamond): choose the quotient's canonical scalar
    -- actions only for this branch application law.
    let _ : Algebra B F := inferInstance
    let _ : Algebra L F := inferInstance
    -- Local instance justification (proof-local temporary data): expose the scalar tower needed
    -- by the comparison map only in this statement.
    let _ : IsScalarTower B L F := inferInstance
    ∀ x : integralClosure B F,
      (branchMap (B := B) (C := C) (K := K) (L := L) (M := M) (K1 := K1) m x :
          FieldExtension.TensorProduct.reduced L M F) =
        integralClosure.BaseChange.tensorMap (A := B) (B := C) (K := L) (L := M) (K1 := F)
          (Algebra.TensorProduct.includeRight x) := by
  dsimp only
  intro x
  rfl

end FactorBranch

section DVRComparison

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

/-- Remark 15.115.1: the tensor comparison map is integral. -/
@[stacks 09EM "integrality of the tensor comparison map"]
theorem tensorMap_isIntegral :
    (integralClosure.BaseChange.tensorMap (A := A) (B := B) (K := K) (L := L) (K1 := K1)).toRingHom.IsIntegral := by
  let f := (Algebra.TensorProduct.includeLeft :
    B →ₐ[A] B ⊗[A] integralClosure A K1).toRingHom
  let g := (integralClosure.BaseChange.tensorMap
    (A := A) (B := B) (K := K) (L := L) (K1 := K1)).toRingHom
  apply RingHom.IsIntegral.tower_top f g
  have hcomp : g.comp f =
      algebraMap B (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)) := by
    ext b
    simp [f, g, integralClosure.BaseChange.tensorMap, Algebra.smul_def]
  rw [hcomp]
  exact Algebra.IsIntegral.isIntegral

/-- The source tensor algebra embeds in the unreduced generic fiber. -/
private noncomputable def genericFiberMap :
    B ⊗[A] integralClosure A K1 →ₐ[A] L ⊗[K] K1 :=
  ((IsLocalization.algebraTensorEquiv (nonZeroDivisors A) K L K1).symm.restrictScalars A).toAlgHom.comp
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B L) (integralClosure A K1).val)

private theorem genericFiberMap_injective :
    Function.Injective (genericFiberMap (A := A) (B := B) (K := K) (L := L) (K1 := K1)) := by
  letI : Nontrivial K := (inferInstance : GroupWithZero K).toNontrivial
  letI : Nontrivial L := (inferInstance : GroupWithZero L).toNontrivial
  letI : Nontrivial K1 := (inferInstance : GroupWithZero K1).toNontrivial
  letI : FaithfulSMul A K1 :=
    (faithfulSMul_iff_algebraMap_injective A K1).mpr <| by
      rw [IsScalarTower.algebraMap_eq A K K1]
      exact (algebraMap K K1).injective.comp (IsFractionRing.injective A K)
  letI : FaithfulSMul A L :=
    (faithfulSMul_iff_algebraMap_injective A L).mpr <| by
      rw [IsScalarTower.algebraMap_eq A K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  letI : Module.IsTorsionFree A (integralClosure A K1) :=
    Subtype.val_injective.moduleIsTorsionFree
      (fun x : integralClosure A K1 => (x : K1)) (fun _ _ => rfl)
  apply (IsLocalization.algebraTensorEquiv (nonZeroDivisors A) K L K1).symm.injective.comp
  exact TensorProduct.map_injective_of_flat_flat
    (IsScalarTower.toAlgHom A B L).toLinearMap (integralClosure A K1).val.toLinearMap
    (IsFractionRing.injective B L) Subtype.val_injective

/-- The integral-closure comparison is the generic-fiber inclusion followed by reduction. -/
private theorem genericFiberMap_comp_reduction :
    (Ideal.Quotient.mkₐ A (nilradical (L ⊗[K] K1))).comp
        (genericFiberMap (A := A) (B := B) (K := K) (L := L) (K1 := K1)) =
      ((integralClosure B (FieldExtension.TensorProduct.reduced K L K1)).val.restrictScalars A).comp
        (integralClosure.BaseChange.tensorMap
          (A := A) (B := B) (K := K) (L := L) (K1 := K1)) := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext
  ext b a
  change (Ideal.Quotient.mk (nilradical (L ⊗[K] K1)))
      ((algebraMap B L b) ⊗ₜ[K] (a : K1)) =
    (integralClosure.BaseChange.tensorMap
      (A := A) (B := B) (K := K) (L := L) (K1 := K1) (b ⊗ₜ[A] a) :
        FieldExtension.TensorProduct.reduced K L K1)
  rw [integralClosure.BaseChange.tensorMap_tmul]
  change (Ideal.Quotient.mk (nilradical (L ⊗[K] K1)))
      ((algebraMap B L b) ⊗ₜ[K] (a : K1)) =
    (Ideal.Quotient.mk (nilradical (L ⊗[K] K1))) ((algebraMap B L b) ⊗ₜ[K] 1) *
      (Ideal.Quotient.mk (nilradical (L ⊗[K] K1))) (1 ⊗ₜ[K] (a : K1))
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem genericFiberMap_mem_nilradical
    (x : B ⊗[A] integralClosure A K1)
    (hx : integralClosure.BaseChange.tensorMap
      (A := A) (B := B) (K := K) (L := L) (K1 := K1) x = 0) :
    genericFiberMap (A := A) (B := B) (K := K) (L := L) (K1 := K1) x ∈
      nilradical (L ⊗[K] K1) := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := DFunLike.congr_fun (genericFiberMap_comp_reduction
    (A := A) (B := B) (K := K) (L := L) (K1 := K1)) x
  change (Ideal.Quotient.mk (nilradical (L ⊗[K] K1)))
      (genericFiberMap (A := A) (B := B) (K := K) (L := L) (K1 := K1) x) =
    (integralClosure.BaseChange.tensorMap
      (A := A) (B := B) (K := K) (L := L) (K1 := K1) x :
        FieldExtension.TensorProduct.reduced K L K1) at h
  simpa only [hx, ZeroMemClass.coe_zero] using h

/-- Remark 15.115.1: every element of the tensor comparison kernel is nilpotent. -/
@[stacks 09EM "locally nilpotent kernel of the tensor comparison map"]
theorem tensorMap_kernel_isLocallyNilpotent :
    (RingHom.ker
      (integralClosure.BaseChange.tensorMap
        (A := A) (B := B) (K := K) (L := L) (K1 := K1)).toRingHom).IsLocallyNilpotent := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_nilradical.mp (genericFiberMap_mem_nilradical
    (A := A) (B := B) (K := K) (L := L) (K1 := K1) x (RingHom.mem_ker.mp hx))
  exact mem_nilradical.mpr ⟨n, genericFiberMap_injective
    (A := A) (B := B) (K := K) (L := L) (K1 := K1) (by simpa using hn)⟩

/-- For finite base change, the locally nilpotent tensor comparison kernel is a nilpotent ideal. -/
@[stacks 09EM "nilpotent kernel for finite tensor base change"]
theorem tensorMap_kernel_isNilpotent [FiniteDimensional K K1] :
    IsNilpotent (RingHom.ker
      (integralClosure.BaseChange.tensorMap (A := A) (B := B) (K := K) (L := L) (K1 := K1)).toRingHom) := by
  letI : Nontrivial K := (inferInstance : GroupWithZero K).toNontrivial
  letI : Nontrivial L := (inferInstance : GroupWithZero L).toNontrivial
  letI : Nontrivial K1 := (inferInstance : GroupWithZero K1).toNontrivial
  let f := genericFiberMap (A := A) (B := B) (K := K) (L := L) (K1 := K1)
  let I := RingHom.ker (integralClosure.BaseChange.tensorMap
    (A := A) (B := B) (K := K) (L := L) (K1 := K1)).toRingHom
  have hle : I ≤ (nilradical (L ⊗[K] K1)).comap f.toRingHom := by
    intro x hx
    exact genericFiberMap_mem_nilradical
      (A := A) (B := B) (K := K) (L := L) (K1 := K1) x (RingHom.mem_ker.mp hx)
  letI : IsNoetherianRing (L ⊗[K] K1) := isNoetherian_of_tower L inferInstance
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical (L ⊗[K] K1)
  refine ⟨n, le_bot_iff.mp ?_⟩
  calc
    I ^ n ≤ (nilradical (L ⊗[K] K1)).comap f.toRingHom ^ n := pow_le_pow_left' hle n
    _ ≤ ((nilradical (L ⊗[K] K1)) ^ n).comap f.toRingHom := Ideal.le_comap_pow _ _
    _ = ⊥ := by
      rw [hn]
      exact Ideal.comap_bot_of_injective _ (genericFiberMap_injective
        (A := A) (B := B) (K := K) (L := L) (K1 := K1))

end DVRComparison

section SourceFinite

variable {A : Type u} {K : Type w} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

/-- Remark 15.115.1: finite base change makes the source normalization Dedekind. -/
@[stacks 09EM "Dedekind source normalization"]
theorem sourceIsDedekindDomain [FiniteDimensional K K1] :
    IsDedekindDomain (integralClosure A K1) := sorry
-- Missing ingredient: Krull–Akizuki for arbitrary finite fraction-field extensions.
-- `integralClosure.isDedekindDomain` in mathlib additionally requires separability.

/-- Remark 15.115.1: a finite separable base change makes the source normalization finite. -/
@[stacks 09EM "finite separable source normalization"]
theorem sourceModuleFinite_of_finiteSeparable [FiniteDimensional K K1]
    [Algebra.IsSeparable K K1] :
    Module.Finite A (integralClosure A K1) := by
  exact IsIntegralClosure.finite A K K1 (integralClosure A K1)

/-- Remark 15.115.1: a Nagata source has finite normalization after finite base change. -/
@[stacks 09EM "Nagata source normalization"]
theorem sourceModuleFinite_of_nagata [FiniteDimensional K K1] [NagataRing A] :
    Module.Finite A (integralClosure A K1) := by
  letI : FaithfulSMul A K1 :=
    (faithfulSMul_iff_algebraMap_injective A K1).mpr <| by
      rw [IsScalarTower.algebraMap_eq A K K1]
      exact (algebraMap K K1).injective.comp (IsFractionRing.injective A K)
  -- Use the canonical extension of the faithful `A`-action to its fraction field.
  letI : Algebra (FractionRing A) K1 := FractionRing.liftAlgebra A K1
  letI : IsScalarTower A (FractionRing A) K1 :=
    FractionRing.isScalarTower_liftAlgebra A K1
  let e : K ≃ₐ[A] FractionRing A := (FractionRing.algEquiv A K).symm
  letI : FiniteDimensional (FractionRing A) K1 :=
    Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl K1) (by
      ext x
      exact IsFractionRing.algEquiv_commutes e (AlgEquiv.refl : K1 ≃ₐ[A] K1) x)
  letI : IsN2Ring A := NagataRing.isN2Ring
  exact IsN2Ring.integralClosure_finite_of_finiteDimensional K1

/-- In a purely inseparable extension, every normalized element has a positive power in
 the base ring: its power in the fraction field is integral and the base is normal. -/
private theorem source_exists_pow_eq [IsPurelyInseparable K K1]
    (x : integralClosure A K1) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : A, x ^ n = algebraMap A (integralClosure A K1) a := by
  letI : Nontrivial K := (inferInstance : GroupWithZero K).toNontrivial
  letI : Nontrivial K1 := (inferInstance : GroupWithZero K1).toNontrivial
  obtain ⟨q, hq⟩ := ExpChar.exists K
  letI := hq
  obtain ⟨n, k, hk⟩ := IsPurelyInseparable.pow_mem K q (x : K1)
  have hkInt : IsIntegral A k :=
    (isIntegral_algebraMap_iff (algebraMap K K1).injective).mp (hk.symm ▸ x.property.pow (q ^ n))
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).mp
    (inferInstance : IsIntegrallyClosed A) hkInt
  refine ⟨q ^ n, expChar_pow_pos K q n, a, ?_⟩
  apply Subtype.ext
  change (x : K1) ^ (q ^ n) = algebraMap A K1 a
  rw [IsScalarTower.algebraMap_apply A K K1, ha, hk]

/-- Purely inseparable normalization over a local normal base has a unique maximal ideal. -/
private theorem sourceIsLocalRing_of_purelyInseparable [IsPurelyInseparable K K1] :
    IsLocalRing (integralClosure A K1) := by
  letI : Nontrivial K1 := (inferInstance : GroupWithZero K1).toNontrivial
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (integralClosure A K1)
  letI := hP
  refine IsLocalRing.of_unique_max_ideal ⟨P, hP, ?_⟩
  intro Q hQ
  letI := hQ
  have hcomap : Q.comap (algebraMap A (integralClosure A K1)) =
      P.comap (algebraMap A (integralClosure A K1)) :=
    (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q)).trans
      (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P)).symm
  ext x
  obtain ⟨n, hn, a, ha⟩ := source_exists_pow_eq (A := A) (K := K) x
  rw [← hQ.isPrime.pow_mem_iff_mem n hn, ← hP.isPrime.pow_mem_iff_mem n hn, ha]
  exact Iff.of_eq (congrArg (fun I : Ideal A => a ∈ I) hcomap)

/-- Remark 15.115.1: a finite purely inseparable base change preserves the source DVR. -/
@[stacks 09EM "purely inseparable source DVR"]
theorem sourceIsDVR_of_finitePurelyInseparable [FiniteDimensional K K1]
    [IsPurelyInseparable K K1] :
    ∃ hA1 : IsDomain (integralClosure A K1),
      @IsDiscreteValuationRing (integralClosure A K1) inferInstance hA1 := by
  letI : Nontrivial K := (inferInstance : GroupWithZero K).toNontrivial
  letI : Nontrivial K1 := (inferInstance : GroupWithZero K1).toNontrivial
  letI : IsDedekindDomain (integralClosure A K1) :=
    sourceIsDedekindDomain (A := A) (K := K) (K1 := K1)
  letI : IsLocalRing (integralClosure A K1) :=
    sourceIsLocalRing_of_purelyInseparable (A := A) (K := K) (K1 := K1)
  refine ⟨inferInstance, ?_⟩
  have hinj : Function.Injective (algebraMap A (integralClosure A K1)) :=
    algebraMap_injective_of_field_isFractionRing A (integralClosure A K1) K K1
  have hnf : ¬ IsField (integralClosure A K1) := by
    intro h
    exact IsDiscreteValuationRing.not_isField A
      (isField_of_isIntegral_of_isField hinj h)
  exact ((IsDiscreteValuationRing.TFAE (integralClosure A K1) hnf).out 0 2).mpr
    (show IsDedekindDomain (integralClosure A K1) from inferInstance)

end SourceFinite

/-- A normalization is finite if it embeds coordinatewise in finitely many finite
normalizations.  Only the injective direction of the product comparison is needed. -/
private theorem moduleFinite_integralClosure_of_finiteProduct
    {R S : Type*} [CommRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S]
    {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, CommRing (F i)] [∀ i, Algebra R (F i)]
    (e : S ≃ₐ[R] ∀ i, F i)
    [∀ i, Module.Finite R (integralClosure R (F i))] :
    Module.Finite R (integralClosure R S) := by
  let f : integralClosure R S →ₐ[R] ∀ i, integralClosure R (F i) :=
    AlgHom.pi fun i => ((Pi.evalAlgHom R F i).comp e.toAlgHom).mapIntegralClosure
  apply Module.Finite.of_injective f.toLinearMap
  intro x y h
  apply Subtype.ext
  apply e.injective
  funext i
  exact congrArg Subtype.val (congrFun h i)

/-- Finite products commute with normalization.  The equivalence is constructed from
coordinate projections; surjectivity follows from componentwise integrality. -/
private theorem integralClosure_finiteProduct_equiv
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, CommRing (F i)] [∀ i, Algebra R (F i)]
    (e : S ≃ₐ[R] ∀ i, F i) :
    Nonempty (integralClosure R S ≃ₐ[R] ∀ i, integralClosure R (F i)) := by
  let f : integralClosure R S →ₐ[R] ∀ i, integralClosure R (F i) :=
    AlgHom.pi fun i => ((Pi.evalAlgHom R F i).comp e.toAlgHom).mapIntegralClosure
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : IsIntegral R (fun i => (y i).val) :=
      IsIntegral.pi_iff_of_constant.mpr fun i => (y i).property
    refine ⟨⟨e.symm (fun i => (y i).val), hy.map e.symm.toAlgHom⟩, ?_⟩
    funext i
    apply Subtype.ext
    change e (e.symm (fun i => (y i).val)) i = (y i).val
    simp
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

section TargetFinite

variable {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Field K] [Field L] [Algebra B L] [Algebra K L] [IsFractionRing B L]
variable [Field K1] [Algebra K K1] [FiniteDimensional K K1]

/-- Remark 15.115.1: finite base change makes the target normalization Dedekind. -/
@[stacks 09EM "Dedekind target normalization"]
theorem targetIsDedekindRing :
    IsDedekindRing (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)) := sorry
-- Statement defect: mathlib's `IsDedekindRing` requires every nonzero prime to be maximal.
-- A product of two nonfield Dedekind domains fails this condition: `D × 0` is a nonzero,
-- nonmaximal prime of `D × D`.  The Stacks conclusion is the finite-product statement below.

/-- Remark 15.115.1: the target normalization is a nonempty finite product of Dedekind domains. -/
@[stacks 09EM "finite product of target Dedekind domains"]
theorem targetFiniteProductOfDedekindDomains :
    ∃ D : RingProduct.Decomposition.Finite
        (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)),
      Nonempty D.index ∧ ∀ i, IsDedekindDomain (D.factor i) := by
  obtain ⟨D, hne, hD⟩ :=
    FieldExtension.TensorProduct.reduced_finiteProductOfFields
      (K := K) (L := L) (K1 := K1)
  letI (i : D.index) : Field (D.factor i) := (hD i).1.toField
  letI (i : D.index) : Algebra B (D.factor i) :=
    ((algebraMap L (D.factor i)).comp (algebraMap B L)).toAlgebra
  letI (i : D.index) : IsScalarTower B L (D.factor i) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI (i : D.index) : FiniteDimensional L (D.factor i) := (hD i).2
  obtain ⟨e⟩ := integralClosure_finiteProduct_equiv (D.equiv.restrictScalars B)
  refine ⟨RingProduct.Decomposition.Finite.of
    (fun i : D.index => integralClosure B (D.factor i)) e.toRingEquiv, hne, ?_⟩
  intro i
  exact sourceIsDedekindDomain (A := B) (K := L) (K1 := D.factor i)

/-- Remark 15.115.1: every maximal target localization is a DVR. -/
@[stacks 09EM "target localization DVR"]
theorem targetLocalizationIsDVR
    (q : Ideal (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)))
    [q.IsMaximal] :
    ∃ hq : IsDomain (Localization.AtPrime q),
      @IsDiscreteValuationRing (Localization.AtPrime q) inferInstance hq := sorry
-- Proof strategy: transport `q` through `targetFiniteProductOfDedekindDomains` to its unique
-- Dedekind-domain factor and use
-- `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`; return the induced domain
-- instance together with the DVR structure.

/-- Remark 15.115.1: a finite separable base change makes the target normalization finite. -/
@[stacks 09EM "finite separable target normalization"]
theorem targetModuleFinite_of_finiteSeparable [Algebra.IsSeparable K K1] :
    Module.Finite B (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)) := by
  obtain ⟨D, _, hD⟩ :=
    FieldExtension.TensorProduct.reduced_finiteProductOfSeparableFields
      (K := K) (L := L) (K1 := K1)
  letI (i : D.index) : Field (D.factor i) := (hD i).1.toField
  letI (i : D.index) : Algebra B (D.factor i) :=
    ((algebraMap L (D.factor i)).comp (algebraMap B L)).toAlgebra
  letI (i : D.index) : IsScalarTower B L (D.factor i) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI (i : D.index) : FiniteDimensional L (D.factor i) := (hD i).2.1
  letI (i : D.index) : Algebra.IsSeparable L (D.factor i) := (hD i).2.2
  letI (i : D.index) : Module.Finite B (integralClosure B (D.factor i)) :=
    IsIntegralClosure.finite B L (D.factor i) (integralClosure B (D.factor i))
  exact moduleFinite_integralClosure_of_finiteProduct (D.equiv.restrictScalars B)

/-- Remark 15.115.1: a Nagata target has finite normalization after finite base change. -/
@[stacks 09EM "Nagata target normalization"]
theorem targetModuleFinite_of_nagata [NagataRing B] :
    Module.Finite B (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)) := by
  obtain ⟨D, _, hD⟩ :=
    FieldExtension.TensorProduct.reduced_finiteProductOfFields
      (K := K) (L := L) (K1 := K1)
  letI (i : D.index) : Field (D.factor i) := (hD i).1.toField
  letI (i : D.index) : Algebra B (D.factor i) :=
    ((algebraMap L (D.factor i)).comp (algebraMap B L)).toAlgebra
  letI (i : D.index) : IsScalarTower B L (D.factor i) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI (i : D.index) : FiniteDimensional L (D.factor i) := (hD i).2
  letI (i : D.index) : Module.Finite B (integralClosure B (D.factor i)) :=
    sourceModuleFinite_of_nagata (A := B) (K := L) (K1 := D.factor i)
  exact moduleFinite_integralClosure_of_finiteProduct (D.equiv.restrictScalars B)

/-- Purely inseparable powers descend from the tensor product through its reduction. -/
private theorem reduced_exists_pow_eq [IsPurelyInseparable K K1]
    (q : ℕ) [ExpChar K q] (x : FieldExtension.TensorProduct.reduced K L K1) :
    ∃ n : ℕ, ∃ c : L,
      algebraMap L (FieldExtension.TensorProduct.reduced K L K1) c = x ^ (q ^ n) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, c, hc⟩ :=
    IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar q x
  refine ⟨n, c, ?_⟩
  change (Ideal.Quotient.mk (nilradical (L ⊗[K] K1)))
      (algebraMap L (L ⊗[K] K1) c) = _
  rw [hc, map_pow]

/-- A reduced purely inseparable tensor product over fields is itself a field. -/
private theorem reduced_isField_of_purelyInseparable [IsPurelyInseparable K K1] :
    IsField (FieldExtension.TensorProduct.reduced K L K1) := by
  letI : Nontrivial (FieldExtension.TensorProduct.reduced K L K1) :=
    FieldExtension.TensorProduct.reduced_nontrivial (K := K) (L := L) (K1 := K1)
  letI : IsReduced (FieldExtension.TensorProduct.reduced K L K1) :=
    FieldExtension.TensorProduct.reduced_isReduced (K := K) (L := L) (K1 := K1)
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  obtain ⟨n, c, hc⟩ := reduced_exists_pow_eq
    (K := K) (L := L) (K1 := K1) (ringExpChar K) a
  have hc0 : c ≠ 0 := by
    intro h0
    have hz : a ^ ((ringExpChar K) ^ n) = 0 := by rw [← hc, h0, map_zero]
    exact ha (IsNilpotent.eq_zero ⟨_, hz⟩)
  have hu : IsUnit (a ^ ((ringExpChar K) ^ n)) :=
    hc ▸ (isUnit_iff_ne_zero.mpr hc0).map
      (algebraMap L (FieldExtension.TensorProduct.reduced K L K1))
  exact ((isUnit_pow_iff (pow_ne_zero n (expChar_ne_zero K _))).mp hu).exists_right_inv

/-- Remark 15.115.1: a finite purely inseparable base change preserves the target DVR. -/
@[stacks 09EM "purely inseparable target DVR"]
theorem targetIsDVR_of_finitePurelyInseparable [IsPurelyInseparable K K1] :
    ∃ hB1 : IsDomain (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)),
      @IsDiscreteValuationRing
        (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)) inferInstance hB1 := by
  letI : Nontrivial K := (inferInstance : GroupWithZero K).toNontrivial
  letI : Nontrivial L := (inferInstance : GroupWithZero L).toNontrivial
  letI : Field (FieldExtension.TensorProduct.reduced K L K1) :=
    (reduced_isField_of_purelyInseparable (K := K) (L := L) (K1 := K1)).toField
  let q := ringExpChar K
  letI : ExpChar L q := expChar_of_injective_ringHom (algebraMap K L).injective q
  letI : IsPurelyInseparable L (FieldExtension.TensorProduct.reduced K L K1) :=
    (isPurelyInseparable_iff_pow_mem L q).mpr fun x => by
      obtain ⟨n, c, hc⟩ := reduced_exists_pow_eq (K := K) (L := L) (K1 := K1) q x
      exact ⟨n, c, hc⟩
  exact sourceIsDVR_of_finitePurelyInseparable
    (A := B) (K := L) (K1 := FieldExtension.TensorProduct.reduced K L K1)


/-- Remark 15.115.1 (5): over a Henselian DVR, the target normalization is a nonempty
finite product of DVRs, obtained by normalizing the field factors of the reduced tensor product.
The subsequent assertion `mᵢ = 1` in the source is false: different field factors can have maximal
ideals lying over the same source maximal ideal. -/
@[stacks 09EM "Henselian target normalization as a finite product of DVRs"]
theorem targetFiniteProductOfDVRs [HenselianLocalRing B] :
    ∃ D : RingProduct.Decomposition.Finite
        (integralClosure B (FieldExtension.TensorProduct.reduced K L K1)),
      Nonempty D.index ∧
        ∀ i, ∃ h : IsDomain (D.factor i),
          @IsDiscreteValuationRing (D.factor i) inferInstance h := by
  obtain ⟨D, hne, hD⟩ :=
    FieldExtension.TensorProduct.reduced_finiteProductOfFields
      (K := K) (L := L) (K1 := K1)
  letI (i : D.index) : Field (D.factor i) := (hD i).1.toField
  letI (i : D.index) : Algebra B (D.factor i) :=
    ((algebraMap L (D.factor i)).comp (algebraMap B L)).toAlgebra
  letI (i : D.index) : IsScalarTower B L (D.factor i) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI (i : D.index) : FiniteDimensional L (D.factor i) := (hD i).2
  obtain ⟨e⟩ := integralClosure_finiteProduct_equiv (D.equiv.restrictScalars B)
  refine ⟨RingProduct.Decomposition.Finite.of
    (fun i : D.index => integralClosure B (D.factor i)) e.toRingEquiv, hne, ?_⟩
  intro i
  change ∃ h : IsDomain (integralClosure B (D.factor i)),
    @IsDiscreteValuationRing (integralClosure B (D.factor i)) inferInstance h
  letI : IsDedekindDomain (integralClosure B (D.factor i)) :=
    sourceIsDedekindDomain (A := B) (K := L) (K1 := D.factor i)
  refine ⟨inferInstance, ?_⟩
  have hinj : Function.Injective
      (algebraMap B (integralClosure B (D.factor i))) :=
    algebraMap_injective_of_field_isFractionRing B
      (integralClosure B (D.factor i)) L (D.factor i)
  have hnf : ¬ IsField (integralClosure B (D.factor i)) := by
    intro h
    exact IsDiscreteValuationRing.not_isField B
      (isField_of_isIntegral_of_isField hinj h)
  exact ((IsDiscreteValuationRing.TFAE
    (integralClosure B (D.factor i)) hnf).out 0 2).mpr
    (show IsDedekindDomain (integralClosure B (D.factor i)) from inferInstance)

end TargetFinite

section Henselian

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

/-- Remark 15.115.1: Henselianity of the source gives a DVR source normalization. -/
@[stacks 09EM "Henselian source normalization DVR"]
theorem sourceIsDVR_of_henselian [FiniteDimensional K K1] [HenselianLocalRing A] :
    IsDiscreteValuationRing (integralClosure A K1) := by
  letI : IsDedekindDomain (integralClosure A K1) :=
    sourceIsDedekindDomain (A := A) (K := K) (K1 := K1)
  have hinj : Function.Injective (algebraMap A (integralClosure A K1)) :=
    algebraMap_injective_of_field_isFractionRing A (integralClosure A K1) K K1
  have hnf : ¬ IsField (integralClosure A K1) := by
    intro h
    exact IsDiscreteValuationRing.not_isField A
      (isField_of_isIntegral_of_isField hinj h)
  exact ((IsDiscreteValuationRing.TFAE (integralClosure A K1) hnf).out 0 2).mpr
    (show IsDedekindDomain (integralClosure A K1) from inferInstance)


end Henselian
