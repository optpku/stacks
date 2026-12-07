module

public import ReasLib.Algebra.Category.ModuleCat.Descent.UniversallyInjective
public import ReasLib.LinearAlgebra.UniversallyInjective.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

namespace ModuleCat.DescentPushforward

universe u

/-- If an algebra map has an explicit linear retraction, then scalar extension carries the
canonical descent-pushforward equalizer fork to a limiting fork. -/
theorem baseChangeIsLimit_of_retraction
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : S →ₗ[R] R) (h_r : r.comp (Algebra.linearMap R S) = LinearMap.id)
    (D : (ModuleCat.extendRestrictScalarsAdj.{u}
      (algebraMap R S)).toComonad.Coalgebra) :
    Nonempty (IsLimit (baseChangeFork (algebraMap R S) D)) := sorry

/-- If an algebra map is faithfully flat, then scalar extension carries the canonical
descent-pushforward equalizer fork to a limiting fork. -/
theorem baseChangeIsLimit_of_faithfullyFlat
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h_f : (algebraMap R S).FaithfullyFlat)
    (D : (ModuleCat.extendRestrictScalarsAdj.{u}
      (algebraMap R S)).toComonad.Coalgebra) :
    Nonempty (IsLimit (baseChangeFork (algebraMap R S) D)) := sorry

end ModuleCat.DescentPushforward


namespace ModuleCat.DescentPushforward.FaithfullyFlatCech

open TensorProduct

universe u v w w'

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type w) [AddCommGroup M] [Module R M]

/-- The augmentation of the module Čech equalizer. -/
def unit : M →ₗ[R] S ⊗[R] M := TensorProduct.mk R S M 1

/-- Insert a unit before the algebra factor. -/
def first : S ⊗[R] M →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  TensorProduct.mk R S (S ⊗[R] M) 1

/-- Insert a unit after the algebra factor. -/
def second : S ⊗[R] M →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  (unit R S M).lTensor S

@[simp] theorem unit_apply (m : M) : unit R S M m = 1 ⊗ₜ[R] m := rfl

@[simp] theorem first_tmul (s : S) (m : M) :
    first R S M (s ⊗ₜ[R] m) = 1 ⊗ₜ[R] (s ⊗ₜ[R] m) := rfl

@[simp] theorem second_tmul (s : S) (m : M) :
    second R S M (s ⊗ₜ[R] m) = s ⊗ₜ[R] (1 ⊗ₜ[R] m) := rfl

/-- Multiplication of the first two algebra factors supplies the splitting after base change. -/
def multiply : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
  (LinearMap.mul' R S).rTensor M ∘ₗ (TensorProduct.assoc R S S M).symm.toLinearMap

@[simp] theorem multiply_tmul (a b : S) (m : M) :
    multiply R S M (a ⊗ₜ[R] (b ⊗ₜ[R] m)) = (a * b) ⊗ₜ[R] m := rfl

theorem condition : (first R S M).comp (unit R S M) =
    (second R S M).comp (unit R S M) := by
  ext m
  rfl

/-- The explicit contracting identity for the base changed two-term Čech complex. -/
theorem contracting_identity :
    (multiply R S (S ⊗[R] M)).comp ((first R S M - second R S M).lTensor S) =
      LinearMap.id - ((unit R S M).lTensor S).comp (multiply R S M) := by
  ext a b m
  simp [first, second, unit, multiply]

/-- Exactness is proved by the splitting after tensoring, and faithful flat reflection. -/
theorem exact [Module.FaithfullyFlat R S] :
    Function.Exact (unit R S M) (first R S M - second R S M) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact R S
  rw [LinearMap.exact_iff, eq_comm]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change ((first R S M - second R S M).lTensor S) ((unit R S M).lTensor S x) = 0
    have h : (first R S M - second R S M).comp (unit R S M) = 0 := by
      rw [LinearMap.sub_comp, condition, sub_self]
    simpa only [LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_zero,
      LinearMap.zero_apply] using DFunLike.congr_fun (congrArg (LinearMap.lTensor S) h) x
  · intro x hx
    refine ⟨multiply R S M x, ?_⟩
    have h := DFunLike.congr_fun (contracting_identity R S M) x
    have hz : ((first R S M - second R S M).lTensor S) x = 0 := hx
    have he : x - ((unit R S M).lTensor S) (multiply R S M x) = 0 := by
      simpa only [LinearMap.comp_apply, hz, map_zero, LinearMap.sub_apply,
        LinearMap.id_apply] using h.symm
    exact (sub_eq_zero.mp he).symm

theorem unit_injective [Module.FaithfullyFlat R S] :
    Function.Injective (unit R S M) :=
  Module.FaithfullyFlat.tensorProduct_mk_injective M

/-- The image of the augmentation is precisely the equalizer of the standard two maps. -/
theorem range_unit [Module.FaithfullyFlat R S] :
    LinearMap.range (unit R S M) = LinearMap.eqLocus (first R S M) (second R S M) := by
  rw [LinearMap.eqLocus_eq_ker_sub]
  exact (LinearMap.exact_iff.mp (exact R S M)).symm

/-- Every compatible element has a unique gluing in the original module. -/
theorem existsUnique_gluing [Module.FaithfullyFlat R S] (x : S ⊗[R] M)
    (hx : first R S M x = second R S M x) :
    ∃! m : M, unit R S M m = x := by
  have hmem : x ∈ LinearMap.range (unit R S M) := by
    rw [range_unit]
    exact hx
  obtain ⟨m, hm⟩ := hmem
  exact ⟨m, hm, fun n hn => unit_injective R S M (hn.trans hm.symm)⟩

/-- The universal property of the Čech equalizer, for linear maps from any module.
The factorization is uniquely specified by its composite with the augmentation. -/
theorem existsUnique_lift [Module.FaithfullyFlat R S]
    {T : Type*} [AddCommGroup T] [Module R T] (f : T →ₗ[R] S ⊗[R] M)
    (hf : (first R S M).comp f = (second R S M).comp f) :
    ∃! l : T →ₗ[R] M, (unit R S M).comp l = f := by
  have hmem : ∀ t, f t ∈ LinearMap.range (unit R S M) := by
    intro t
    rw [range_unit]
    exact DFunLike.congr_fun hf t
  refine ⟨LinearMap.codRestrictOfInjective f (unit R S M)
    (unit_injective R S M) hmem, LinearMap.codRestrictOfInjective_comp .., ?_⟩
  intro l hl
  ext t
  apply unit_injective R S M
  simpa only [LinearMap.comp_apply, LinearMap.codRestrictOfInjective_comp_apply]
    using DFunLike.congr_fun hl t

variable {M} {N : Type w'} [AddCommGroup N] [Module R N]

theorem unit_natural (f : M →ₗ[R] N) :
    (f.lTensor S).comp (unit R S M) = (unit R S N).comp f := by
  ext m
  rfl

theorem first_natural (f : M →ₗ[R] N) :
    ((f.lTensor S).lTensor S).comp (first R S M) =
      (first R S N).comp (f.lTensor S) := by
  ext s m
  rfl

theorem second_natural (f : M →ₗ[R] N) :
    ((f.lTensor S).lTensor S).comp (second R S M) =
      (second R S N).comp (f.lTensor S) := by
  ext s m
  rfl

/-- Applying a linear map to a gluing glues the image family. -/
theorem gluing_natural (f : M →ₗ[R] N) (m : M) (x : S ⊗[R] M)
    (hm : unit R S M m = x) : unit R S N (f m) = f.lTensor S x := by
  rw [← hm]
  rfl

end ModuleCat.DescentPushforward.FaithfullyFlatCech
