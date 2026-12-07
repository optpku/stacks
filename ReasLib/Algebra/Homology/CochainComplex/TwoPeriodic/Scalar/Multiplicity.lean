module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ShortExact
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Filtration
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Scalar
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.Isomorphisms
import Lean.Elab.Tactic.Omega

/-!
# Multiplicity of Two-Periodic Scalar Endomorphism Complexes

This file records finite-length and multiplicity results for two-periodic complexes whose
first differential is zero and whose second differential is scalar multiplication.
-/

@[expose] public section

open scoped Pointwise

universe u v w

namespace Ideal.Quotient

/-- The principal quotient of `R/I`, with the same representatives, is `R/(I + (x))`. -/
def quotSMulTopEquivSupSpan {R : Type u} [CommRing R] (I : Ideal R) (x : R) :
    QuotSMulTop x (R ⧸ I) ≃ₗ[R] R ⧸ (I ⊔ Ideal.span {x}) :=
  (Submodule.quotEquivOfEq _ _ (show
    x • (⊤ : Submodule R (R ⧸ I)) = Submodule.map I.mkQ (Ideal.span {x}) from by
      rw [Ideal.Quotient.smul_top, ← Ideal.submodule_span_eq, Submodule.map_span,
        Set.image_singleton]
      rfl)).trans (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {x}))

@[simp]
theorem quotSMulTopEquivSupSpan_mk {R : Type u} [CommRing R] (I : Ideal R) (x r : R) :
    quotSMulTopEquivSupSpan I x (Submodule.Quotient.mk (Ideal.Quotient.mk I r)) =
      Ideal.Quotient.mk (I ⊔ Ideal.span {x}) r := rfl

/-- Order over a prime quotient can be computed as length over the original ring. -/
theorem ord_eq_length_sup_span {R : Type u} [CommRing R] (I : Ideal R) (x : R) :
    Ring.ord (R ⧸ I) (Ideal.Quotient.mk I x) =
      Module.length R (R ⧸ (I ⊔ Ideal.span {x})) := by
  have hspan : (Ideal.span {x}).map (Ideal.Quotient.mk I) =
      Ideal.span {Ideal.Quotient.mk I x} := by
    simp only [Ideal.map_span, Set.image_singleton]
  let Q := (R ⧸ I) ⧸ (Ideal.span {x}).map (Ideal.Quotient.mk I)
  let e : Q ≃ₐ[R] R ⧸ (I ⊔ Ideal.span {x}) :=
    { DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x}) with commutes' := fun _ => rfl }
  change Module.length (R ⧸ I) ((R ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I x}) = _
  rw [← hspan]
  calc
    Module.length (R ⧸ I) Q = Module.length R Q :=
      (Module.length_eq_of_surjective (S := R) (R := R ⧸ I) (M := Q)
        Ideal.Quotient.mk_surjective).symm
    _ = Module.length R (R ⧸ (I ⊔ Ideal.span {x})) := e.toLinearEquiv.length_eq

end Ideal.Quotient


namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R]

/-- A finite module of support dimension at most zero has finite length. -/
private theorem finiteLength_of_supportDim_le_zero
    [IsNoetherianRing R] (N : Type v) [AddCommGroup N] [Module R N]
    [Module.Finite R N] (hN : Module.supportDim R N ≤ 0) : IsFiniteLength R N := by
  let h := Module.isTorsionBySet_annihilator R N
  letI := h.module
  haveI : Ring.KrullDimLE 0 (R ⧸ Module.annihilator R N) := by
    apply Ring.krullDimLE_iff.mpr
    simpa [← Module.supportDim_eq_ringKrullDim_quotient_annihilator] using hN
  haveI : IsArtinianRing (R ⧸ Module.annihilator R N) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  haveI : IsNoetherian (R ⧸ Module.annihilator R N) N :=
    (h.semilinearMap.isNoetherian_iff_of_bijective Function.bijective_id).mp inferInstance
  haveI : IsArtinian (R ⧸ Module.annihilator R N) N := inferInstance
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance,
      (h.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr inferInstance⟩

/-- The scalar kernel is finite length when the principal quotient is zero-dimensional. -/
theorem ofZeroScalar_kernel_isFiniteLength
    [IsNoetherianRing R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) :
    IsFiniteLength R (LinearMap.lsmul R M x).ker := by
  have hxann : x ∈ Module.annihilator R (LinearMap.lsmul R M x).ker := by
    apply Module.mem_annihilator.mpr
    intro m
    apply Subtype.ext
    exact m.property
  have hsupp : Module.support R (LinearMap.lsmul R M x).ker ⊆
      Module.support R (QuotSMulTop x M) := by
    intro p hp
    rw [Module.support_quotSMulTop]
    refine ⟨Module.support_subset_of_injective _
      (Submodule.subtype_injective (LinearMap.lsmul R M x).ker) hp, ?_⟩
    exact Set.singleton_subset_iff.mpr
      (Module.annihilator_le_of_mem_support hp hxann)
  have hkerdim : Module.supportDim R (LinearMap.lsmul R M x).ker ≤ 0 := by
    apply le_trans _ hMx
    exact Order.krullDim_le_of_strictMono
      (fun p => ⟨p.val, hsupp p.property⟩) (fun _ _ h => h)
  exact finiteLength_of_supportDim_le_zero (LinearMap.lsmul R M x).ker hkerdim

/-- A zero-dimensional principal quotient of a finite module has finite length. -/
theorem ofZeroScalar_quotient_isFiniteLength
    [IsNoetherianRing R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) :
    IsFiniteLength R (QuotSMulTop x M) :=
  finiteLength_of_supportDim_le_zero _ hMx

/-- The homology of `ofZeroScalar M x` has finite length when `M` has support dimension at
most one and `M / xM` has support dimension at most zero. -/
theorem ofZeroScalar_homology_isFiniteLength
    [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hM : Module.supportDim R M ≤ 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) (i : ZMod 2) :
    IsFiniteLength R ((ofZeroScalar M x).toCochainComplex.homology i) := by
  have hquot := finiteLength_of_supportDim_le_zero (QuotSMulTop x M) hMx
  have hrange : (LinearMap.lsmul R M x).range = x • (⊤ : Submodule R M) := by
    ext m
    simp only [LinearMap.mem_range, LinearMap.lsmul_apply,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  have hker := ofZeroScalar_kernel_isFiniteLength M x hMx
  let K := (ofZeroScalar M x).toCochainComplex
  fin_cases i
  · let T := K.sc' 1 0 1
    let e := CategoryTheory.Iso.toLinearEquiv
      (K.homologyIsoSc' 1 0 1
        ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
        ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
          T.asIsoHomologyι (by rfl) ≪≫ T.moduleCatOpcyclesIso)
    apply e.symm.isFiniteLength
    change IsFiniteLength R (M ⧸ (LinearMap.lsmul R M x).range)
    rw [hrange]
    exact hquot
  · let T := K.sc' 0 1 0
    let e := CategoryTheory.Iso.toLinearEquiv
      (K.homologyIsoSc' 0 1 0
        ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
        ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
          (T.asIsoHomologyπ (by rfl)).symm ≪≫ T.moduleCatCyclesIso)
    exact e.symm.isFiniteLength hker

/-- The quotient-length-minus-kernel-length expression for scalar multiplication. -/
noncomputable def scalarQuotientKernelLength (M : Type v) [AddCommGroup M] [Module R M]
    (x : R) : ℤ :=
  ((Module.length R (QuotSMulTop x M)).toNat : ℤ) -
    ((Module.length R (LinearMap.lsmul R M x).ker).toNat : ℤ)

private theorem scalarEuler_congr {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (x : R) : scalarQuotientKernelLength M x = scalarQuotientKernelLength N x := by
  have hk : Submodule.map e.toLinearMap (LinearMap.lsmul R M x).ker =
      (LinearMap.lsmul R N x).ker := by
    ext n
    constructor
    · rintro ⟨m, hm, rfl⟩
      change x • e m = 0
      simpa only [LinearMap.lsmul_apply, e.map_smul, e.map_zero] using congrArg e hm
    · intro hn
      refine ⟨e.symm n, ?_, e.apply_symm_apply n⟩
      change x • e.symm n = 0
      simpa only [LinearMap.lsmul_apply, e.symm.map_smul, e.symm.map_zero] using congrArg e.symm hn
  let ek := (e.submoduleMap (LinearMap.lsmul R M x).ker).trans (LinearEquiv.ofEq _ _ hk)
  unfold scalarQuotientKernelLength
  rw [(QuotSMulTop.congr x e).length_eq, ek.length_eq]

/-- For an injective scalar action the kernel contribution vanishes. -/
theorem scalarQuotientKernelLength_of_isSMulRegular
    (M : Type v) [AddCommGroup M] [Module R M] (x : R) (hx : IsSMulRegular M x) :
    scalarQuotientKernelLength M x = ((Module.length R (QuotSMulTop x M)).toNat : ℤ) := by
  have hk : Module.length R (LinearMap.lsmul R M x).ker = 0 := by
    rw [(isSMulRegular_iff_ker_lsmul_eq_bot M x).mp hx]
    exact Module.length_eq_zero
  unfold scalarQuotientKernelLength
  rw [hk]
  simp

private abbrev scalarComplex (M : Type v) [AddCommGroup M] [Module R M] (x : R) :
    CochainComplex (ModuleCat.{v} R) (ZMod 2) :=
  (ofZeroScalar M x).toCochainComplex

private theorem scalarComplex_homology_isFiniteLength
    [IsNoetherianRing R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) (i : ZMod 2) :
    IsFiniteLength R ((scalarComplex M x).homology i) := by
  have hquot := ofZeroScalar_quotient_isFiniteLength M x hMx
  have hker := ofZeroScalar_kernel_isFiniteLength M x hMx
  have hrange : (LinearMap.lsmul R M x).range = x • (⊤ : Submodule R M) := by
    ext m
    simp only [LinearMap.mem_range, LinearMap.lsmul_apply,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  let K := scalarComplex M x
  fin_cases i
  · let T := K.sc' 1 0 1
    let e := CategoryTheory.Iso.toLinearEquiv
      (K.homologyIsoSc' 1 0 1
        ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
        ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
          T.asIsoHomologyι (by rfl) ≪≫ T.moduleCatOpcyclesIso)
    apply e.symm.isFiniteLength
    change IsFiniteLength R (M ⧸ (LinearMap.lsmul R M x).range)
    rw [hrange]
    exact hquot
  · let T := K.sc' 0 1 0
    let e := CategoryTheory.Iso.toLinearEquiv
      (K.homologyIsoSc' 0 1 0
        ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
        ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
          (T.asIsoHomologyπ (by rfl)).symm ≪≫ T.moduleCatCyclesIso)
    exact e.symm.isFiniteLength hker

private theorem pure_multiplicity_eq_scalarEuler
    [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) :
    CochainComplex.multiplicity (scalarComplex M x)
      (scalarComplex_homology_isFiniteLength M x hMx 0)
      (scalarComplex_homology_isFiniteLength M x hMx 1) = scalarQuotientKernelLength M x := by
  let K := scalarComplex M x
  have hrange : (LinearMap.lsmul R M x).range = x • (⊤ : Submodule R M) := by
    ext m
    simp only [LinearMap.mem_range, LinearMap.lsmul_apply,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  let T₀ := K.sc' 1 0 1
  let e₀ := (CategoryTheory.Iso.toLinearEquiv
    (K.homologyIsoSc' 1 0 1
      ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
      ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
        T₀.asIsoHomologyι (by rfl) ≪≫ T₀.moduleCatOpcyclesIso)).trans
          (Submodule.quotEquivOfEq _ _ hrange)
  let T₁ := K.sc' 0 1 0
  let e₁ := CategoryTheory.Iso.toLinearEquiv
    (K.homologyIsoSc' 0 1 0
      ((ComplexShape.up (ZMod 2)).prev_eq' (by decide))
      ((ComplexShape.up (ZMod 2)).next_eq' (by decide)) ≪≫
        (T₁.asIsoHomologyπ (by rfl)).symm ≪≫ T₁.moduleCatCyclesIso)
  unfold CochainComplex.multiplicity
  rw [e₀.length_eq, e₁.length_eq]
  rfl

private theorem multiplicity_eq_scalarEuler
    [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hM : Module.supportDim R M ≤ 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) :
    (ofZeroScalar M x).multiplicity
      (ofZeroScalar_homology_isFiniteLength M x hM hMx 0)
      (ofZeroScalar_homology_isFiniteLength M x hM hMx 1) = scalarQuotientKernelLength M x := by
  exact pure_multiplicity_eq_scalarEuler M x hMx

private theorem scalarEuler_eq_zero_of_finiteLength
    (M : Type v) [AddCommGroup M] [Module R M] (x : R)
    (hM : IsFiniteLength R M) : scalarQuotientKernelLength M x = 0 := by
  let f := LinearMap.lsmul R M x
  have hk := hM.of_injective (Submodule.subtype_injective f.ker)
  have hr := hM.of_injective (Submodule.subtype_injective f.range)
  have hq := hM.of_surjective (Submodule.mkQ_surjective f.range)
  have h₁ := Module.length_eq_add_of_exact f.ker.subtype f.rangeRestrict
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict _)
    (by rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
  have h₂ := Module.length_eq_add_of_exact f.range.subtype f.range.mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
  have hrange : f.range = x • (⊤ : Submodule R M) := by
    ext m
    simp only [f, LinearMap.mem_range, LinearMap.lsmul_apply,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  have he := (Submodule.quotEquivOfEq _ _ hrange).length_eq
  have h₁n := congrArg ENat.toNat h₁
  have h₂n := congrArg ENat.toNat h₂
  rw [ENat.toNat_add (Module.length_ne_top_iff.mpr hk) (Module.length_ne_top_iff.mpr hr)] at h₁n
  rw [ENat.toNat_add (Module.length_ne_top_iff.mpr hr) (Module.length_ne_top_iff.mpr hq), he] at h₂n
  change (Module.length R M).toNat = (Module.length R f.ker).toNat +
    (Module.length R f.range).toNat at h₁n
  change (Module.length R M).toNat = (Module.length R f.range).toNat +
    (Module.length R (QuotSMulTop x M)).toNat at h₂n
  have hn : (Module.length R (QuotSMulTop x M)).toNat = (Module.length R f.ker).toNat := by omega
  unfold scalarQuotientKernelLength
  rw [hn]
  change ((Module.length R f.ker).toNat : ℤ) - ((Module.length R f.ker).toNat : ℤ) = 0
  exact sub_self _

private def scalarMap {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (x : R) (f : M →ₗ[R] N) :
    scalarComplex M x ⟶ scalarComplex N x :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom f) (by
    intro i
    fin_cases i
    · change ModuleCat.ofHom f ≫ 0 = 0 ≫ ModuleCat.ofHom f
      simp
    · change ModuleCat.ofHom f ≫ ModuleCat.ofHom (LinearMap.lsmul R N x) =
        ModuleCat.ofHom (LinearMap.lsmul R M x) ≫ ModuleCat.ofHom f
      ext m
      exact (f.map_smul x m).symm)

private theorem scalarEuler_eq_add
    [IsLocalRing R] [IsNoetherianRing R]
    (A B C : Type v) [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module.Finite R C]
    (x : R) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hqA : Module.supportDim R (QuotSMulTop x A) ≤ 0)
    (hqB : Module.supportDim R (QuotSMulTop x B) ≤ 0)
    (hqC : Module.supportDim R (QuotSMulTop x C) ≤ 0) :
    scalarQuotientKernelLength B x = scalarQuotientKernelLength A x + scalarQuotientKernelLength C x := by
  let S : ShortComplex (CochainComplex (ModuleCat.{v} R) (ZMod 2)) :=
    { X₁ := scalarComplex A x
      X₂ := scalarComplex B x
      X₃ := scalarComplex C x
      f := scalarMap x f
      g := scalarMap x g
      zero := by
        ext i a
        exact (hfg (f a)).mpr ⟨a, rfl⟩ }
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    exact ModuleCat.shortComplex_shortExact _ hfg hf hg
  have he := hS.multiplicity_eq_add
    (scalarComplex_homology_isFiniteLength A x hqA 0)
    (scalarComplex_homology_isFiniteLength A x hqA 1)
    (scalarComplex_homology_isFiniteLength B x hqB 0)
    (scalarComplex_homology_isFiniteLength B x hqB 1)
    (scalarComplex_homology_isFiniteLength C x hqC 0)
    (scalarComplex_homology_isFiniteLength C x hqC 1)
  change CochainComplex.multiplicity (scalarComplex B x) _ _ =
    CochainComplex.multiplicity (scalarComplex A x) _ _ + CochainComplex.multiplicity (scalarComplex C x) _ _ at he
  rw [pure_multiplicity_eq_scalarEuler B x hqB, pure_multiplicity_eq_scalarEuler A x hqA,
    pure_multiplicity_eq_scalarEuler C x hqC] at he
  exact he

/-- The scalar quotient/kernel length difference is the sum of the generic local lengths
weighted by the orders on the prime quotients. The proof is induction on a prime filtration. -/
theorem scalarQuotientKernelLength_eq_sum
    [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hM : Module.supportDim R M ≤ 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0)
    {t : ℕ} (q : Fin t → PrimeSpectrum R) (hq : Function.Injective q)
    (hq_ne : ∀ i, q i ≠ IsLocalRing.closedPoint R)
    (hsupport : Module.support R M = Set.insert (IsLocalRing.closedPoint R) (Set.range q)) :
    scalarQuotientKernelLength M x = ∑ i,
      ((Ring.ord (R ⧸ (q i).asIdeal) (Ideal.Quotient.mk (q i).asIdeal x)).toNat : ℤ) *
      ((Module.length (Localization.AtPrime (q i).asIdeal)
        (LocalizedModule.AtPrime (q i).asIdeal M)).toNat : ℤ) := by
  classical
  have hqmem (i) : q i ∈ Module.support R M := by rw [hsupport]; exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
  have hcmem : IsLocalRing.closedPoint R ∈ Module.support R M := by rw [hsupport]; exact Set.mem_insert _ _
  have hqmin (i) : Minimal (· ∈ Module.support R M) (q i) := by
    rcases Order.krullDim_le_one_iff.mp hM ⟨q i, hqmem i⟩ with hmin | hmax
    · exact ⟨hqmem i, fun p hp hpi => hmin (show (⟨p, hp⟩ : Module.support R M) ≤ ⟨q i, hqmem i⟩ from hpi)⟩
    · exact (hq_ne i (le_antisymm le_top (hmax
        (show (⟨q i, hqmem i⟩ : Module.support R M) ≤ ⟨IsLocalRing.closedPoint R, hcmem⟩ from (show q i ≤ IsLocalRing.closedPoint R from le_top))))).elim
  have hqd (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N]
      (hs : Module.support R N ⊆ Module.support R M) :
      Module.supportDim R (QuotSMulTop x N) ≤ 0 := by
    have hs' : Module.support R (QuotSMulTop x N) ⊆ Module.support R (QuotSMulTop x M) := by
      simp only [Module.support_quotSMulTop]
      exact fun p hp => ⟨hs hp.1, hp.2⟩
    exact (Order.krullDim_le_of_strictMono (fun p => ⟨p.val, hs' p.property⟩)
      (fun _ _ h => h)).trans hMx
  let P := fun (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N] =>
    Module.support R N ⊆ Module.support R M →
      (scalarQuotientKernelLength N x = ∑ i,
        ((Ring.ord (R ⧸ (q i).asIdeal) (Ideal.Quotient.mk (q i).asIdeal x)).toNat : ℤ) *
        ((Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal N)).toNat : ℤ)) ∧
      ∀ i, Module.length (Localization.AtPrime (q i).asIdeal)
        (LocalizedModule.AtPrime (q i).asIdeal N) ≠ ⊤
  have hP : P M := by
    apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
      (inferInstance : Module.Finite R M) (motive := P)
    · intro N _ _ _ _ hs
      constructor
      · simp [scalarQuotientKernelLength, Module.length_eq_zero]
      · intro i
        simp [Module.length_eq_zero]
    · intro N _ _ _ p e hs
      have hpN : p ∈ Module.support R N := by
        rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
        exact fun _ hp => hp
      have hpM := hs hpN
      rw [hsupport] at hpM
      rcases Set.mem_insert_iff.mp hpM with hp | ⟨j, hp⟩
      · have hz (i) : Module.length (Localization.AtPrime (q i).asIdeal)
            (LocalizedModule.AtPrime (q i).asIdeal N) = 0 := by
          have hnot : q i ∉ Module.support R N := by
            rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
            intro hle
            rw [hp] at hle
            exact hq_ne i (le_antisymm le_top hle)
          letI := Module.notMem_support_iff.mp hnot
          exact Module.length_eq_zero
        have hf : IsFiniteLength R (R ⧸ p.asIdeal) := by
          haveI : p.asIdeal.IsMaximal := by rw [hp]; exact IsLocalRing.maximalIdeal.isMaximal R
          haveI : IsSimpleModule R (R ⧸ p.asIdeal) := isSimpleModule_iff_isCoatom.mpr (inferInstance : p.asIdeal.IsMaximal).out
          exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
        constructor
        · rw [scalarEuler_eq_zero_of_finiteLength N x (e.symm.isFiniteLength hf)]
          simp [hz]
        · intro i
          rw [hz i]
          exact ENat.zero_ne_top
      · subst p
        let p := q j
        have hxnot : x ∉ p.asIdeal := by
          intro hxp
          have hpQ : p ∈ Module.support R (QuotSMulTop x N) := by
            rw [Module.support_quotSMulTop]
            exact ⟨hpN, Set.singleton_subset_iff.mpr hxp⟩
          have hlt : p < IsLocalRing.closedPoint R := lt_of_le_of_ne le_top (hq_ne j)
          have hpos : 0 < Module.supportDim R (QuotSMulTop x N) :=
            Order.krullDim_pos_iff.mpr ⟨⟨p, hpQ⟩,
              ⟨IsLocalRing.closedPoint R, Module.mem_support_mono le_top hpQ⟩, hlt⟩
          exact (not_lt_of_ge (hqd N hs)) hpos
        have hxreg : IsSMulRegular (R ⧸ p.asIdeal) x := by
          intro a b hab
          change Ideal.Quotient.mk p.asIdeal x * a = Ideal.Quotient.mk p.asIdeal x * b at hab
          exact mul_left_cancel₀ (fun hzero => hxnot (Ideal.Quotient.eq_zero_iff_mem.mp hzero)) hab
        have hk : Module.length R (LinearMap.lsmul R (R ⧸ p.asIdeal) x).ker = 0 := by
          rw [(isSMulRegular_iff_ker_lsmul_eq_bot _ _).mp hxreg]
          exact Module.length_eq_zero
        have heuler : scalarQuotientKernelLength N x =
            ((Ring.ord (R ⧸ (q j).asIdeal) (Ideal.Quotient.mk (q j).asIdeal x)).toNat : ℤ) := by
          rw [scalarEuler_congr e x, scalarQuotientKernelLength, hk]
          rw [(Ideal.Quotient.quotSMulTopEquivSupSpan p.asIdeal x).length_eq,
            ← Ideal.Quotient.ord_eq_length_sup_span]
          simp only [ENat.toNat_zero, Nat.cast_zero, sub_zero]
          rfl
        have hz (i) : Module.length (Localization.AtPrime (q i).asIdeal)
            (LocalizedModule.AtPrime (q i).asIdeal N) = if i = j then 1 else 0 := by
          by_cases hij : i = j
          · subst i
            rw [if_pos rfl, Module.PrimeFiltration.length_localized_eq_of_equiv _ e]
            exact Module.PrimeFiltration.localized_prime_quotient_length p
          · rw [if_neg hij]
            have hnot : q i ∉ Module.support R N := by
              rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
              intro hle
              have hle' : q j ≤ q i := by
                change (q j).asIdeal ≤ (q i).asIdeal
                exact hle
              have heq : q j = q i := le_antisymm hle' ((hqmin i).le_of_le (hqmem j) hle')
              exact hij (hq heq.symm)
            letI := Module.notMem_support_iff.mp hnot
            exact Module.length_eq_zero
        constructor
        · rw [heuler]
          simp [hz, apply_ite]
        · intro i
          rw [hz i]
          split_ifs <;> simp
    · intro A _ _ _ B _ _ _ C _ _ _ f g hf hg hfg ihA ihC hsB
      have hsA := (Module.support_subset_of_injective f hf).trans hsB
      have hsC := (Module.support_subset_of_surjective g hg).trans hsB
      obtain ⟨heA, hfA⟩ := ihA hsA
      obtain ⟨heC, hfC⟩ := ihC hsC
      have hloc (i) :
          Module.length (Localization.AtPrime (q i).asIdeal) (LocalizedModule.AtPrime (q i).asIdeal B) =
          Module.length (Localization.AtPrime (q i).asIdeal) (LocalizedModule.AtPrime (q i).asIdeal A) +
          Module.length (Localization.AtPrime (q i).asIdeal) (LocalizedModule.AtPrime (q i).asIdeal C) :=
        Module.length_eq_add_of_exact (LocalizedModule.map _ f) (LocalizedModule.map _ g)
          (LocalizedModule.map_injective _ _ hf) (LocalizedModule.map_surjective _ _ hg)
          (LocalizedModule.map_exact _ f g hfg)
      constructor
      · rw [scalarEuler_eq_add A B C x f g hf hg hfg
          (hqd A hsA) (hqd B hsB) (hqd C hsC), heA, heC,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hloc i, ENat.toNat_add (hfA i) (hfC i), Nat.cast_add, mul_add]
      · intro i
        rw [hloc i]
        exact ne_of_lt (ENat.add_lt_top.mpr ⟨(hfA i).lt_top, (hfC i).lt_top⟩)
  exact (hP (fun _ hp => hp)).1


/-- For a regular scalar the multiplicity is the principal quotient length. -/
theorem multiplicity_ofZeroScalar_of_isSMulRegular
    [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hM : Module.supportDim R M ≤ 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0) (hx : IsSMulRegular M x) :
    (ofZeroScalar M x).multiplicity
      (ofZeroScalar_homology_isFiniteLength M x hM hMx 0)
      (ofZeroScalar_homology_isFiniteLength M x hM hMx 1) =
        ((Module.length R (QuotSMulTop x M)).toNat : ℤ) := by
  rw [multiplicity_eq_scalarEuler M x hM hMx]
  exact scalarQuotientKernelLength_of_isSMulRegular M x hx

/-- If the support of a finite module consists of the closed point and finitely many distinct
nonclosed primes, the multiplicity of its zero-scalar complex is the sum of the scalar orders
at those primes weighted by the corresponding localized lengths. -/
theorem multiplicity_ofZeroScalar_eq_sum
    [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hM : Module.supportDim R M ≤ 1)
    (hMx : Module.supportDim R (QuotSMulTop x M) ≤ 0)
    {t : ℕ} (q : Fin t → PrimeSpectrum R) (hq : Function.Injective q)
    (hq_ne_closedPoint : ∀ i, q i ≠ IsLocalRing.closedPoint R)
    (hsupport : Module.support R M =
      Set.insert (IsLocalRing.closedPoint R) (Set.range q)) :
    (ofZeroScalar M x).multiplicity
        (ofZeroScalar_homology_isFiniteLength M x hM hMx 0)
        (ofZeroScalar_homology_isFiniteLength M x hM hMx 1) =
      ∑ i, ((Ring.ord (R ⧸ (q i).asIdeal)
          (Ideal.Quotient.mk (q i).asIdeal x)).toNat : ℤ) *
        ((Module.length (Localization.AtPrime (q i).asIdeal)
          (LocalizedModule.AtPrime (q i).asIdeal M)).toNat : ℤ) := by
  rw [multiplicity_eq_scalarEuler M x hM hMx]
  exact scalarQuotientKernelLength_eq_sum M x hM hMx q hq hq_ne_closedPoint hsupport

end CategoryTheory.TwoPeriodicEndomorphism
