module

public import ReasLib.RingTheory.Localization.TotalQuotient.Algebra
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Unramified.LocalStructure
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.ZeroDivisor

/-!
# The canonical comparison for total quotient rings

For a flat algebra `S` over `R`, construct the canonical map
`Q(R) ⊗[R] S → Q(S)`. It is injective without reducedness assumptions.
For a quasi-finite flat algebra, finitely many minimal primes and no embedded
weakly associated primes in the base suffice for bijectivity. The argument uses
prime avoidance and incomparability of primes, and retains nilpotents throughout.
-/

@[expose] public section

universe u v

open scoped TensorProduct nonZeroDivisors

namespace Localization

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- The comparison determined by the two structure maps, for any flat algebra. -/
noncomputable def totalQuotientBaseChange :
    totalQuotientRing R ⊗[R] S →ₐ[R] totalQuotientRing S :=
  Algebra.TensorProduct.productMap totalQuotientAlgMap
    (IsScalarTower.toAlgHom R S (totalQuotientRing S))

/-- The comparison on pure tensors. -/
@[simp] theorem totalQuotientBaseChange_tmul (q : totalQuotientRing R) (s : S) :
    totalQuotientBaseChange (q ⊗ₜ[R] s) =
      totalQuotientAlgMap q * algebraMap S (totalQuotientRing S) s := rfl

/-- The comparison on the right structure map. -/
@[simp] theorem totalQuotientBaseChange_one_tmul (s : S) :
    totalQuotientBaseChange ((1 : totalQuotientRing R) ⊗ₜ[R] s) =
      algebraMap S (totalQuotientRing S) s := by
  simp

/-- The comparison on the left structure map. -/
@[simp] theorem totalQuotientBaseChange_tmul_one (q : totalQuotientRing R) :
    totalQuotientBaseChange (q ⊗ₜ[R] (1 : S)) =
      totalQuotientAlgMap (S := S) q := by
  simp

/-- Base-ring elements obey the prescribed structure map. -/
@[simp] theorem totalQuotientBaseChange_algebraMap_tmul (r : R) (s : S) :
    totalQuotientBaseChange (algebraMap R (totalQuotientRing R) r ⊗ₜ[R] s) =
      algebraMap S (totalQuotientRing S) (algebraMap R S r * s) := by
  rw [totalQuotientBaseChange_tmul, totalQuotientAlgMap_apply,
    IsScalarTower.algebraMap_apply R S (totalQuotientRing S), map_mul]

-- Select the standard right tensor algebra only within the following proofs and statements.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- No information, including nilpotents, is lost by the canonical comparison. -/
theorem totalQuotientBaseChange_injective :
    Function.Injective (totalQuotientBaseChange (R := R) (S := S)) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Algebra.algebraMapSubmonoid S (nonZeroDivisors R))
    (totalQuotientRing R ⊗[R] S)
    (totalQuotientBaseChange (R := R) (S := S)).toRingHom
  intro s hs
  change totalQuotientBaseChange ((1 : totalQuotientRing R) ⊗ₜ[R] s) = 0 at hs
  rw [totalQuotientBaseChange_one_tmul] at hs
  have hs0 : s = 0 := by
    apply IsFractionRing.injective S (totalQuotientRing S)
    simpa only [map_zero] using hs
  simp [hs0]

omit [Module.Flat R S] in
/-- Denominators from the base are already units before applying the comparison. -/
theorem totalQuotientBaseChange_base_isUnit (r : nonZeroDivisors R) :
    IsUnit ((1 : totalQuotientRing R) ⊗ₜ[R] algebraMap R S r) := by
  exact IsLocalization.map_units (totalQuotientRing R ⊗[R] S)
    (⟨algebraMap R S r, Algebra.mem_algebraMapSubmonoid_of_mem r⟩ :
      Algebra.algebraMapSubmonoid S (nonZeroDivisors R))

/-- Every target denominator has unit image after applying the comparison. -/
theorem totalQuotientBaseChange_denominator_isUnit (s : nonZeroDivisors S) :
    IsUnit (totalQuotientBaseChange ((1 : totalQuotientRing R) ⊗ₜ[R] (s : S))) := by
  rw [totalQuotientBaseChange_one_tmul]
  exact IsLocalization.map_units (totalQuotientRing S) s

/-- A sufficient criterion for bijectivity, expressed solely in terms of denominators.
This is a reduction lemma, not a replacement for proving the criterion for étale charts. -/
theorem totalQuotientBaseChange_bijective_of_isUnit
    (h : ∀ s : nonZeroDivisors S,
      IsUnit ((1 : totalQuotientRing R) ⊗ₜ[R] (s : S))) :
    Function.Bijective (totalQuotientBaseChange (R := R) (S := S)) := by
  let g : totalQuotientRing S →+* totalQuotientRing R ⊗[R] S :=
    IsLocalization.lift (M := nonZeroDivisors S) (S := totalQuotientRing S)
      (g := Algebra.TensorProduct.includeRight.toRingHom) h
  have hg : (totalQuotientBaseChange (R := R) (S := S)).toRingHom.comp g =
      RingHom.id (totalQuotientRing S) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors S)
    ext s
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [show g (algebraMap S (totalQuotientRing S) s) =
      (1 : totalQuotientRing R) ⊗ₜ[R] s from IsLocalization.lift_eq (M := nonZeroDivisors S)
        (S := totalQuotientRing S)
        (g := (Algebra.TensorProduct.includeRight :
          S →ₐ[R] totalQuotientRing R ⊗[R] S).toRingHom) h s]
    exact totalQuotientBaseChange_one_tmul s
  exact ⟨totalQuotientBaseChange_injective,
    fun q ↦ ⟨g q, DFunLike.congr_fun hg q⟩⟩

/-- With finitely many minimal primes and no embedded weakly associated primes,
a prime disjoint from the nonzerodivisors is minimal. -/
theorem totalQuotientBaseChange_minimal_of_disjoint
    (hfinite : (minimalPrimes R).Finite)
    (hweak : weaklyAssociatedPrimes R R ⊆ minimalPrimes R)
    (p : Ideal R) [p.IsPrime]
    (hd : Disjoint (p : Set R) (nonZeroDivisors R)) : p ∈ minimalPrimes R := by
  have hsub : (p : Set R) ⊆ ⋃ q ∈ minimalPrimes R, (q : Set R) := by
    intro r hr
    have hn : r ∉ nonZeroDivisors R := fun hn ↦ Set.disjoint_left.mp hd hr hn
    obtain ⟨m, hm, hm0⟩ := notMem_nonZeroDivisors_iff_left.mp hn
    have hw : r ∈ ⋃ q ∈ weaklyAssociatedPrimes R R, (q : Set R) := by
      rw [weaklyAssociatedPrimes.biUnion_eq_zero_divisors]
      exact ⟨m, hm0, hm⟩
    obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨q, hweak hq, hrq⟩
  obtain ⟨q, hq, hpq⟩ := (Ideal.subset_union_prime_finite hfinite
    (f := id) ⊥ ⊥ (fun q hq _ _ ↦ hq.isPrime)).mp hsub
  have heq : p = q := hpq.antisymm (hq.2 ⟨inferInstance, bot_le⟩ hpq)
  exact heq.symm ▸ hq

omit [Module.Flat R S] in
/-- For quasi-finite base change, all target denominators are already units
in the tensor product. Only the base needs the finiteness and weak-assassin hypotheses. -/
theorem totalQuotientBaseChange_isUnit_of_quasiFinite [Algebra.QuasiFinite R S]
    (hfinite : (minimalPrimes R).Finite)
    (hweak : weaklyAssociatedPrimes R R ⊆ minimalPrimes R)
    (s : nonZeroDivisors S) :
    IsUnit ((1 : totalQuotientRing R) ⊗ₜ[R] (s : S)) := by
  classical
  by_contra hn
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal
    (Ideal.span {((1 : totalQuotientRing R) ⊗ₜ[R] (s : S))})
    (Ideal.span_singleton_eq_top.not.mpr hn)
  letI : P.IsMaximal := hP
  let Q : Ideal S := P.comap Algebra.TensorProduct.includeRight
  letI : Q.IsPrime := Ideal.IsPrime.comap _
  have hp : Q.under R ∈ minimalPrimes R := by
    apply totalQuotientBaseChange_minimal_of_disjoint hfinite hweak
    apply Set.disjoint_left.mpr
    intro r hr hnzd
    exact Ideal.notMem_of_isUnit P (totalQuotientBaseChange_base_isUnit
      (S := S) ⟨r, hnzd⟩) hr
  have hQ : Q ∈ minimalPrimes S := by
    refine ⟨⟨inferInstance, bot_le⟩, ?_⟩
    intro q hq hqQ
    letI : q.IsPrime := hq.1
    have heq : q.under R = Q.under R :=
      (Ideal.comap_mono hqQ).antisymm (hp.2 ⟨inferInstance, bot_le⟩
        (Ideal.comap_mono hqQ))
    exact (Algebra.QuasiFinite.eq_of_le_of_under_eq q Q hqQ heq).ge
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ)
    (hle (Ideal.subset_span (Set.mem_singleton _))) s.property

/-- Total quotient rings commute with flat quasi-finite base change under the
finite-component, no-embedded-weak-prime condition on the base. -/
theorem totalQuotientBaseChange_bijective_of_quasiFinite [Algebra.QuasiFinite R S]
    (hfinite : (minimalPrimes R).Finite)
    (hweak : weaklyAssociatedPrimes R R ⊆ minimalPrimes R) :
    Function.Bijective (totalQuotientBaseChange (R := R) (S := S)) :=
  totalQuotientBaseChange_bijective_of_isUnit
    (totalQuotientBaseChange_isUnit_of_quasiFinite hfinite hweak)

/-- The étale chart case of the canonical total quotient base change calculation. -/
theorem totalQuotientBaseChange_bijective_of_etale [Algebra.Etale R S]
    (hfinite : (minimalPrimes R).Finite)
    (hweak : weaklyAssociatedPrimes R R ⊆ minimalPrimes R) :
    Function.Bijective (totalQuotientBaseChange (R := R) (S := S)) :=
  totalQuotientBaseChange_bijective_of_quasiFinite hfinite hweak

/-- The canonical equivalence. Its inverse is the localization lift of the right
structure map, rather than a choice of preimages of a bijection. -/
noncomputable def totalQuotientBaseChangeEquiv [Algebra.QuasiFinite R S]
    (hfinite : (minimalPrimes R).Finite)
    (hweak : weaklyAssociatedPrimes R R ⊆ minimalPrimes R) :
    totalQuotientRing R ⊗[R] S ≃ₐ[R] totalQuotientRing S :=
  { totalQuotientBaseChange with
    invFun := IsLocalization.lift (M := nonZeroDivisors S)
      (S := totalQuotientRing S)
      (g := (Algebra.TensorProduct.includeRight :
        S →ₐ[R] totalQuotientRing R ⊗[R] S).toRingHom)
      (totalQuotientBaseChange_isUnit_of_quasiFinite hfinite hweak)
    left_inv := by
      intro x
      apply totalQuotientBaseChange_injective (R := R) (S := S)
      have h : (totalQuotientBaseChange (R := R) (S := S)).toRingHom.comp
          (IsLocalization.lift (M := nonZeroDivisors S) (S := totalQuotientRing S)
            (g := (Algebra.TensorProduct.includeRight :
              S →ₐ[R] totalQuotientRing R ⊗[R] S).toRingHom)
            (totalQuotientBaseChange_isUnit_of_quasiFinite hfinite hweak)) =
          RingHom.id (totalQuotientRing S) := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors S)
        ext s
        simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.lift_eq]
        exact totalQuotientBaseChange_one_tmul s
      exact DFunLike.congr_fun h (totalQuotientBaseChange x)
    right_inv := by
      intro x
      have h : (totalQuotientBaseChange (R := R) (S := S)).toRingHom.comp
          (IsLocalization.lift (M := nonZeroDivisors S) (S := totalQuotientRing S)
            (g := (Algebra.TensorProduct.includeRight :
              S →ₐ[R] totalQuotientRing R ⊗[R] S).toRingHom)
            (totalQuotientBaseChange_isUnit_of_quasiFinite hfinite hweak)) =
          RingHom.id (totalQuotientRing S) := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors S)
        ext s
        simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.lift_eq]
        exact totalQuotientBaseChange_one_tmul s
      exact DFunLike.congr_fun h x }

/-- The equivalence has exactly the previously constructed forward map. -/
@[simp] theorem totalQuotientBaseChangeEquiv_apply [Algebra.QuasiFinite R S]
    (hfinite : (minimalPrimes R).Finite)
    (hweak : weaklyAssociatedPrimes R R ⊆ minimalPrimes R)
    (x : totalQuotientRing R ⊗[R] S) :
    totalQuotientBaseChangeEquiv hfinite hweak x = totalQuotientBaseChange x := rfl

/-- The inverse equivalence on a target base-ring element. -/
@[simp] theorem totalQuotientBaseChangeEquiv_symm_algebraMap [Algebra.QuasiFinite R S]
    (hfinite : (minimalPrimes R).Finite)
    (hweak : weaklyAssociatedPrimes R R ⊆ minimalPrimes R) (s : S) :
    (totalQuotientBaseChangeEquiv (S := S) hfinite hweak).symm
      (algebraMap S (totalQuotientRing S) s) = (1 : totalQuotientRing R) ⊗ₜ[R] s := by
  apply (totalQuotientBaseChangeEquiv (S := S) hfinite hweak).injective
  rw [AlgEquiv.apply_symm_apply, totalQuotientBaseChangeEquiv_apply,
    totalQuotientBaseChange_one_tmul]

end Localization
