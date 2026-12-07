module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Topology.Adic.Basic

/-!
# Continuity for adic topologies

@stack 07E9
@stack 07EC
-/

@[expose] public section

open scoped Topology

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace RingHom

section OpenKernel

variable [TopologicalSpace R] [IsTopologicalRing R]
variable [TopologicalSpace S] [IsTopologicalRing S]

/-- A ring homomorphism is continuous when its kernel contains an open ideal. -/
theorem continuous_of_open_ideal_le_ker (φ : R →+* S) (I : Ideal R)
    (hIopen : IsOpen (I : Set R)) (hIker : I ≤ RingHom.ker φ) :
    Continuous φ := by
  apply continuous_of_tendsto_nhds_zero φ
  intro U hU
  apply Filter.mem_of_superset (hIopen.mem_nhds I.zero_mem)
  intro x hx
  change φ x ∈ U
  have hx0 : φ x = 0 := hIker hx
  rw [hx0]
  exact mem_of_mem_nhds hU

end OpenKernel

section DiscreteTarget

variable [TopologicalSpace R] [IsTopologicalRing R]
variable [TopologicalSpace S] [IsTopologicalRing S] [DiscreteTopology S]

/-- A continuous map from an adic ring to a discrete ring kills a power of the defining ideal. -/
theorem pow_le_ker_of_continuous_to_discrete_quotient
    (I : Ideal R) (hI : IsAdic I) (φ : R →+* S) (hφ : Continuous φ) :
    ∃ n : ℕ, I ^ n ≤ RingHom.ker φ := by
  have h0 : Filter.Tendsto φ (𝓝 (0 : R)) (𝓝 (0 : S)) := by
    simpa only [map_zero] using hφ.tendsto (0 : R)
  have hpre : φ ⁻¹' ({0} : Set S) ∈ 𝓝 (0 : R) := h0 (by simp)
  obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hpre
  refine ⟨n, ?_⟩
  intro x hx
  exact Set.mem_singleton_iff.mp (hn hx)

end DiscreteTarget

/-- A ring homomorphism is adically continuous from `I` to `J` when some
power of `I` maps into `J`.  This formulation is independent of ambient
topology instances and is the canonical input for completion constructions. -/
@[stacks 07E9 "adic-continuous ring maps"]
def AdicContinuous (φ : R →+* S) (I : Ideal R) (J : Ideal S) : Prop :=
  ∃ n : ℕ, Ideal.map φ (I ^ n) ≤ J

namespace AdicContinuous

/-- Construct adic continuity from an explicit exponent. -/
theorem of (φ : R →+* S) (I : Ideal R) (J : Ideal S) (n : ℕ)
    (h : Ideal.map φ (I ^ n) ≤ J) :
    φ.AdicContinuous I J := ⟨n, h⟩

/-- Adic continuity supplies an exponent whose source-ideal power maps into
the target ideal. -/
theorem exists_pow_map_le {φ : R →+* S} {I : Ideal R} {J : Ideal S}
    (h : φ.AdicContinuous I J) :
    ∃ n : ℕ, Ideal.map φ (I ^ n) ≤ J := h

/-- Mapping the source ideal into the target ideal implies adic continuity. -/
theorem of_map_le {φ : R →+* S} {I : Ideal R} {J : Ideal S}
    (h : Ideal.map φ I ≤ J) :
    φ.AdicContinuous I J := ⟨1, by simpa using h⟩

/-- Adic continuity is preserved when the source ideal is decreased and the
target ideal is enlarged. -/
theorem mono {φ : R →+* S} {I I' : Ideal R} {J J' : Ideal S}
    (h : φ.AdicContinuous I J) (hI : I' ≤ I) (hJ : J ≤ J') :
    φ.AdicContinuous I' J' := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (Ideal.map_mono (Ideal.pow_right_mono hI n)).trans (hn.trans hJ)⟩

/-- The identity ring homomorphism is adically continuous for every ideal. -/
theorem id (I : Ideal R) :
    (RingHom.id R).AdicContinuous I I := by
  apply of_map_le
  simp

/-- A composite of adically continuous ring homomorphisms is adically
continuous. -/
theorem comp {T : Type w} [CommRing T] {φ : R →+* S} {ψ : S →+* T}
    {I : Ideal R} {J : Ideal S} {K : Ideal T}
    (hφ : φ.AdicContinuous I J) (hψ : ψ.AdicContinuous J K) :
    (ψ.comp φ).AdicContinuous I K := by
  obtain ⟨n, hn⟩ := hφ
  obtain ⟨m, hm⟩ := hψ
  refine ⟨n * m, ?_⟩
  rw [← Ideal.map_map, pow_mul, Ideal.map_pow]
  exact (Ideal.map_mono (Ideal.pow_right_mono hn m)).trans hm

/-- Adic continuity is equivalent to mapping a suitable source power into
every prescribed target power. -/
theorem iff_forall_pow (φ : R →+* S) (I : Ideal R) (J : Ideal S) :
    φ.AdicContinuous I J ↔
      ∀ m : ℕ, ∃ n : ℕ, Ideal.map φ (I ^ n) ≤ J ^ m := by
  constructor
  · rintro ⟨n, hn⟩ m
    refine ⟨n * m, ?_⟩
    rw [pow_mul, Ideal.map_pow]
    exact Ideal.pow_right_mono hn m
  · intro h
    simpa only [RingHom.AdicContinuous, pow_one] using h 1

/-- Adic continuity is equivalent to continuity for the corresponding adic
topologies. -/
-- Local instance justification (noncanonical choice): The assertion selects the explicitly supplied I-adic and J-adic topologies, not ambient canonical instances.
theorem iff_continuous (φ : R →+* S) (I : Ideal R) (J : Ideal S) :
    φ.AdicContinuous I J ↔
      (letI : TopologicalSpace R := I.adicTopology
       letI : TopologicalSpace S := J.adicTopology
       Continuous φ) := by
  letI : TopologicalSpace R := I.adicTopology
  letI : TopologicalSpace S := J.adicTopology
  constructor
  · intro h
    apply continuous_of_tendsto_nhds_zero φ
    rw [I.hasBasis_nhds_zero_adic.tendsto_iff J.hasBasis_nhds_zero_adic]
    intro m _
    obtain ⟨n, hn⟩ := (iff_forall_pow φ I J).mp h m
    exact ⟨n, trivial, Ideal.map_le_iff_le_comap.mp hn⟩
  · intro h
    have h0 : Filter.Tendsto φ (𝓝 (0 : R)) (𝓝 (0 : S)) := by
      simpa only [map_zero] using h.tendsto (0 : R)
    have hJmem : (J : Set S) ∈ 𝓝 (0 : S) := by
      rw [J.hasBasis_nhds_zero_adic.mem_iff]
      exact ⟨1, trivial, by simpa⟩
    obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.mp (h0 hJmem)
    exact ⟨n, Ideal.map_le_iff_le_comap.mpr hn⟩

/-- Topological continuity between adic topologies gives adic continuity. -/
-- Local instance justification (noncanonical choice): The hypothesis selects the explicitly supplied I-adic and J-adic topologies, not ambient canonical instances.
theorem of_continuous (φ : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : letI : TopologicalSpace R := I.adicTopology
         letI : TopologicalSpace S := J.adicTopology
         Continuous φ) :
    φ.AdicContinuous I J := by
  letI : TopologicalSpace R := I.adicTopology
  letI : TopologicalSpace S := J.adicTopology
  have h0c : ContinuousAt φ (0 : R) := h.continuousAt
  have h0' := h0c
  change Filter.Tendsto φ (𝓝 (0 : R)) (𝓝 (φ 0)) at h0'
  rw [map_zero φ] at h0'
  have hJmem : (J : Set S) ∈ 𝓝 (0 : S) := by
    rw [J.hasBasis_nhds_zero_adic.mem_iff]
    exact ⟨1, trivial, by simpa⟩
  have hpre : φ ⁻¹' (J : Set S) ∈ 𝓝 (0 : R) := h0' hJmem
  rcases I.hasBasis_nhds_zero_adic.mem_iff.mp hpre with ⟨n, -, hn⟩
  refine ⟨n, ?_⟩
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact hn hx

/-- An adically continuous map is continuous between the corresponding adic
topologies. -/
-- Local instance justification (noncanonical choice): The conclusion selects the explicitly supplied I-adic and J-adic topologies, not ambient canonical instances.
theorem continuous {φ : R →+* S} {I : Ideal R} {J : Ideal S}
    (h : φ.AdicContinuous I J) :
    letI : TopologicalSpace R := I.adicTopology
    letI : TopologicalSpace S := J.adicTopology
    Continuous φ := (iff_continuous φ I J).mp h

/-- A chosen exponent witnessing adic continuity. -/
@[stacks 07E9 "chosen exponent witnessing adic continuity"]
noncomputable def exponent {φ : R →+* S} {I : Ideal R} {J : Ideal S}
    (h : φ.AdicContinuous I J) : ℕ :=
  Classical.choose h

/-- The chosen adic-continuity exponent maps the corresponding source-ideal
power into the target ideal. -/
theorem exponent_spec {φ : R →+* S} {I : Ideal R} {J : Ideal S}
    (h : φ.AdicContinuous I J) :
    Ideal.map φ (I ^ h.exponent) ≤ J := Classical.choose_spec h

/-- Multiples of the chosen exponent map source-ideal powers into the
corresponding target-ideal powers. -/
theorem map_pow_le_pow {φ : R →+* S} {I : Ideal R} {J : Ideal S}
    (h : φ.AdicContinuous I J) (n : ℕ) :
    Ideal.map φ (I ^ (h.exponent * n)) ≤ J ^ n := by
  rw [pow_mul, Ideal.map_pow]
  exact Ideal.pow_right_mono h.exponent_spec n

/-- A ring homomorphism between the `I`-adic and `J`-adic
topologies is continuous exactly when a positive power of `I` maps into `J`. -/
-- Local instance justification (noncanonical choice): The assertion selects the explicitly supplied I-adic and J-adic topologies, not ambient canonical instances.
@[stacks 07E9]
theorem continuous_iff_exists_pos (φ : R →+* S) (I : Ideal R) (J : Ideal S) :
    (letI : TopologicalSpace R := I.adicTopology
     letI : TopologicalSpace S := J.adicTopology
     Continuous φ) ↔
      ∃ n : ℕ+, Ideal.map φ (I ^ (n : ℕ)) ≤ J := by
  rw [← iff_continuous]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨⟨n + 1, Nat.succ_pos n⟩, ?_⟩
    exact (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ n))).trans hn
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℕ), hn⟩

end AdicContinuous

end RingHom

namespace Ideal

/-- If `I ≤ J`, then the `I`-adic topology is finer than the `J`-adic topology. -/
theorem adicTopology_mono {I J : Ideal R} (hIJ : I ≤ J) :
    I.adicTopology ≤ J.adicTopology := by
  exact continuous_id_iff_le.mp
    (RingHom.AdicContinuous.of_map_le (φ := RingHom.id R) (I := I) (J := J)
      (by simpa using hIJ)).continuous

end Ideal
