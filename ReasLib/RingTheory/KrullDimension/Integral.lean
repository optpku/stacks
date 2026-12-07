module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.Ideal.GoingUp.Incomparability
public import ReasLib.RingTheory.KrullDimension.Maps
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Krull Dimension of Integral Ring Maps

This file records the invariance of ring Krull dimension under injective integral maps.  The
primary statement is formulated for an explicit `RingHom`; the algebra-map form is retained as
an ergonomic companion for the common typeclass-driven use case.
-/

universe u v

namespace RingHom.IsIntegral

/-- An integral homomorphism of commutative rings does not increase ring Krull dimension. -/
@[stacks 00OJ "map-level integral dimension inequality"]
theorem ringKrullDim_le
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (h_integral : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let F : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap f
  have hmono : Monotone F := fun _ _ h ↦ Ideal.comap_mono h
  have hfiber : ∀ p : PrimeSpectrum R, Order.krullDim (F ⁻¹' {p}) ≤ 0 := by
    intro p
    rw [Order.krullDim_nonpos_iff_forall_isMax]
    intro q
    intro q' hqq'
    by_contra hnot
    have hne : q ≠ q' := fun heq ↦ hnot (heq ▸ le_rfl)
    have hne' : q.val ≠ q'.val := fun heq ↦ hne (Subtype.ext heq)
    exact (PrimeSpectrum.incompRel_of_comap_eq_of_isIntegral h_integral hne'
      (q.property.trans q'.property.symm)).1
      (show q.val ≤ q'.val from hqq')
  have h := Order.krullDim_le_of_krullDim_preimage_le' F hmono hfiber
  simpa [F, ringKrullDim] using h

/-- An injective integral homomorphism of commutative rings preserves ring Krull dimension. -/
@[stacks 00OK "map-level integral dimension equality"]
theorem ringKrullDim_eq_of_injective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (h_integral : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R = ringKrullDim S := by
  apply le_antisymm
  · letI : Algebra R S := f.toAlgebra
    letI : Algebra.IsIntegral R S := ⟨h_integral⟩
    have hker : RingHom.ker f = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot f).mp hinj
    have hsurj : Function.Surjective (PrimeSpectrum.comap f) := by
      intro p
      have hIP : (⊥ : Ideal S).comap f ≤ p.asIdeal := by
        change RingHom.ker f ≤ p.asIdeal
        rw [hker]
        exact bot_le
      obtain ⟨Q, _hQ, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (R := R) (S := S)
          (P := p.asIdeal) (I := ⊥) hIP
      exact ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext (by
        simpa [RingHom.algebraMap_toAlgebra] using hQcomap)⟩
    exact RingHom.ringKrullDim_le_of_comap_surjective_of_specializing
      f hsurj (by
        change ∀ ⦃a b⦄, (PrimeSpectrum.comap f a ⤳ b) →
          ∃ a', a ⤳ a' ∧ PrimeSpectrum.comap f a' = b
        intro a b hab
        have hle : a.asIdeal.comap f ≤ b.asIdeal := by
          exact (PrimeSpectrum.le_iff_specializes _ _).mpr hab
        obtain ⟨Q, hQ, hQprime, hQcomap⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (R := R) (S := S)
            (P := b.asIdeal) (I := a.asIdeal) hle
        exact ⟨⟨Q, hQprime⟩, (PrimeSpectrum.le_iff_specializes _ _).mp hQ,
          PrimeSpectrum.ext (by simpa [RingHom.algebraMap_toAlgebra] using hQcomap)⟩)
  · exact ringKrullDim_le h_integral

end RingHom.IsIntegral

/-- An integral algebra over a commutative ring does not increase ring Krull dimension.

This is the algebra-map companion to `RingHom.IsIntegral.ringKrullDim_le`. -/
@[stacks 00OJ "(1)"]
theorem ringKrullDim_le_of_isIntegral
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R :=
  RingHom.IsIntegral.ringKrullDim_le (f := algebraMap R S)
    (fun x ↦ Algebra.IsIntegral.isIntegral x)

/-- If the algebra map of an integral algebra is injective, the base and extension have equal
ring Krull dimension.

This is the typeclass-oriented companion to
`RingHom.IsIntegral.ringKrullDim_eq_of_injective`. -/
@[stacks 00OK]
theorem ringKrullDim_eq_of_injective_algebraMap_of_isIntegral
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S :=
  RingHom.IsIntegral.ringKrullDim_eq_of_injective
    (f := algebraMap R S) (fun x ↦ Algebra.IsIntegral.isIntegral x) hinj
