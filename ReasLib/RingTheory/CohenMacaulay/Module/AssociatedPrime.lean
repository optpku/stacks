module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Depth.AssociatedPrime
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

/-!
# Associated primes of Cohen--Macaulay modules

This leaf records the dimension identity used whenever an associated prime of a
Cohen--Macaulay module is compared with the support of the module.

@stack 0BUS
-/

open scoped ENat

universe u v

namespace Module.CohenMacaulay

/-- An associated prime contains the module annihilator and hence belongs to its support. -/
private theorem support_of_associated
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (p : Ideal R) (hp : p ∈ associatedPrimes R M) :
    (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R M := by
  apply Module.mem_support_iff_of_finite.mpr
  simpa only [Submodule.annihilator_top] using hp.annihilator_le

/-- Dimension of a prime quotient is the coheight of that prime point. -/
private theorem quotientDim_eq_coheight
    {R : Type u} [CommRing R] (p : PrimeSpectrum R) :
    ringKrullDim (R ⧸ p.asIdeal) = (Order.coheight p : WithBot ℕ∞) := by
  rw [ringKrullDim_quotient]
  change Order.krullDim (Set.Ici p) = _
  exact (Order.coheight_eq_krullDim_Ici p).symm

/-- The exact-annihilator associated-prime convention implies mathlib association. -/
private theorem associated_of_exact
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (p : Ideal R) (hp : p ∈ associatedPrimesOfModule R M) :
    p ∈ associatedPrimes R M := by
  rcases hp with ⟨hpPrime, x, hx⟩
  apply (isAssociatedPrime_iff (I := p) (M := M)).mpr
  refine ⟨hpPrime, x, ?_⟩
  rw [hx]
  ext r
  simp only [Ideal.mem_torsionOf_iff, Submodule.mem_colon_singleton, Submodule.mem_bot]

/-- The quotient by an associated prime of a Cohen--Macaulay module over a
Noetherian local ring has the full support dimension of the module. -/
@[stacks 00NT "associated-prime quotient dimension bridge"]
theorem quotientDim_eq_supportDim_of_associatedPrime
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.CohenMacaulay R M]
    (p : Ideal R) (hp : p ∈ associatedPrimes R M) :
    ringKrullDim (R ⧸ p) = Module.supportDim R M := by
  have hpM := support_of_associated p hp
  haveI : Nontrivial M := (Module.nonempty_support_iff (R := R)).mp ⟨_, hpM⟩
  apply le_antisymm (Module.quotientDim_le_supportDim_of_mem _ hpM)
  rw [Module.CohenMacaulay.supportDim_eq_moduleDepth inferInstance]
  exact Module.depth_le_krullDim_quotient p hp

/-- An associated prime of a Cohen--Macaulay module over a Noetherian local ring
is a minimal point of its support. -/
@[stacks 0BUS "(2), minimal in the support"]
theorem minimal_support_of_associatedPrime
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.CohenMacaulay R M]
    (p : PrimeSpectrum R) (hp : p.asIdeal ∈ associatedPrimes R M) :
    Minimal (· ∈ Module.support R M) p := by
  refine ⟨support_of_associated p.asIdeal hp, ?_⟩
  intro q hq hqp
  by_contra hpq
  have hlt : q < p := lt_of_le_of_ne hqp (fun h => hpq h.ge)
  have hco := Order.coheight_strictAnti hlt (Order.coheight_lt_top p)
  have hdim : ringKrullDim (R ⧸ p.asIdeal) < ringKrullDim (R ⧸ q.asIdeal) := by
    rw [quotientDim_eq_coheight, quotientDim_eq_coheight]
    exact WithBot.coe_lt_coe.mpr hco
  rw [quotientDim_eq_supportDim_of_associatedPrime p.asIdeal hp] at hdim
  exact (not_lt_of_ge (Module.quotientDim_le_supportDim_of_mem q hq)) hdim

/-- A Cohen--Macaulay module over a Noetherian local ring has no embedded
associated primes. -/
@[stacks 0BUS "(3), no embedded associated primes"]
theorem embeddedAssociatedPrimes_eq_empty
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.CohenMacaulay R M] :
    _root_.embeddedAssociatedPrimes R M = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases hp with ⟨hp, hnot⟩
  have hp' := associated_of_exact p hp
  have hmin := minimal_support_of_associatedPrime
    (⟨p, hp'.isPrime⟩ : PrimeSpectrum R) hp'
  apply hnot
  refine ⟨hp, ?_⟩
  intro q hq hqp
  have hq' := associated_of_exact q hq
  exact hmin.le_of_le (support_of_associated q hq') hqp

end Module.CohenMacaulay
