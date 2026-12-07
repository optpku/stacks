module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Fiber

@[expose] public section

/-!
# Local Krull dimension for quasi-finite maps

The owner is `Algebra.QuasiFiniteAt`: quasi-finiteness at a target prime first
controls prime height, and for finite-type maps it consequently controls the
Krull dimension of the corresponding local ring.

@stack 00QF
@stack 00PL
-/

universe u v

namespace Algebra.QuasiFiniteAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- At a quasi-finite point, the height of a target prime is at most the height of its
contraction. -/
@[stacks 00QF "quasi-finite prime height comparison"]
theorem height_le_under_height
    (q : PrimeSpectrum S) [Algebra.QuasiFiniteAt R q.asIdeal] :
    q.asIdeal.height ≤ (q.asIdeal.under R).height := by
  let F : Set.Iic q → Set.Iic (PrimeSpectrum.comap (algebraMap R S) q) :=
    fun x ↦ ⟨PrimeSpectrum.comap (algebraMap R S) x.val, Ideal.comap_mono x.property⟩
  have hstrict : StrictMono F := by
    intro a b hab
    refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
    intro heq
    haveI : Algebra.QuasiFiniteAt R b.val.asIdeal := Algebra.QuasiFiniteAt.of_le b.property
    have heq' : a.val.asIdeal.under R = b.val.asIdeal.under R :=
      congrArg (fun x ↦ x.val.asIdeal) heq
    have hab' := Algebra.QuasiFiniteAt.eq_of_le_of_under_eq hab.le heq'
    exact hab.ne (Subtype.ext (PrimeSpectrum.ext hab'))
  have hdim := Order.krullDim_le_of_strictMono F hstrict
  rw [← Order.height_eq_krullDim_Iic, ← Order.height_eq_krullDim_Iic] at hdim
  change q.asIdeal.height ≤ (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.height
  rw [q.height_eq_orderHeight,
    (PrimeSpectrum.comap (algebraMap R S) q).height_eq_orderHeight]
  exact_mod_cast hdim

/-- For a finite-type map that is quasi-finite at a target prime, the target local ring has
Krull dimension at most that of the local ring at the contracted prime. -/
@[stacks 00QF "quasi-finite local Krull-dimension comparison"]
theorem ringKrullDim_localizationAtPrime_le
    [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] [Algebra.QuasiFiniteAt R q] :
    ringKrullDim (Localization.AtPrime q) ≤ ringKrullDim (Localization.AtPrime (q.under R)) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
    IsLocalization.AtPrime.ringKrullDim_eq_height (q.under R)
      (Localization.AtPrime (q.under R))]
  exact WithBot.coe_le_coe.mpr (height_le_under_height ⟨q, inferInstance⟩)

end Algebra.QuasiFiniteAt

namespace Algebra.QuasiFinite

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A quasi-finite map has zero-dimensional local fibers.  This is stated at the selected
target prime, so consumers do not have to choose a presentation of the fiber or a localization
of it. -/
@[stacks 00PL "quasi-finite local fibers"]
theorem ringKrullDim_fiberLocalRingAt_eq_zero
    [Algebra.QuasiFinite R S] (q : PrimeSpectrum S) :
    ringKrullDim (fiberLocalRingAt R S q) = 0 := by
  change ringKrullDim (Localization.AtPrime (fiberPrimeAt R S q).asIdeal) = 0
  letI : IsArtinianRing ((q.asIdeal.under R).Fiber S) := inferInstance
  apply le_antisymm
  · exact (Ring.krullDimLE_iff (n := 0)).mp inferInstance
  · exact ringKrullDim_nonneg_of_nontrivial

end Algebra.QuasiFinite
