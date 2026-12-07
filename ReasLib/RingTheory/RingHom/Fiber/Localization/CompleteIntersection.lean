module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.OverField.Locality
public import ReasLib.RingTheory.RingHom.Fiber.Localization

@[expose] public section

/-!
# Complete-Intersection Fibers and Principal Localization

This leaf transports the local complete-intersection condition across the
canonical residue-field-fiber/principal-localization equivalence.
-/

universe u v

namespace Ideal.Fiber

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Lemma 10.136.4: taking a residue-field fiber and localizing the target at
`g` preserves the local complete-intersection condition exactly. -/
@[stacks 00SO "local complete intersections on localized fibers"]
theorem isLocalCompleteIntersection_localizationAway_iff
    (p : Ideal R) [p.IsPrime] (g : S) :
    IsLocalCompleteIntersection p.ResidueField (p.Fiber (Localization.Away g)) ↔
      IsLocalCompleteIntersection p.ResidueField
        (Localization.Away ((Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) g)) := by
  exact ⟨fun h => h.of_algEquiv (localizationAwayAlgEquiv p g),
    fun h => h.of_algEquiv (localizationAwayAlgEquiv p g).symm⟩

/-- The canonical local fiber comparison preserves and reflects complete
intersection over the residue field. -/
theorem isCompleteIntersectionOver_localizationAwayPrime_iff
    (p : Ideal R) [p.IsPrime] (g : S)
    (q : PrimeSpectrum (p.Fiber (Localization.Away g))) :
    Algebra.IsCompleteIntersectionOver p.ResidueField (Localization.AtPrime q.asIdeal) ↔
      Algebra.IsCompleteIntersectionOver p.ResidueField
        (Localization.AtPrime (localizationAwayPrime p g q).asIdeal) := by
  exact ⟨fun h => h.of_algEquiv (localizationAwayAtPrimeAlgEquiv p g q),
    fun h => h.of_algEquiv (localizationAwayAtPrimeAlgEquiv p g q).symm⟩

end Ideal.Fiber
