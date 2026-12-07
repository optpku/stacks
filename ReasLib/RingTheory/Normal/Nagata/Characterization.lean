module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normal.Nagata.Equiv

@[expose] public section

/-!
# Characterizations of Nagata rings

This module collects the reusable equivalence between the intrinsic Nagata
condition, finite-type stability, and the universally Japanese Noetherian
formulation.
-/

universe u v

/-- Finite-type domain algebras may be taken in any universe.  We shrink the
target to the universe of the base ring and transport the N-2 property back
along the canonical algebra equivalence. -/
theorem UniversallyJapaneseRing.finiteType_algebra_isN2Ring_of_universe
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] [IsDomain S] [UniversallyJapaneseRing R] : IsN2Ring S := by
  letI : Small.{u} S := Algebra.FiniteType.small (R := R) (S := S)
  let e : S ≃ₐ[R] Shrink.{u} S := (Shrink.algEquiv R S).symm
  letI : Algebra.FiniteType R (Shrink.{u} S) := Algebra.FiniteType.equiv
    (R := R) (A := S) (B := Shrink.{u} S) inferInstance e
  letI : IsN2Ring (Shrink.{u} S) := inferInstance
  exact RingEquiv.isN2Ring (Shrink.algEquiv R S).toRingEquiv

namespace NagataRing

variable {R : Type u} [CommRing R]

/-- For a commutative ring `R`, the following are equivalent: `R` is Nagata,
every finite type `R`-algebra is Nagata, and `R` is universally Japanese and
Noetherian. -/
@[stacks 0334]
theorem tfae :
    List.TFAE
      [ NagataRing R,
        ∀ (S : Type (max u v)) [CommRing S] [Algebra R S] [Algebra.FiniteType R S], NagataRing S,
        UniversallyJapaneseRing R ∧ IsNoetherianRing R ] := sorry

/-- The Nagata condition is equivalent to being universally Japanese and
Noetherian. -/
theorem iff_universallyJapanese_noetherian :
    NagataRing R ↔ UniversallyJapaneseRing R ∧ IsNoetherianRing R := sorry

/-- Every Nagata ring is universally Japanese. -/
instance toUniversallyJapanese (R : Type u) [CommRing R] [NagataRing R] :
    UniversallyJapaneseRing R := sorry

end NagataRing
