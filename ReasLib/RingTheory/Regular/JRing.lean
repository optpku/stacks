module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.RingTheory.Finiteness.Small
public import ReasLib.RingTheory.Spectrum.Prime.RegularLocus
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# J-rings

@stack 07P7

The three `J` conditions are owner classes.  In particular, `IsJ2Ring` records Noetherianity and
does not register its finite-type projection as an instance: the target algebra does not determine
the hidden base ring.
-/

open PrimeSpectrum
open scoped PrimeSpectrum

universe u v w

/-- A ring is `J-0` when it is Noetherian and its regular locus contains a nonempty open set. -/
@[stacks 07P7 "(1), J-0 rings"]
class IsJ0Ring (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- A nonempty open subset contained in the regular locus. -/
  exists_nonempty_open_subset_regularLocus :
    ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ Reg(Spec R)

/-- A Noetherian ring is `J-0` exactly when its regular locus contains a nonempty open set. -/
@[stacks 07P7 "J-0 characterization by an open regular subset"]
theorem isJ0Ring_iff_exists_nonempty_open_subset_regularLocus
    {R : Type u} [CommRing R] [IsNoetherianRing R] :
    IsJ0Ring R ↔
      ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ Reg(Spec R) := sorry

namespace IsJ0Ring

/-- Every nontrivial regular ring is `J-0`. -/
@[stacks 07P7 "regular rings are J-0"]
theorem of_isRegularRing (R : Type u) [CommRing R] [Nontrivial R] [IsRegularRing R] :
    IsJ0Ring R := sorry

/-- In a `J-0` domain, some nonzero principal localization is regular. -/
@[stacks 07P7 "regular principal localization in a J-0 domain"]
theorem exists_regularLocalization
    (A : Type u) [CommRing A] [IsDomain A] [IsJ0Ring A] :
    ∃ a : A, a ≠ 0 ∧ IsRegularRing (Localization.Away a) := sorry

end IsJ0Ring

/-- A ring is `J-1` when it is Noetherian and its regular locus is open. -/
@[stacks 07P7 "(2), J-1 rings"]
class IsJ1Ring (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- Openness of the regular locus. -/
  regularLocus_isOpen : IsOpen (Reg(Spec R))

/-- A Noetherian ring is `J-1` exactly when its regular locus is open. -/
@[stacks 07P7 "J-1 characterization by openness of the regular locus"]
theorem isJ1Ring_iff_regularLocus_isOpen
    {R : Type u} [CommRing R] [IsNoetherianRing R] :
    IsJ1Ring R ↔ IsOpen (Reg(Spec R)) := sorry

namespace IsJ1Ring

/-- The `J-1` property is invariant under ring isomorphisms, including across universes. -/
theorem of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) [IsJ1Ring R] : IsJ1Ring S := by
  haveI := isNoetherianRing_of_ringEquiv R e
  have h : Reg(Spec S) = (PrimeSpectrum.comap e.toRingHom) ⁻¹' Reg(Spec R) := by
    ext p
    change IsRegularLocalRing (Localization.AtPrime p.asIdeal) ↔
      IsRegularLocalRing (Localization.AtPrime (p.asIdeal.comap e.toRingHom))
    let l := Localization.localRingEquiv (p.asIdeal.comap e.toRingHom) p.asIdeal e rfl
    constructor
    · intro hp
      letI := hp
      exact IsRegularLocalRing.of_ringEquiv l.symm
    · intro hp
      letI := hp
      exact IsRegularLocalRing.of_ringEquiv l
  constructor
  rw [h]
  exact (IsJ1Ring.regularLocus_isOpen (R := R)).preimage
    (PrimeSpectrum.continuous_comap e.toRingHom)

end IsJ1Ring

/-- A ring is `J-2` when it is Noetherian and every finite type algebra over it is `J-1`. -/
@[stacks 07P7 "(3), J-2 rings"]
class IsJ2Ring (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- Every finite type algebra over the base ring is `J-1`.
  The test universe contains the base universe, so the condition cannot become vacuous by
  choosing a universe too small to contain a nonzero algebra over the base ring. -/
  isJ1Ring_of_finiteType {A : Type (max u v)} [CommRing A] [Algebra R A]
      [Algebra.FiniteType R A] : IsJ1Ring A

/-- A Noetherian ring is `J-2` exactly when every finite type algebra over it is `J-1`. -/
@[stacks 07P7 "J-2 characterization by finite type algebras"]
theorem isJ2Ring_iff_forall_finiteType_isJ1
    {R : Type u} [CommRing R] [IsNoetherianRing R] :
    IsJ2Ring.{u, v} R ↔
      ∀ (A : Type (max u v)) [CommRing A] [Algebra R A] [Algebra.FiniteType R A],
        IsJ1Ring A := by
  constructor
  · intro h A _ _ _
    exact h.isJ1Ring_of_finiteType
  · intro h
    exact ⟨fun {A} _ _ _ => h A⟩

namespace IsJ2Ring

/-- A finite type algebra over a `J-2` ring is `J-1`, in any universe.
Finite type algebras are small in the base universe; `Shrink` then puts a copy in the
test universe of the owner class. -/
theorem isJ1Ring_of_finiteType_anyUniverse
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [IsJ2Ring.{u, w} R] [Algebra.FiniteType R A] : IsJ1Ring A := by
  letI : Small.{max u w} A := Algebra.FiniteType.small (R := R)
  letI : Algebra.FiniteType R (Shrink.{max u w} A) :=
    Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType R A)
      (Shrink.algEquiv R A).symm
  letI : IsJ1Ring (Shrink.{max u w} A) := IsJ2Ring.isJ1Ring_of_finiteType (R := R)
  exact IsJ1Ring.of_ringEquiv (Shrink.ringEquiv A)

/-- The auxiliary test universe does not change the `J-2` property. -/
theorem of_universe {R : Type u} [CommRing R] [IsJ2Ring.{u, v} R] :
    IsJ2Ring.{u, w} R := by
  exact ⟨fun {A} _ _ _ => isJ1Ring_of_finiteType_anyUniverse (R := R)⟩

end IsJ2Ring

/-- Testing finite type algebras in the base universe suffices for `J-2`. -/
theorem isJ2Ring_iff_forall_finiteType_isJ1_baseUniverse
    {R : Type u} [CommRing R] [IsNoetherianRing R] :
    IsJ2Ring.{u, v} R ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A],
        IsJ1Ring A := by
  constructor
  · intro h A _ _ _
    letI := h
    exact IsJ2Ring.isJ1Ring_of_finiteType_anyUniverse (R := R)
  · intro h
    letI : IsJ2Ring.{u, u} R := ⟨fun {A} _ _ _ => h A⟩
    exact IsJ2Ring.of_universe
