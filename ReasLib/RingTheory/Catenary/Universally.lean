module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Basic

@[expose] public section

/-!
# Universally Catenary Rings

This module owns universal catenarity and the immediate finite-type consequence.
Closure under further constructions belongs in separate leaf modules.
-/

universe u v

section

variable (R : Type u) [CommRing R]

/-- A Noetherian ring is universally catenary when every finite type algebra over it is
catenary. -/
@[stacks 00NL]
class UniversallyCatenaryRing : Prop extends IsNoetherianRing R where
  /-- Every finite type algebra over a universally catenary ring is catenary.
  The owner test is in the carrier universe of the base ring. -/
  catenary_of_finiteType {A : Type u} [CommRing A] [Algebra R A]
      [Algebra.FiniteType R A] : IsCatenaryRing A

/-- A universally catenary ring is catenary by applying its defining property to itself. -/
instance instIsCatenaryRingOfUniversallyCatenaryRing [UniversallyCatenaryRing R] :
    IsCatenaryRing R :=
  UniversallyCatenaryRing.catenary_of_finiteType (R := R) (A := R)

/-- Every finite type algebra over a universally catenary ring is catenary, in an
arbitrary target universe.  We shrink the target to the base universe, apply the
owner field there, and transport catenarity across the canonical algebra
equivalence. -/
theorem catenary_of_finiteType {A : Type v} [CommRing A] [Algebra R A]
    [UniversallyCatenaryRing R] [Algebra.FiniteType R A] : IsCatenaryRing A := by
  letI : Small.{u} A := Algebra.FiniteType.small (R := R) (S := A)
  let e : Shrink.{u} A ≃ₐ[R] A := Shrink.algEquiv R A
  letI : Algebra.FiniteType R (Shrink.{u} A) :=
    Algebra.FiniteType.equiv (R := R) (A := A) (B := Shrink.{u} A)
      (inferInstance : Algebra.FiniteType R A) e.symm
  letI : IsCatenaryRing (Shrink.{u} A) :=
    UniversallyCatenaryRing.catenary_of_finiteType (R := R)
      (A := Shrink.{u} A)
  exact isCatenaryRing_of_ringEquiv e.toRingEquiv

/-- Universal catenarity transports across ring equivalences. -/
theorem universallyCatenaryRing_of_ringEquiv {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (e : A ≃+* B)
    [UniversallyCatenaryRing A] :
    UniversallyCatenaryRing B := sorry

end
