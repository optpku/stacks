module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws
public import ReasLib.RingTheory.FormalFiber.PRing

@[expose] public section

/-!
# P-rings and Adic Completion

@stack 0BK9

The fibers of an arbitrary adic completion of a `P`-ring inherit `P` using locality,
faithfully-flat descent, and invariance under compatible isomorphisms of the field and algebra.
No separate Noetherian hypothesis is exposed because it is part of the `IsPRing` owner.
-/

universe u

namespace IsPRing

/-- Every fiber of an adic completion of a `P`-ring has property `P`.
The isomorphism-invariance hypothesis allows the residue-field and completion models
in the local formal fibers to be identified with those in the conclusion. -/
@[stacks 0BK9 "adic-completion fibers of a P-ring"]
theorem adicCompletionFiber
    {P : FieldAlgebraProperty.{u, u}} [P.RespectsIso] [P.IsLocal] [P.FaithfullyFlatDescent]
    {A : Type u} [CommRing A] (hA : IsPRing P A) (I : Ideal A) (p : PrimeSpectrum A) :
    P p.asIdeal.ResidueField (p.asIdeal.Fiber (AdicCompletion I A)) := sorry

end IsPRing
