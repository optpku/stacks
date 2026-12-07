module

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reduced ideals

Small ideal-side consequences of reducedness that are independent of spectrum constructions.

`Ideal.radical_bot_of_isReduced` is vendored from
`Mathlib/RingTheory/Ideal/Operations.lean` at mathlib commit `d0207795ac79`.
TODO (mathlib bump): remove this local copy and use the upstream declaration via
its import; any compatibility aliases must refer to that upstream declaration.
-/

@[expose] public section

universe u

namespace Ideal

/-- In a reduced commutative semiring, the radical of the zero ideal is zero. -/
@[simp, stacks 00EW "radical of zero in a reduced ring"]
theorem radical_bot_of_isReduced {R : Type u} [CommSemiring R] [IsReduced R] :
    radical (⊥ : Ideal R) = ⊥ :=
  eq_bot_iff.2 isRadical_bot

end Ideal
