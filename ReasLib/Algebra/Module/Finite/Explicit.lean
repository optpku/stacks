module

public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finiteness for an explicit module action

This module provides a compatibility alias for `Module.Finite` with an explicit
scalar action. New statements can use `@Module.Finite R M _ _ moduleAction` directly.
-/

@[expose] public section

universe u v

namespace Module

/-- Compatibility alias for `Module.Finite` evaluated at the specified scalar action. -/
abbrev FiniteWithAction
    (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
    (moduleAction : Module R M) : Prop :=
  @Module.Finite R M _ _ moduleAction

end Module
