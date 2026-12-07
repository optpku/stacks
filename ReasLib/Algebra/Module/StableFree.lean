module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stably free modules

@stack 0BC3

This file owns stable isomorphism and stable freeness independently of any
chapter-facing source file.
-/

universe u v w

namespace Module

variable (R : Type u) [Ring R]
variable (M : Type v) [AddCommGroup M] [Module R M]
variable (N : Type w) [AddCommGroup N] [Module R N]

/-- Definition 15.3.1 (1): two modules are stably isomorphic when adjoining finite free summands
makes them linearly equivalent. -/
@[stacks 0BC3 "(1), stable isomorphism"]
def StablyIsomorphic : Prop :=
  ∃ m n : ℕ, Nonempty ((M × (Fin m → R)) ≃ₗ[R] (N × (Fin n → R)))

/-! Mathlib's `Module.IsStablyFree` is the canonical owner of stable freeness.
The abbreviation preserves the source-facing name without introducing a second property. -/
@[stacks 0BC3 "(2), stably free module"]
abbrev StablyFree : Prop := Module.IsStablyFree R M

/-- Source-facing characterization by stable isomorphism to a free module. -/
theorem IsStablyFree.isStablyFree_iff_exists_stablyIsomorphic_free :
    IsStablyFree R M ↔
      ∃ (F : Type (max u v)) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Free R F),
        StablyIsomorphic R M F := by sorry

/-- Stable isomorphism is reflexive. -/
theorem stablyIsomorphic_refl : StablyIsomorphic R M M := sorry

/-- Every free module is stably free. -/
@[stacks 0BC3 "free modules are stably free"]
theorem stablyFree_of_free [Module.Free R M] : StablyFree R M := inferInstance

namespace IsStablyFree

/-- An explicit freeness proof gives stable freeness without installing a local instance. -/
theorem of_free {R' : Type u} [Ring R'] {M' : Type v} [AddCommGroup M'] [Module R' M']
    (h : Module.Free R' M') : IsStablyFree R' M' := inferInstance

/-- Stable freeness transports across an `R`-linear equivalence. -/
theorem of_linearEquiv {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) [IsStablyFree R N] :
    IsStablyFree R M := IsStablyFree.equiv e.symm

end IsStablyFree

namespace StablyFree

theorem of_free {R' : Type u} [Ring R'] {M' : Type v} [AddCommGroup M'] [Module R' M']
    (h : Module.Free R' M') : StablyFree R' M' := IsStablyFree.of_free h

theorem of_linearEquiv {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) [StablyFree R N] :
    StablyFree R M := IsStablyFree.equiv e.symm

end StablyFree

end Module

open CategoryTheory

/-- The object property of finite stably free `R`-modules. -/
@[stacks 0BC3 "finite stably free module property"]
abbrev finiteStablyFreeModuleProperty (R : Type u) [Ring R] : ObjectProperty (ModuleCat R) :=
  fun M ↦ Module.Finite R M ∧ Module.StablyFree R M
