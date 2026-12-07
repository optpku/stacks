module

public import Mathlib.CategoryTheory.Galois.Action

@[expose] public section

universe u v w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u} [Category.{v} C] (F : C ⥤ FintypeCat.{w})

/-- A finite-valued functor induces a functor to finite sets equipped with the
canonical action of its automorphism group. -/
@[deprecated functorToAction (since := "2026-11-14")]
abbrev finiteActionFunctor := functorToAction F

/-- Forgetting the automorphism action on a finite-valued functor recovers the
original functor. -/
@[deprecated functorToAction_comp_forget₂_eq (since := "2026-11-14")]
alias finiteActionFunctor_comp_forget₂_eq := functorToAction_comp_forget₂_eq

end CategoryTheory.PreGaloisCategory
