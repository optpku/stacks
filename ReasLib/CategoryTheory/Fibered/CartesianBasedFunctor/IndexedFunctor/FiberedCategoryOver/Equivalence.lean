module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.FiberedCategoryOver.Action
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical

/-!
# Fiberwise equivalence properties of direct indexed actions

This module transfers full faithfulness and equivalence hypotheses on the
fiber functors of a fibred-category morphism to its direct indexed action.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace FiberedCategoryOver

variable {C : Type uC} [Category.{vC} C]
variable {X : FiberedCategoryOver.{uC, vC, uS, vS} C}
variable {Y : FiberedCategoryOver.{uC, vC, uS, vS} C}

/-- Fiberwise full faithfulness of a fibred-category morphism supplies the corresponding
property of its selected indexed functor. -/
theorem Indexed.functor.fiberwiseFullyFaithful
    (F : X ⟶ Y)
    (h : ∀ U : C, Nonempty (fiberFunctor F U).FullyFaithful) :
    (Indexed.functor F).FiberwiseFullyFaithful := by
  refine ⟨?_, ?_⟩
  · intro U
    change (fiberFunctor F U).Full
    exact (h U).some.full
  · intro U
    change (fiberFunctor F U).Faithful
    exact (h U).some.faithful

/-- Equivalences on all fibers make the direct indexed fiber action a fiberwise
equivalence. -/
theorem Indexed.functor.fiberwiseEquivalence
    (F : X ⟶ Y)
    (h : ∀ U : C, (fiberFunctor F U).IsEquivalence) :
    (Indexed.functor F).FiberwiseEquivalence := by
  constructor
  intro U
  change (fiberFunctor F U).IsEquivalence
  exact h U

/-- Boundary form: a fibred-category morphism whose underlying based functor is an equivalence
over the base induces a fiberwise equivalence of selected fiber pseudofunctors. -/
instance Indexed.functor.fiberwiseEquivalence.ofBasedEquivalence
    (F : X ⟶ Y) [(toBasedFunctor F).IsEquivalence] :
    (Indexed.functor F).FiberwiseEquivalence := by
  obtain ⟨q⟩ := (inferInstance : (toBasedFunctor F).IsEquivalence).nonempty
  apply Indexed.functor.fiberwiseEquivalence F
  intro U
  exact Functor.IsEquivalence.mk' (q.inverse.fiberFunctor U)
    ((BasedCategory.fiberFunctor X.toBasedCategory X.toBasedCategory U).mapIso q.unitIso)
    ((BasedCategory.fiberFunctor Y.toBasedCategory Y.toBasedCategory U).mapIso q.counitIso)

/-- The forward morphism of a bicategorical equivalence of fibred categories induces a
fiberwise equivalence of selected fiber pseudofunctors. -/
instance Indexed.functor.fiberwiseEquivalence.ofEquivalence
    (e : X ≌ Y) :
    (Indexed.functor e.hom).FiberwiseEquivalence := by
  letI : (toBasedFunctor e.hom).IsEquivalence :=
    BasedFunctor.hom.isEquivalence ((toBased C).mapEquivalence e)
  exact Indexed.functor.fiberwiseEquivalence.ofBasedEquivalence e.hom

end FiberedCategoryOver

end CategoryTheory
