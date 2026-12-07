module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.FullyFaithful
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Canonical

import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent properties transported by fiberwise equivalences

This leaf transfers prestack and stack conditions across an identity-base indexed functor whose
fiber components are equivalences of categories.
-/

@[expose] public section

universe t uC vC uF vF uG vG

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
variable (H : IndexedFunctor (𝟭 C) F G)
variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

/-- A fiberwise equivalence preserves and reflects the prestack condition for an individual
presieve. -/
@[stacks 026F "fiberwise-equivalence prestack criterion"]
theorem isPrestackFor_iff [H.FiberwiseEquivalence]
    (R : Presieve S) :
    F.IsPrestackFor R ↔ G.IsPrestackFor R := by
  letI : H.FiberwiseFullyFaithful :=
    { full U := (inferInstance : (H.app U).IsEquivalence).full
      faithful U := (inferInstance : (H.app U).IsEquivalence).faithful }
  let a := fun (g : R.category) ↦ g.obj.hom
  let e := Canonical.Comparison.iso H a
  let K := H.mapDescentData a
  rw [Pseudofunctor.isPrestackFor_iff, Pseudofunctor.isPrestackFor_iff]
  constructor
  · rintro ⟨hF⟩
    let h := (hF.comp (Functor.FullyFaithful.ofFullyFaithful K)).ofIso e
    exact ⟨((H.app S).asEquivalence.fullyFaithfulInverse.comp h).ofIso
      ((H.app S).asEquivalence.invFunIdAssoc (G.toDescentData a))⟩
  · rintro ⟨hG⟩
    exact ⟨(((Functor.FullyFaithful.ofFullyFaithful (H.app S)).comp hG).ofIso
      e.symm).ofCompFaithful⟩

/-- A fiberwise equivalence preserves and reflects effective descent for an individual
presieve. -/
@[stacks 026F "fiberwise-equivalence stack criterion"]
theorem isStackFor_iff [H.FiberwiseEquivalence]
    (R : Presieve S) :
    F.IsStackFor R ↔ G.IsStackFor R := by
  let a := fun (g : R.category) ↦ g.obj.hom
  let e := Canonical.Comparison.iso H a
  rw [Pseudofunctor.isStackFor_iff, Pseudofunctor.isStackFor_iff]
  constructor
  · intro hF
    letI := hF
    letI := Functor.isEquivalence_of_iso e
    exact Functor.isEquivalence_of_comp_left (H.app S) (G.toDescentData a)
  · intro hG
    letI : (H.app S ⋙ G.toDescentData a).IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ (H.app S) (G.toDescentData a)
        (inferInstance : (H.app S).IsEquivalence) hG
    letI := Functor.isEquivalence_of_iso e.symm
    exact Functor.isEquivalence_of_comp_right (F.toDescentData a) (H.mapDescentData a)

/-- A fiberwise equivalence of indexed categories over the identity base preserves and reflects
the prestack condition. -/
@[stacks 026F "fiberwise-equivalence prestack transport"]
theorem isPrestack_iff [H.FiberwiseEquivalence]
    (J : GrothendieckTopology C) :
    F.IsPrestack J ↔ G.IsPrestack J := by
  constructor
  · intro hF
    letI := hF
    apply Pseudofunctor.IsPrestack.of_isPrestackFor
    intro S R hR
    exact (isPrestackFor_iff H R.arrows).1 (F.isPrestackFor' R hR)
  · intro hG
    letI := hG
    apply Pseudofunctor.IsPrestack.of_isPrestackFor
    intro S R hR
    exact (isPrestackFor_iff H R.arrows).2 (G.isPrestackFor' R hR)

/-- A fiberwise equivalence of indexed categories over the identity base preserves and reflects
the stack condition. -/
@[stacks 026F "fiberwise-equivalence stack transport"]
theorem isStack_iff [H.FiberwiseEquivalence]
    (J : GrothendieckTopology C) :
    F.IsStack J ↔ G.IsStack J := by
  constructor
  · intro hF
    letI := hF
    apply Pseudofunctor.IsStack.of_isStackFor
    intro S R hR
    exact (isStackFor_iff H R.arrows).1 (F.isStackFor' R hR)
  · intro hG
    letI := hG
    apply Pseudofunctor.IsStack.of_isStackFor
    intro S R hR
    exact (isStackFor_iff H R.arrows).2 (G.isStackFor' R hR)

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
