module

public import ReasLib.CategoryTheory.Filtration.Functors
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons between filtration quotients

For a decreasing filtration and `p ≤ q`, the inclusion `F^q A ⟶ F^p A` induces a
canonical map `A / F^q A ⟶ A / F^p A`. This file packages these maps as natural
transformations between the quotient functors and records their basic category laws.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.Quotient

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- The quotient projection, natural in the filtered object. -/
@[stacks 0121 "projection to a filtration quotient"]
def fromForget (p : ℤ) :
    (DecreasingFilteredObject.forget : DecreasingFilteredObject C ⥤ C) ⟶ DecreasingFilteredObject.quotientFunctor p where
  app A := cokernel.π (A.filtration.stage p).arrow
  naturality := fun {_ _} f ↦ (DecreasingFilteredObject.Hom.quotientMap_comm f p).symm

/-- For `p ≤ q`, the canonical comparison `A / F^q A ⟶ A / F^p A`, natural in `A`. -/
@[stacks 0121 "comparison between filtration quotients"]
def mapOfLE {p q : ℤ} (hpq : p ≤ q) :
    (DecreasingFilteredObject.quotientFunctor q : DecreasingFilteredObject C ⥤ C) ⟶
      DecreasingFilteredObject.quotientFunctor p where
  app A := cokernel.map (A.filtration.stage q).arrow (A.filtration.stage p).arrow
    (A.filtration.inclusion hpq) (𝟙 A.obj) (by simp)
  naturality := by
    intro A B f
    sorry

/-- The component of the comparison between two filtration quotient functors. -/
@[stacks 0121 "comparison map between filtration quotients"]
abbrev comparison (A : DecreasingFilteredObject C) {p q : ℤ} (hpq : p ≤ q) :
    A.quotient q ⟶ A.quotient p :=
  (mapOfLE hpq).app A

/-- The comparison between filtration quotients is the map of cokernels induced by the stage
inclusion and the identity of the underlying object. -/
@[simp, stacks 0121 "formula for a comparison between filtration quotients"]
theorem comparison_eq (A : DecreasingFilteredObject C) {p q : ℤ} (hpq : p ≤ q) :
    comparison A hpq =
      cokernel.map (A.filtration.stage q).arrow (A.filtration.stage p).arrow
        (A.filtration.inclusion hpq) (𝟙 A.obj) (by simp) := rfl

/-- A filtered morphism commutes with comparisons between filtration quotients. -/
@[stacks 0121 "naturality of filtration quotient comparison"]
theorem naturality {A B : DecreasingFilteredObject C} (f : A ⟶ B) {p q : ℤ} (hpq : p ≤ q) :
    f.quotientMap q ≫ comparison B hpq = comparison A hpq ≫ f.quotientMap p := sorry

/-- The comparison from a filtration quotient to itself is the identity. -/
@[simp, stacks 0121 "identity comparison between filtration quotients"]
theorem mapOfLE_refl (p : ℤ) :
    (mapOfLE (le_refl p) :
      (DecreasingFilteredObject.quotientFunctor p : DecreasingFilteredObject C ⥤ C) ⟶
        DecreasingFilteredObject.quotientFunctor p) = 𝟙 _ := sorry

/-- Successive comparisons between filtration quotients compose to the direct comparison. -/
@[stacks 0121 "composition of comparisons between filtration quotients"]
theorem mapOfLE_comp {p q r : ℤ} (hpq : p ≤ q) (hqr : q ≤ r) :
    (mapOfLE hqr :
      (DecreasingFilteredObject.quotientFunctor r : DecreasingFilteredObject C ⥤ C) ⟶
        DecreasingFilteredObject.quotientFunctor q) ≫ mapOfLE hpq =
      mapOfLE (hpq.trans hqr) := sorry

/-- Projection to `A / F^p A` factors through every later quotient `A / F^q A`. -/
@[stacks 0121 "factorization of a filtration quotient projection"]
theorem fromForget_comp_mapOfLE {p q : ℤ} (hpq : p ≤ q) :
    (fromForget q :
      (DecreasingFilteredObject.forget : DecreasingFilteredObject C ⥤ C) ⟶
        DecreasingFilteredObject.quotientFunctor q) ≫ mapOfLE hpq = fromForget p := sorry

end CategoryTheory.DecreasingFilteredObject.Quotient
