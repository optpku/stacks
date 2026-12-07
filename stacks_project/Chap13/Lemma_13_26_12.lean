module

import ReasLib.CategoryTheory.Filtration.Derived.Injective
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.26.12

The bounded-below filtered-injective model, its equivalence certificate, and the resulting
equivalence are owned by a common namespace in ReasLib. A supplied strict resolution also gives
a concrete comparison with its filtered-injective homotopy object.
-/

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.FilteredInjective

universe v u

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
  [HasDerivedCategory (GradedObject ℤ C)]
variable (h_inverts : AssociatedGraded.Inverts C)

section Resolutions

variable {K : CochainComplex.Plus (DecreasingFilteredObject.Finite.category C)}
variable (R : CochainComplex.FilteredInjectivePlus.Resolution K)

/- The source proof uses the filtered-injective homotopy object carried by a strict resolution. -/
#check (resolutionObj R :
  HomotopyCategory.Plus (DecreasingFilteredObject.Finite.FilteredInjective.category C))

/- The resolution comparison is a right resolution for the filtered-injective inclusion. -/
#check (rightResolution R :
  (localizer C).RightResolution
    ((HomotopyCategory.Plus.quotient (DecreasingFilteredObject.Finite.category C)).obj K))

/- In the derived category, the comparison has its explicit formal inverse. -/
#check (resolutionIso h_inverts R :
  (DecreasingFilteredObject.FiniteDerived.Plus.Quotient.functor C h_inverts).obj
      ((HomotopyCategory.Plus.quotient (DecreasingFilteredObject.Finite.category C)).obj K) ≅
    (functor C h_inverts).obj (resolutionObj R))

end Resolutions

variable [EnoughInjectives C]

/- Every bounded-below homotopy object has a concrete right resolution, constructed without
the model-equivalence certificate. -/
#check (rightResolutionOfEnoughInjectives C :
  (K : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category C)) →
    (localizer C).RightResolution K)

/- Lemma 13.26.12 (`015Q`): bounded-below complexes of finite filtered-injective objects compute
the bounded-below finite filtered derived category. -/
@[stacks 015Q] #check
  (CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.FilteredInjective.isEquivalence C h_inverts :
    Functor.IsEquivalence (functor C h_inverts))

/- The canonical functor whose equivalence is asserted by the lemma. -/
#check (functor C h_inverts :
  HomotopyCategory.Plus (DecreasingFilteredObject.Finite.FilteredInjective.category C) ⥤
    DecreasingFilteredObject.FiniteDerived.Plus.Category C h_inverts)

/- The proposition-level equivalence certificate used by downstream derived constructions. -/
#check (IsEquivalence C h_inverts : Prop)

/- The bundled equivalence uses explicit resolution data under enough injectives. -/
#check (equivalenceOfEnoughInjectives C h_inverts :
  HomotopyCategory.Plus (DecreasingFilteredObject.Finite.FilteredInjective.category C) ≌
    DecreasingFilteredObject.FiniteDerived.Plus.Category C h_inverts)

/- The inverse has a map computation rule on filtered-injective representatives. -/
#check @equivalenceOfEnoughInjectives_inverse
#check @equivalenceOfEnoughInjectives_inverse_obj
#check @equivalenceOfEnoughInjectives_inverse_obj_eq
#check @equivalenceOfEnoughInjectives_inverse_map

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.FilteredInjective
