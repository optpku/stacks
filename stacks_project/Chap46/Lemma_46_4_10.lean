module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Derived
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Functor.RightDerived CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorAdequate

/- Lemma 46.4.10 -/
@[stacks 06ZI] #check
  (ModuleValuedFunctor.TensorAdequate.coreflectorRightDerivedIsZero :
    ∀ (A : CommRingCat.{u})
      {F : ModuleValuedFunctor.bundled.{u, u} A}, TensorAdequate F →
      ∀ (p : ℕ), 0 < p →
        IsZero
          (((coreflector A).rightDerived p).obj F))

#check
  (coreflectorVanishesAboveZero :
    ∀ (A : CommRingCat.{u})
      {F : ModuleValuedFunctor.bundled.{u, u} A}, TensorAdequate F →
      Vanishes.aboveZero
        (coreflector A) F)

end ModuleValuedFunctor.TensorAdequate
