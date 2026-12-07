module

public import ReasLib.Algebra.Category.ModuleCat.Descent.Comparison

/-!
# Faithfully flat descent for module categories

The scalar-extension comparison along a faithfully flat ring homomorphism is
an equivalence whose inverse is the descent pushforward functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Comonad.ComonadicityInternal

namespace ModuleCat

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The scalar-extension comparison along a faithfully flat ring homomorphism,
with the equalizer-valued descent pushforward as inverse. -/
noncomputable def faithfullyFlatDescentEquivalence (f : R →+* S)
    (hf : f.FaithfullyFlat) :
    ModuleCat.{u} R ≌ (extendRestrictScalarsAdj.{u} f).toComonad.Coalgebra := by
  -- Local instance justification (proof-local temporary data): Mathlib's comparisonAdjunction.toEquivalence consumes the canonical IsEquivalence witness derived from hf only while constructing this returned equivalence.
  letI : (Comonad.comparison (extendRestrictScalarsAdj.{u} f)).IsEquivalence :=
    (comonadicExtendScalars hf).eqv
  exact (comparisonAdjunction (extendRestrictScalarsAdj.{u} f)).toEquivalence

/-- The forward functor of faithfully flat descent is the canonical comonad
comparison induced by scalar extension. -/
theorem faithfullyFlatDescentEquivalence_functor (f : R →+* S)
    (hf : f.FaithfullyFlat) :
    (faithfullyFlatDescentEquivalence f hf).functor =
      Comonad.comparison (extendRestrictScalarsAdj.{u} f) := rfl

/-- The inverse functor of faithfully flat descent is descent pushforward. -/
theorem faithfullyFlatDescentEquivalence_inverse (f : R →+* S)
    (hf : f.FaithfullyFlat) :
    (faithfullyFlatDescentEquivalence f hf).inverse =
      descentPushforward.{u, u, u} f := rfl

/-- Faithfully flat descent onto the category of concrete module descent data.
The inverse is literally the invariant-submodule functor of Stacks 023N(3). -/
noncomputable def faithfullyFlatConcreteDescentEquivalence [Algebra R S]
    (hf : (algebraMap R S).FaithfullyFlat) :
    ModuleCat.{u} R ≌ ConcreteDescentData R S :=
  ((faithfullyFlatDescentEquivalence (algebraMap R S) hf).trans
    ConcreteDescentData.coalgebraEquivalence.symm).changeInverse
      ConcreteDescentData.h0ComparisonIso.symm

/-- The concrete descent equivalence extends scalars with its canonical datum. -/
theorem faithfullyFlatConcreteDescentEquivalence_functor [Algebra R S]
    (hf : (algebraMap R S).FaithfullyFlat) :
    (faithfullyFlatConcreteDescentEquivalence hf).functor =
      ConcreteDescentData.canonicalScalarExtension := rfl

/-- The concrete descent inverse is exactly `D ↦ D.datum.h0Module`, on maps as well. -/
theorem faithfullyFlatConcreteDescentEquivalence_inverse [Algebra R S]
    (hf : (algebraMap R S).FaithfullyFlat) :
    (faithfullyFlatConcreteDescentEquivalence hf).inverse =
      ConcreteDescentData.h0Functor := rfl

/-- The original coalgebra inverse, evaluated on concrete data, is canonically
its degree-zero invariant module. No additional hypothesis on the datum is needed. -/
noncomputable def faithfullyFlatDescentEquivalence_inverse_h0 [Algebra R S]
    (hf : (algebraMap R S).FaithfullyFlat) (D : ConcreteDescentData R S) :
    (faithfullyFlatDescentEquivalence (algebraMap R S) hf).inverse.obj
        (ConcreteDescentData.toCoalgebraObj D) ≅
      ModuleCat.of R D.datum.h0Module :=
  (ConcreteDescentData.h0EqualizerIso D).symm

end ModuleCat
