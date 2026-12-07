module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Existence

@[expose] public section

open CategoryTheory

universe u

/- Conditional gluing interface for Lemma 48.20.4: the geometric upper-shriek system,
its canonicality, and a bounded-below quasicoherent base lift are explicit inputs.
Constructing those inputs from Situation 48.20.1 alone awaits the RL-7839 prerequisites. -/
@[stacks 0AU9] #check
  (AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplexOnCover.nonempty :
    ∀ {S X : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
      (f : X ⟶ S) [AlgebraicGeometry.Scheme.Hom.FiniteType f]
      [MonoidalCategory
        (AlgebraicGeometry.RingedSpace.ModuleDerived S.toRingedSpace)]
      (HS : MonoidalClosed
        (AlgebraicGeometry.RingedSpace.ModuleDerived S.toRingedSpace))
      [MonoidalCategory
        (AlgebraicGeometry.RingedSpace.ModuleDerived X.toRingedSpace)]
      (HX : MonoidalClosed
        (AlgebraicGeometry.RingedSpace.ModuleDerived X.toRingedSpace))
      (ωS : AlgebraicGeometry.RingedSpace.ModuleDerived S.toRingedSpace)
      (hωS : ωS.IsDualizingComplex HS)
      (cover : AlgebraicGeometry.Scheme.Hom.FiniteSeparatedOpenCover f)
      (E : AlgebraicGeometry.Scheme.UpperShriekAssignment S)
      (hE : ∀ {U V : AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver S} (g : U ⟶ V),
        (E.comparisonSystem g).IsCanonical)
      (B : AlgebraicGeometry.Scheme.DerivedQCoh.Plus S) (eB : B.obj.obj ≅ ωS),
      ∃ duality : AlgebraicGeometry.Scheme.Hom.ExceptionalInverseImageSetup f cover,
        ∃ K : AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplexOnCover
          f HS HX ωS hωS cover duality,
          K.upperShriek = E ∧ K.basePlus = B)
