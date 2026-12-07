module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison.Qcqs

/-!
# Comparison for Noetherian schemes

The canonical comparison from the derived category of quasicoherent modules on a
Noetherian scheme is an equivalence, with the derived coherator as quasi-inverse.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The explicit QCoh representative functor on a Noetherian scheme. -/
def noetherianQuasiInverse (X : Scheme.{u}) [IsNoetherian X] :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⥤
        DerivedCategory (QCoh X) :=
  (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
    (Scheme.Modules.ringedSpaceEquivalence X).mapDerivedCategory.inverse ⋙
    QCoh.Derived.noetherianCoherator X

/-- Restrict the specified ambient derived adjunction to the specified comparison. -/
def noetherianComparisonAdjunction (X : Scheme.{u}) [IsNoetherian X] :
    comparison X ⊣ noetherianQuasiInverse X := by
  let E := (Scheme.Modules.ringedSpaceEquivalence X).mapDerivedCategory
  let adj := (QCoh.Derived.NoetherianAdjunction.adjunction X).comp E.toAdjunction
  exact adj.restrictFullyFaithful (Functor.FullyFaithful.id _)
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).fullyFaithfulι
    ((Functor.leftUnitor _ ) ≪≫ (comparisonAmbientIso X).symm)
    (Functor.rightUnitor _).symm

/-- The specified comparison unit, without selecting an equivalence preimage. -/
def noetherianComparisonUnit (X : Scheme.{u}) [IsNoetherian X] :
    𝟭 (DerivedCategory (QCoh X)) ⟶ comparison X ⋙ noetherianQuasiInverse X :=
  (noetherianComparisonAdjunction X).unit

/-- The specified comparison counit, computed on the ambient K-injective model. -/
def noetherianComparisonCounit (X : Scheme.{u}) [IsNoetherian X] :
    noetherianQuasiInverse X ⋙ comparison X ⟶
      𝟭 (DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :=
  (noetherianComparisonAdjunction X).counit

/-- The qcqs comparison criterion supplies only an invertibility proof;
none of its existential isomorphisms are used to define the model or these maps. -/
theorem noetherianComparisonCriterion (X : Scheme.{u}) [IsNoetherian X] :
    (comparison X).IsEquivalence := by
  apply (comparison_isQuasiInverse (X := X) ?_).isEquivalence
  intro U
  letI : IsNoetherian (U : Scheme.{u}) :=
    { toIsLocallyNoetherian := inferInstance
      toCompactSpace := inferInstance }
  exact pushforwardComparison_isomorphic U.1.ι

theorem noetherianComparisonUnit_isIso (X : Scheme.{u}) [IsNoetherian X] :
    IsIso (noetherianComparisonUnit X) := by
  letI := noetherianComparisonCriterion X
  change IsIso (noetherianComparisonAdjunction X).unit
  infer_instance

theorem noetherianComparisonCounit_isIso (X : Scheme.{u}) [IsNoetherian X] :
    IsIso (noetherianComparisonCounit X) := by
  letI := noetherianComparisonCriterion X
  change IsIso (noetherianComparisonAdjunction X).counit
  infer_instance

/-- Invertibility of the specified unit and counit proves the quasi-inverse property. -/
theorem noetherianComparison_isQuasiInverse (X : Scheme.{u}) [IsNoetherian X] :
    (comparison X).IsQuasiInverse (noetherianQuasiInverse X) := by
  letI := noetherianComparisonUnit_isIso X
  letI := noetherianComparisonCounit_isIso X
  exact ⟨⟨asIso (noetherianComparisonUnit X)⟩, ⟨asIso (noetherianComparisonCounit X)⟩⟩

/-- On a Noetherian scheme, the canonical comparison and the restricted derived coherator
are quasi-inverse. -/
theorem comparison_isQuasiInverse_of_isNoetherian {X : Scheme.{u}} [IsNoetherian X] :
    (comparison X).IsQuasiInverse
      ((DerivedCategory.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι ⋙
        (Scheme.Modules.ringedSpaceEquivalence X).mapDerivedCategory.inverse ⋙
        QCoh.Derived.coherator X) := by
  rw [QCoh.Derived.coherator_eq_noetherianCoherator X]
  exact noetherianComparison_isQuasiInverse X

/-- On a Noetherian scheme, the canonical comparison from derived quasicoherent modules
to ambient derived modules with quasicoherent cohomology is an equivalence. -/
instance comparisonIsEquivalence (X : Scheme.{u}) [IsNoetherian X] :
    (comparison X).IsEquivalence :=
  (comparison_isQuasiInverse_of_isNoetherian (X := X)).isEquivalence

end AlgebraicGeometry.Scheme.DerivedQCoh
