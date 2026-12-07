module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle

open AlgebraicGeometry CategoryTheory
open RingedSite.Hom AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

universe u

/- Compatibility checks for the canonical tautological Chern action. -/
#check (AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.firstChernMap :
  ∀ {S X P : Scheme.{u}} {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (_ : Scheme.ProjectiveBundle.Representation π E),
    ShiftedHom (derivedComplex (π ≫ f)) (derivedComplex (π ≫ f)) (2 : ℤ))

#check (AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.chernMapDegree : ℕ → ℤ)

#check (AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.chernMapDegree_eq :
  ∀ degree : ℕ, Scheme.DeRham.ProjectiveBundle.chernMapDegree degree = 2 * (degree : ℤ))

#check (AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.chernMapPower :
  ∀ {S X P : Scheme.{u}} {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (_ : Scheme.ProjectiveBundle.Representation π E) (degree : ℕ),
    ShiftedHom (derivedComplex (π ≫ f)) (derivedComplex (π ≫ f))
      (Scheme.DeRham.ProjectiveBundle.chernMapDegree degree))

#check (AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.pushedFirstChernMap :
  ∀ {S X P : Scheme.{u}} {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (_ : Scheme.ProjectiveBundle.Representation π E)
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u}
        (Scheme.DeRham.Cohomology.coefficientHom
          (Scheme.DeRham.ProjectiveBundle.structureSquare f π)))
      (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite (π ≫ f).toLRSHom.toShHom))],
    ShiftedHom
      ((modulePushforwardDerived.{u}
        (Scheme.DeRham.Cohomology.coefficientHom
          (Scheme.DeRham.ProjectiveBundle.structureSquare f π))).obj
        (derivedComplex (π ≫ f)))
      ((modulePushforwardDerived.{u}
        (Scheme.DeRham.Cohomology.coefficientHom
          (Scheme.DeRham.ProjectiveBundle.structureSquare f π))).obj
        (derivedComplex (π ≫ f))) (2 : ℤ))

/- The cochain realization, its powers, and its action use the tautological de Rham c₁. -/
#check @AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.canonicalToDeRham_tautologicalLogarithmicClass
#check @AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.canonicalChernPower_eq_evenPower_firstChernClass
#check @AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.canonicalFirstChernMap_eq_map_firstChernClass
