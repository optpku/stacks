module

import StacksCheckRecall
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.RelativeDualizing

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open CategoryTheory.ModuleCat
open CategoryTheory.ModuleCat.UpperShriek
open DerivedCategory.TStructure
open scoped TensorProduct

noncomputable section

universe u

/- Lemma 47.25.2 -/
@[stacks 0BZW] #check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_boundedFiniteCohomology_of_isPerfect :
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra.FiniteType R A]
    [(algebraMap R A).IsPerfectRingMap]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A)),
    ((t.bounded : ObjectProperty (DerivedCategory (ModuleCat.{u, u} A))) ⊓
        DerivedCategory.cohomologyIn (ModuleCat.isFG A))
      (p.functor.obj (ModuleCat.single0 (ModuleCat.of R R))))

#check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_hasFiniteTorDimension_of_isPerfect :
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra.FiniteType R A]
    [(algebraMap R A).IsPerfectRingMap]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A)),
    (p.functor.obj (ModuleCat.single0 (ModuleCat.of R R))).HasFiniteTorDimensionOver R)

#check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_homothety_isIso_of_isPerfect :
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra.FiniteType R A]
    [(algebraMap R A).IsPerfectRingMap]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} A))]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A))
    (CA : DerivedCategory.CanonicalClosedPresentation (A := A)),
    let ω := p.functor.obj (ModuleCat.single0 (ModuleCat.of R R))
    IsIso (DerivedCategory.canonicalHomothety CA ω))

#check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_boundedFiniteCohomology_of_flat :
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra.FiniteType R A] [Module.Flat R A]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A)),
    ((t.bounded : ObjectProperty (DerivedCategory (ModuleCat.{u, u} A))) ⊓
        DerivedCategory.cohomologyIn (ModuleCat.isFG A))
      (p.functor.obj (ModuleCat.single0 (ModuleCat.of R R))))

#check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_hasFiniteTorDimension_of_flat :
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra.FiniteType R A] [Module.Flat R A]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A)),
    (p.functor.obj (ModuleCat.single0 (ModuleCat.of R R))).HasFiniteTorDimensionOver R)

#check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_homothety_isIso_of_flat :
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra.FiniteType R A] [Module.Flat R A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} A))]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A))
    (CA : DerivedCategory.CanonicalClosedPresentation (A := A)),
    let ω := p.functor.obj (ModuleCat.single0 (ModuleCat.of R R))
    IsIso (DerivedCategory.canonicalHomothety CA ω))

#check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_isPerfectOver_of_flat :
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra.FiniteType R A] [Module.Flat R A]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A)),
    letI : Algebra.FinitePresentation R A :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    (p.functor.obj (ModuleCat.single0 (ModuleCat.of R R))).IsPerfectOver R)

#check (CategoryTheory.ModuleCat.UpperShriek.Presentation.relativeDualizing_baseChange_isDualizing_of_flat :
  ∀ {R A k : Type u} [CommRing R] [CommRing A] [Field k]
    [Algebra R A] [Algebra R k] [IsNoetherianRing R] [IsNoetherianRing A]
    [Algebra.FiniteType R A] [Module.Flat R A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} (A ⊗[R] k)))]
    (p : CategoryTheory.ModuleCat.UpperShriek.Presentation (algebraMap R A))
    (Ck : DerivedCategory.CanonicalClosedPresentation (A := A ⊗[R] k)),
    let hNoetherian : IsNoetherianRing (A ⊗[R] k) :=
      Algebra.FiniteType.isNoetherianRing_tensor_left
    @CategoryTheory.DerivedCategory.IsDualizingComplex (A ⊗[R] k) _ hNoetherian _
      ((ModuleCat.derivedExtensionOfScalars
        (algebraMap A (A ⊗[R] k))).obj
          (p.functor.obj (ModuleCat.single0 (ModuleCat.of R R)))) Ck.comparison.closed)
