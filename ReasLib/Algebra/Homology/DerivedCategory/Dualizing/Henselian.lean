module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FlatExtension
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.Henselian.PairHenselization
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- Derived extension to the henselization of a Noetherian ring pair preserves dualizing
complexes. -/
theorem pairHenselization
    {A Ah : Type u} [CommRing A] [CommRing Ah] [IsNoetherianRing A]
    (I : Ideal A) [Algebra A Ah] (Ih : Ideal Ah) [IsPairHenselization A I Ah Ih]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} Ah))]
    (CA : CanonicalClosedPresentation (A := A))
    (CAh : CanonicalClosedPresentation (A := Ah))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex CA) :
    let _ : IsNoetherianRing Ah :=
      IsPairHenselization.isNoetherianRing (B := A) (J := I) (A := Ah) (I := Ih)
    ((ModuleCat.derivedExtensionOfScalars (algebraMap A Ah)).obj ω).IsCanonicalDualizingComplex CAh := sorry

/-- Derived extension to the adic completion of a Noetherian ring preserves dualizing complexes. -/
theorem adicCompletion
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} (AdicCompletion I A)))]
    (CA : CanonicalClosedPresentation (A := A))
    (CAhat : CanonicalClosedPresentation (A := AdicCompletion I A))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex CA) :
    ((ModuleCat.derivedExtensionOfScalars
      (algebraMap A (AdicCompletion I A))).obj ω).IsCanonicalDualizingComplex CAhat := sorry

/-- Derived extension to the henselization of a Noetherian local ring preserves dualizing
complexes. -/
theorem henselization
    {A Ah : Type u} [CommRing A] [CommRing Ah] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra A Ah] [IsHenselizationOf A Ah]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} Ah))]
    (CA : CanonicalClosedPresentation (A := A))
    (CAh : CanonicalClosedPresentation (A := Ah))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex CA) :
    let _ : IsNoetherianRing Ah :=
      IsHenselizationOf.isNoetherianRing (R := A) (S := Ah)
    ((ModuleCat.derivedExtensionOfScalars (algebraMap A Ah)).obj ω).IsCanonicalDualizingComplex CAh := sorry

/-- Derived extension to the strict henselization of a Noetherian local ring preserves dualizing
complexes. -/
theorem strictHenselization
    {A Ash : Type u} [CommRing A] [CommRing Ash] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra A Ash] [IsStrictHenselizationOf A Ash]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} Ash))]
    (CA : CanonicalClosedPresentation (A := A))
    (CAsh : CanonicalClosedPresentation (A := Ash))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex CA) :
    let _ : IsNoetherianRing Ash :=
      IsStrictHenselizationOf.isNoetherianRing (R := A) (S := Ash)
    ((ModuleCat.derivedExtensionOfScalars (algebraMap A Ash)).obj ω).IsCanonicalDualizingComplex CAsh := sorry

/-- Adic completion of a Noetherian ring admitting a dualizing complex again admits a
dualizing complex. -/
theorem exists_of_adicCompletion
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} (AdicCompletion I A)))]
    (CA : CanonicalClosedPresentation (A := A))
    (CAhat : CanonicalClosedPresentation (A := AdicCompletion I A))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA) :
    ∃ η : DerivedCategory (ModuleCat.{u} (AdicCompletion I A)),
      η.IsCanonicalDualizingComplex CAhat := by
  rcases hA with ⟨ω, hω⟩
  exact ⟨_, adicCompletion I CA CAhat ω hω⟩

/-- A henselization of a Noetherian local ring admitting a dualizing complex again admits a
dualizing complex. -/
theorem exists_of_henselization
    {A Ah : Type u} [CommRing A] [CommRing Ah] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra A Ah] [IsHenselizationOf A Ah]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} Ah))]
    (CA : CanonicalClosedPresentation (A := A))
    (CAh : CanonicalClosedPresentation (A := Ah))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA) :
    let _ : IsNoetherianRing Ah :=
      IsHenselizationOf.isNoetherianRing (R := A) (S := Ah)
    ∃ η : DerivedCategory (ModuleCat.{u} Ah), η.IsCanonicalDualizingComplex CAh := by
  rcases hA with ⟨ω, hω⟩
  exact ⟨_, henselization CA CAh ω hω⟩

/-- A strict henselization of a Noetherian local ring admitting a dualizing complex again admits
a dualizing complex. -/
theorem exists_of_strictHenselization
    {A Ash : Type u} [CommRing A] [CommRing Ash] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra A Ash] [IsStrictHenselizationOf A Ash]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} Ash))]
    (CA : CanonicalClosedPresentation (A := A))
    (CAsh : CanonicalClosedPresentation (A := Ash))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA) :
    let _ : IsNoetherianRing Ash :=
      IsStrictHenselizationOf.isNoetherianRing (R := A) (S := Ash)
    ∃ η : DerivedCategory (ModuleCat.{u} Ash), η.IsCanonicalDualizingComplex CAsh := by
  rcases hA with ⟨ω, hω⟩
  exact ⟨_, strictHenselization CA CAsh ω hω⟩

end CategoryTheory.DerivedCategory.IsDualizingComplex
