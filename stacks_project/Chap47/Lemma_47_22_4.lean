module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Existence
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.EssentiallyFiniteType
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Henselian
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 47.22.4 (1) -/
@[stacks 0BFR] #check (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_of_field :
  ∀ (k : Type u) [Field k],
    ∃ ω : DerivedCategory (ModuleCat.{u} k), CategoryTheory.DerivedCategory.IsDualizing ω)

/- Lemma 47.22.4 (2) -/
@[stacks 0BFR] #check (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_of_completeLocal :
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsCompleteLocalRing A],
    ∃ ω : DerivedCategory (ModuleCat.{u} A), CategoryTheory.DerivedCategory.IsDualizing ω)

/- Lemma 47.22.4 (3) -/
@[stacks 0BFR] #check (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_int :
  ∃ ω : DerivedCategory (ModuleCat.{0} ℤ), CategoryTheory.DerivedCategory.IsDualizing ω)

/- Lemma 47.22.4 (4) -/
@[stacks 0BFR] #check (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_of_dedekindDomain :
  ∀ (A : Type u) [CommRing A] [IsDedekindDomain A],
    ∃ ω : DerivedCategory (ModuleCat.{u} A), CategoryTheory.DerivedCategory.IsDualizing ω)

/- Lemma 47.22.4 (5) -/
@[stacks 0BFR] #check (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_of_essFiniteType :
  ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.EssFiniteType A B]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} B))]
    (CA : DerivedCategory.CanonicalClosedPresentation (A := A))
    (CB : DerivedCategory.CanonicalClosedPresentation (A := B))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA),
    letI : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing A B
    ∃ η : DerivedCategory (ModuleCat.{u} B), η.IsCanonicalDualizingComplex CB)

/- Lemma 47.22.4 (6) -/
@[stacks 0BFR] #check (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_of_adicCompletion :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} (AdicCompletion I A)))]
    (CA : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
    (CAhat : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := AdicCompletion I A))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA),
    ∃ η : DerivedCategory (ModuleCat.{u} (AdicCompletion I A)),
      η.IsCanonicalDualizingComplex CAhat)

/- Lemma 47.22.4 (7) -/
@[stacks 0BFR] #check (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_of_henselization :
  ∀ {A Ah : Type u} [CommRing A] [CommRing Ah] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra A Ah] [IsHenselizationOf A Ah]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} Ah))]
    (CA : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
    (CAh : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := Ah))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA),
    let _ : IsNoetherianRing Ah :=
      IsHenselizationOf.isNoetherianRing (R := A) (S := Ah)
    ∃ η : DerivedCategory (ModuleCat.{u} Ah), η.IsCanonicalDualizingComplex CAh)

/- Lemma 47.22.4 (8) -/
@[stacks 0BFR] #check
  (CategoryTheory.DerivedCategory.IsDualizingComplex.exists_of_strictHenselization :
  ∀ {A Ash : Type u} [CommRing A] [CommRing Ash] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra A Ash] [IsStrictHenselizationOf A Ash]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} Ash))]
    (CA : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
    (CAsh : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := Ash))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA),
    let _ : IsNoetherianRing Ash :=
      IsStrictHenselizationOf.isNoetherianRing (R := A) (S := Ash)
    ∃ η : DerivedCategory (ModuleCat.{u} Ash), η.IsCanonicalDualizingComplex CAsh)
