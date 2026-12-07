module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic

@[expose] public section

universe u

namespace CategoryTheory.DerivedCategory

/-- A Noetherian commutative ring admits a canonical dualizing complex if some monoidal
presentation identifies canonical module `RHom` and its regular degree-zero unit with a
closed presentation in which a complex satisfies the canonical dualizing conditions. -/
def HasCanonicalDualizingComplex (A : Type u) [CommRing A] [IsNoetherianRing A] : Prop :=
  ∃ (presentation : MonoidalCategory (DerivedCategory (ModuleCat.{u} A)))
    (C : @CanonicalClosedPresentation A _ presentation)
    (K : DerivedCategory (ModuleCat.{u} A)),
    @IsCanonicalDualizingComplex A _ _ presentation K C

/-- Existence of a canonical dualizing complex is equivalent to existence of a canonical
closed presentation and a complex satisfying its dualizing conditions. -/
theorem hasCanonicalDualizingComplex_iff
    (A : Type u) [CommRing A] [IsNoetherianRing A] :
    HasCanonicalDualizingComplex A ↔
      ∃ (presentation : MonoidalCategory (DerivedCategory (ModuleCat.{u} A)))
        (C : @CanonicalClosedPresentation A _ presentation)
        (K : DerivedCategory (ModuleCat.{u} A)),
        @IsCanonicalDualizingComplex A _ _ presentation K C :=
  Iff.rfl

/-! The canonical comparison is the interface to the intrinsic notion. -/

/-- For a fixed canonical closed presentation, the presentation-dependent and intrinsic
dualizing conditions agree.  The proof is left as a named proposition so that the comparison
argument can be completed independently of the existence interface. -/
theorem isCanonicalDualizingComplex_iff_isDualizing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    (K : DerivedCategory (ModuleCat.{u} A)) :
    @IsCanonicalDualizingComplex A _ _ _ K C ↔
      CategoryTheory.DerivedCategory.IsDualizing K := sorry

/-- A canonical dualizing complex always yields an intrinsic dualizing complex. -/
theorem hasCanonicalDualizingComplex_imp_exists_isDualizing
    (A : Type u) [CommRing A] [IsNoetherianRing A] :
    HasCanonicalDualizingComplex A →
      ∃ K : DerivedCategory (ModuleCat.{u} A),
        CategoryTheory.DerivedCategory.IsDualizing K := by
  intro h
  rcases h with ⟨presentation, C, K, hK⟩
  letI : MonoidalCategory (DerivedCategory (ModuleCat.{u} A)) := presentation
  exact ⟨K, (isCanonicalDualizingComplex_iff_isDualizing C K).mp hK⟩

/-- Once a canonical closed presentation is supplied, intrinsic existence gives a canonical
dualizing complex for that presentation. -/
theorem hasCanonicalDualizingComplex_of_exists_isDualizing
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    (h : ∃ K : DerivedCategory (ModuleCat.{u} A),
      CategoryTheory.DerivedCategory.IsDualizing K) :
    HasCanonicalDualizingComplex A := by
  rcases h with ⟨K, hK⟩
  exact ⟨_, C, K, (isCanonicalDualizingComplex_iff_isDualizing C K).mpr hK⟩

/-- With a supplied canonical closed presentation, canonical existence and intrinsic existence
are equivalent. -/
theorem hasCanonicalDualizingComplex_iff_exists_isDualizing_of
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A)) :
    HasCanonicalDualizingComplex A ↔
      ∃ K : DerivedCategory (ModuleCat.{u} A),
        CategoryTheory.DerivedCategory.IsDualizing K := by
  constructor
  · exact hasCanonicalDualizingComplex_imp_exists_isDualizing A
  · exact hasCanonicalDualizingComplex_of_exists_isDualizing A C

/-- An intrinsic dualizing complex gives canonical existence over the same Noetherian ring.
The existence of a compatible closed presentation is part of this propositional conclusion;
the caller supplies only the intrinsic dualizing property. -/
theorem hasCanonicalDualizingComplex_of_isDualizing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : CategoryTheory.DerivedCategory.IsDualizing K) :
    HasCanonicalDualizingComplex A := sorry

/-- Canonical existence agrees with intrinsic existence over a Noetherian commutative ring.
No choice of monoidal or closed presentation is required as an input. -/
theorem hasCanonicalDualizingComplex_iff_exists_isDualizing
    (A : Type u) [CommRing A] [IsNoetherianRing A] :
    HasCanonicalDualizingComplex A ↔
      ∃ K : DerivedCategory (ModuleCat.{u} A),
        CategoryTheory.DerivedCategory.IsDualizing K := by
  constructor
  · exact hasCanonicalDualizingComplex_imp_exists_isDualizing A
  · rintro ⟨K, hK⟩
    exact hasCanonicalDualizingComplex_of_isDualizing hK

end CategoryTheory.DerivedCategory
