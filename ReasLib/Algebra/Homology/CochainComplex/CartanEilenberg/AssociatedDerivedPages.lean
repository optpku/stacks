module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.DerivedPageNaturality
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration.InitialPages

/-!
# Associated derived-functor pages of Cartan--Eilenberg resolutions

This file composes the initial-page comparisons for the standard filtrations of a double complex
with the Cartan--Eilenberg derived-functor comparisons.  Association with a spectral sequence is
kept as an explicit argument, while the resulting objectwise comparisons, differential squares,
and fixed-row complex comparison are exposed directly for downstream applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K : CochainComplex.Plus A}

section FirstFiltration

variable (I : CartanEilenbergResolution K) (F : A ⥤ B) [F.Additive]
variable [(I.mapBicomplex F).HasTotal (up ℤ)]

namespace First.Association

/-- Lemma 13.21.4 (`015J`): specified association data for the first filtration identifies its
first page with the right derived functors of the terms of the source complex. -/
@[stacks 015J "the specified associated first-page right-derived identification"]
noncomputable def pageOneIso
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (E.page 1).X (p, Int.ofNat q) ≅ (F.rightDerived q).obj (K.obj.X p) :=
  HomologicalComplex₂.First.Association.pageOneIso A
      (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F))
      p (Int.ofNat q) ≪≫
    First.PageOne.rightDerivedIso I F p q

/-- The forward specified-association comparison factors through the generic first-page
comparison and the Cartan--Eilenberg right-derived comparison. -/
@[simp]
theorem pageOneIso_hom
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageOneIso I F A p q).hom =
      (HomologicalComplex₂.First.Association.pageOneIso
        A (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F))
          p (Int.ofNat q)).hom ≫
        (First.PageOne.rightDerivedIso I F p q).hom := by
  rfl

/-- The inverse specified-association comparison uses the inverse Cartan--Eilenberg
right-derived comparison followed by the inverse generic first-page comparison. -/
@[simp]
theorem pageOneIso_inv
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageOneIso I F A p q).inv =
      (First.PageOne.rightDerivedIso I F p q).inv ≫
        (HomologicalComplex₂.First.Association.pageOneIso
          A (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F))
            p (Int.ofNat q)).inv := by
  rfl

/-- The specified first-page comparisons intertwine the page differential and the map of right
derived functors induced by the source differential. -/
theorem pageOneIso_commSq
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    CommSq
      (f := (E.page 1).d (p, Int.ofNat q) (p + 1, Int.ofNat q))
      (g := (pageOneIso I F A p q).hom)
      (h := (pageOneIso I F A (p + 1) q).hom)
      (i := (F.rightDerived q).map (K.obj.d p (p + 1))) := by
  have h₁ := HomologicalComplex₂.First.Association.pageOneIso_commSq A
    (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F)) p (Int.ofNat q)
  have h₂ := First.PageOne.rightDerivedIso_commSq I F p (p + 1) q
  exact h₁.vert_comp h₂

/-- Conjugating the derived differential by the specified first-page comparison recovers the
page differential. -/
@[reassoc, stacks 015J "source differential computation for specified first-page comparisons"]
theorem pageOneIso_source_d
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageOneIso I F A p q).hom ≫
        (F.rightDerived q).map (K.obj.d p (p + 1)) ≫
      (pageOneIso I F A (p + 1) q).inv =
      (E.page 1).d (p, Int.ofNat q) (p + 1, Int.ofNat q) := by
  rw [← Category.assoc, ← (pageOneIso_commSq I F A p q).w]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating the page differential by the inverse specified first-page comparison recovers the
derived differential. -/
@[reassoc, stacks 015J "target differential computation for specified first-page comparisons"]
theorem pageOneIso_target_d
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageOneIso I F A p q).inv ≫
        (E.page 1).d (p, Int.ofNat q) (p + 1, Int.ofNat q) ≫
      (pageOneIso I F A (p + 1) q).hom =
      (F.rightDerived q).map (K.obj.d p (p + 1)) := by
  rw [(pageOneIso_commSq I F A p q).w]
  simp only [Iso.inv_hom_id_assoc]

/-- Lemma 13.21.4 (`015J`): a specified first-filtration association packages each derived
degree as a presentation of the corresponding first-page row. -/
@[stacks 015J "the specified associated first-page row presentation"]
noncomputable def pageOnePresentation
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (q : ℕ) :
    CohomologicalSpectralSequence.PageOneRow.Presentation E (Int.ofNat q)
      (((F.rightDerived q).mapHomologicalComplex (up ℤ)).obj K.obj) where
  entryIso p := pageOneIso I F A p q
  comm p := pageOneIso_commSq I F A p q

/-- Lemma 13.21.4 (`015J`): the fixed row of a specified associated first page is the source
cochain complex after applying the corresponding right derived functor termwise. -/
@[stacks 015J "the specified associated first-page right-derived row comparison"]
noncomputable def pageOneComplexIso
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (q : ℕ) :
    E.pageOneRow (Int.ofNat q) ≅
      ((F.rightDerived q).mapHomologicalComplex (up ℤ)).obj K.obj :=
  CohomologicalSpectralSequence.PageOneRow.Presentation.complexIso
    (pageOnePresentation I F A q)

/-- The forward component of the specified first-page row comparison is its objectwise
right-derived comparison. -/
@[simp]
theorem pageOneComplexIso_hom_f
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageOneComplexIso I F A q).hom.f p = (pageOneIso I F A p q).hom := by
  change (CohomologicalSpectralSequence.PageOneRow.xIso E p (Int.ofNat q)).hom ≫
    (pageOneIso I F A p q).hom = _
  change 𝟙 _ ≫ (pageOneIso I F A p q).hom = _
  exact Category.id_comp _

/-- The inverse component of the specified first-page row comparison is the inverse objectwise
right-derived comparison. -/
@[simp]
theorem pageOneComplexIso_inv_f
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageOneComplexIso I F A q).inv.f p = (pageOneIso I F A p q).inv := by
  change (pageOneIso I F A p q).inv ≫
    (CohomologicalSpectralSequence.PageOneRow.xIso E p (Int.ofNat q)).inv = _
  change (pageOneIso I F A p q).inv ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Lemma 13.21.4 (`015J`): specified first-filtration association data identifies the second
page with the homology of the termwise right-derived source complex. -/
@[stacks 015J "the specified associated first-page-two right-derived comparison"]
noncomputable def pageTwoIso
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (E.page 2).X (p, Int.ofNat q) ≅
      (((F.rightDerived q).mapHomologicalComplex (up ℤ)).obj K.obj).homology p :=
  CohomologicalSpectralSequence.PageOneRow.Presentation.pageTwoIso
    (pageOnePresentation I F A q) p

/-- The forward specified-association page-two comparison factors through the generic first
filtration comparison and the Cartan--Eilenberg right-derived homology comparison. -/
@[simp]
theorem pageTwoIso_hom
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageTwoIso I F A p q).hom =
      (HomologicalComplex₂.First.Association.pageTwoIso
        A (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F))
          p (Int.ofNat q)).hom ≫
        (First.PageTwo.rightDerivedHomologyIso I F p q).hom := by
  have h : (pageOneComplexIso I F A q).hom =
      (HomologicalComplex₂.First.Association.pageOneComplexIso A
        (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F))
        (Int.ofNat q)).hom ≫ (First.PageOne.complexIso I F q).hom := by
    ext p
    simp only [HomologicalComplex.comp_f, pageOneComplexIso_hom_f,
      HomologicalComplex₂.First.Association.pageOneComplexIso_hom_f,
      First.PageOne.complexIso_hom_f, pageOneIso_hom]
    rfl
  change (CohomologicalSpectralSequence.PageOneRow.Presentation.pageTwoIso
    (pageOnePresentation I F A q) p).hom = _
  rw [CohomologicalSpectralSequence.PageOneRow.Presentation.pageTwoIso_hom]
  change _ ≫ _ ≫ HomologicalComplex.homologyMap (pageOneComplexIso I F A q).hom p = _
  rw [h, HomologicalComplex.homologyMap_comp]
  simp only [HomologicalComplex₂.First.Association.pageTwoIso_hom,
    First.PageTwo.rightDerivedHomologyIso_hom, Category.assoc]

/-- The inverse specified-association page-two comparison first uses the inverse
Cartan--Eilenberg right-derived homology comparison and then the inverse generic first
filtration comparison. -/
@[simp]
theorem pageTwoIso_inv
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.First.Filtration.total (I.mapBicomplex F)) E)
    (p : ℤ) (q : ℕ) :
    (pageTwoIso I F A p q).inv =
      (First.PageTwo.rightDerivedHomologyIso I F p q).inv ≫
        (HomologicalComplex₂.First.Association.pageTwoIso
          A (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F))
            p (Int.ofNat q)).inv := by
  have h : (pageOneComplexIso I F A q).inv =
      (First.PageOne.complexIso I F q).inv ≫
      (HomologicalComplex₂.First.Association.pageOneComplexIso A
        (HomologicalComplex₂.First.GradedPiece.comparisons (I.mapBicomplex F))
        (Int.ofNat q)).inv := by
    ext p
    simp only [HomologicalComplex.comp_f, pageOneComplexIso_inv_f,
      HomologicalComplex₂.First.Association.pageOneComplexIso_inv_f,
      First.PageOne.complexIso_inv_f, pageOneIso_inv]
    rfl
  change (CohomologicalSpectralSequence.PageOneRow.Presentation.pageTwoIso
    (pageOnePresentation I F A q) p).inv = _
  rw [CohomologicalSpectralSequence.PageOneRow.Presentation.pageTwoIso_inv]
  change HomologicalComplex.homologyMap (pageOneComplexIso I F A q).inv p ≫ _ ≫ _ = _
  rw [h, HomologicalComplex.homologyMap_comp]
  simp only [HomologicalComplex₂.First.Association.pageTwoIso_inv,
    First.PageTwo.rightDerivedHomologyIso_inv, Category.assoc]

end First.Association

end FirstFiltration

section SecondFiltration

variable (I : CartanEilenbergResolution K) (F : A ⥤ B)
variable [F.Additive] [PreservesFiniteLimits F]
variable [(I.mapBicomplex F).HasTotal (up ℤ)]

namespace Second.Association

/-- Lemma 13.21.4 (`015J`): specified association data for the second filtration identifies its
second page with the right derived functors of the homology objects of the source complex. -/
@[stacks 015J "the specified associated second-page right-derived identification"]
noncomputable def pageTwoIso
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.Second.Filtration.total (I.mapBicomplex F)) E)
    (h : HomologicalComplex₂.Second.GradedPiece.Comparisons (I.mapBicomplex F))
    (p : ℕ) (q : ℤ) :
    (E.page 2).X (Int.ofNat p, q) ≅
      (F.rightDerived p).obj (K.obj.homology q) :=
  HomologicalComplex₂.Second.Association.pageTwoIso A h (Int.ofNat p) q ≪≫
    Second.PageTwo.rightDerivedIso I F p q

/-- The forward specified-association second-page comparison factors through the generic
second-filtration comparison and the Cartan--Eilenberg right-derived comparison. -/
@[simp]
theorem pageTwoIso_hom
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.Second.Filtration.total (I.mapBicomplex F)) E)
    (h : HomologicalComplex₂.Second.GradedPiece.Comparisons (I.mapBicomplex F))
    (p : ℕ) (q : ℤ) :
    (pageTwoIso I F A h p q).hom =
      (HomologicalComplex₂.Second.Association.pageTwoIso
        A h (Int.ofNat p) q).hom ≫
        (Second.PageTwo.rightDerivedIso I F p q).hom := by
  rfl

/-- The inverse specified-association second-page comparison uses the inverse Cartan--Eilenberg
right-derived comparison followed by the inverse generic second-filtration comparison. -/
@[simp]
theorem pageTwoIso_inv
    {E : CohomologicalSpectralSequence B 0}
    (A : FilteredComplex.Association
      (HomologicalComplex₂.Second.Filtration.total (I.mapBicomplex F)) E)
    (h : HomologicalComplex₂.Second.GradedPiece.Comparisons (I.mapBicomplex F))
    (p : ℕ) (q : ℤ) :
    (pageTwoIso I F A h p q).inv =
      (Second.PageTwo.rightDerivedIso I F p q).inv ≫
        (HomologicalComplex₂.Second.Association.pageTwoIso
          A h (Int.ofNat p) q).inv := by
  rfl

end Second.Association

end SecondFiltration

end CochainComplex.CartanEilenbergResolution
