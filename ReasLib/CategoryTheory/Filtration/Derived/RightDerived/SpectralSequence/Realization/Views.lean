module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.Definition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Views of unbounded filtered right-derived realizations

This file exposes the filtered model, spectral sequence, association, first page, and abutment of a realization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open Functor.RightDerived.Homotopy

noncomputable section

universe w wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived

/-- Mapping by the identity restores each actual filtration subobject, rather than choosing
an isomorphic filtration. -/
theorem identityMappedObject_eq {C : Type uA} [Category.{vA} C]
    (X : DecreasingFilteredObject C) : (DecreasingFilteredObject.mapFunctor (𝟭 C)).obj X = X := by
  have h : IndexedFiltration.map (𝟭 C) X.filtration = X.filtration := by
    apply OrderHom.ext
    funext p
    change Subobject.mk (X.filtration p).arrow = X.filtration p
    exact Subobject.mk_arrow _
  change DecreasingFilteredObject.mk X.obj (IndexedFiltration.map (𝟭 C) X.filtration) = X
  rw [h]
  rfl

/-- The identity filtered model is the original complex, by its actual subobject images.
This equality permits transport of an existing association without changing its sequence. -/
theorem identityFiltered_eq {C : Type uA} [Category.{vA} C] [HasZeroMorphisms C]
    (K : FilteredComplex C) :
    ((DecreasingFilteredObject.mapFunctor (𝟭 C)).mapHomologicalComplex (up ℤ)).obj K = K := by
  refine HomologicalComplex.ext (funext fun n => identityMappedObject_eq (K.X n)) ?_
  intro i j hij
  apply DecreasingFilteredObject.Hom.ext
  change (K.d i j).hom ≫ (eqToHom (identityMappedObject_eq (K.X j))).hom =
    (eqToHom (identityMappedObject_eq (K.X i))).hom ≫ (K.d i j).hom
  have hi : (eqToHom (identityMappedObject_eq (K.X i))).hom = 𝟙 (K.X i).obj := by
    change DecreasingFilteredObject.forget.map (eqToHom _) = _
    rw [eqToHom_map]
    rfl
  have hj : (eqToHom (identityMappedObject_eq (K.X j))).hom = 𝟙 (K.X j).obj := by
    change DecreasingFilteredObject.forget.map (eqToHom _) = _
    rw [eqToHom_map]
    rfl
  erw [hi, hj]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The canonical identification of an identity filtered model with its original complex. -/
def identityFilteredIso {C : Type uA} [Category.{vA} C] [HasZeroMorphisms C]
    (K : FilteredComplex C) :
    ((DecreasingFilteredObject.mapFunctor (𝟭 C)).mapHomologicalComplex (up ℤ)).obj K ≅ K :=
  eqToIso (identityFiltered_eq K)

/-- The canonical filtered identification has the identity as every ambient component. -/
@[simp]
theorem identityFilteredIso_hom_underlying_f {C : Type uA} [Category.{vA} C]
    [HasZeroMorphisms C]
    (K : FilteredComplex C) (n : ℤ) :
    (underlyingMap (identityFilteredIso K).hom).f n = 𝟙 (K.underlying.X n) := by
  change DecreasingFilteredObject.forget.map ((eqToHom (identityFiltered_eq K)).f n) = _
  rw [HomologicalComplex.eqToHom_f, eqToHom_map]
  rfl

/-- Transport the existing representative and column comparisons along an equality of
filtered complexes, retaining the entire supplied spectral sequence. -/
def associationOfEq {C : Type uA} [Category.{vA} C] [Abelian C]
    {K L : FilteredComplex C} (h : K = L)
    {E : CohomologicalSpectralSequence C 0} (a : Association K E) : Association L E :=
  h ▸ a

/-- Transport sends each quotient comparison to the corresponding transported quotient. -/
theorem associationOfEq_pageIso {C : Type uA} [Category.{vA} C] [Abelian C]
    {K L : FilteredComplex C} (h : K = L)
    {E : CohomologicalSpectralSequence C 0} (a : Association K E) (r : ℕ) (n p : ℤ) :
    (associationOfEq h a).pageIso r n p = a.pageIso r n p ≪≫
      eqToIso (congrArg (fun T => Page.Representative.quotient T r n p) h) := by
  cases h
  simp [associationOfEq]

/-- Transport sends each column comparison to the corresponding transported graded column. -/
theorem associationOfEq_columnIso {C : Type uA} [Category.{vA} C] [Abelian C]
    {K L : FilteredComplex C} (h : K = L)
    {E : CohomologicalSpectralSequence C 0} (a : Association K E) (p : ℤ) :
    (associationOfEq h a).columnIso p = a.columnIso p ≪≫
      eqToIso (congrArg (fun T => GradedPiece.Column.complex T p) h) := by
  cases h
  simp [associationOfEq]

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F]

namespace SpectralSequence

namespace Realization

/-- The filtered model underlying a right-derived spectral-sequence realization. -/
@[stacks 0BKK "filtered model of a right-derived realization"]
noncomputable abbrev filtered {K : FilteredComplex A} (S : Realization F K) :
    FilteredComplex B :=
  model F S.resolution

/-- The associated cohomological spectral sequence of a right-derived realization. -/
@[stacks 0BKK "spectral sequence of a filtered right-derived realization"]
noncomputable abbrev sequence {K : FilteredComplex A} (S : Realization F K) :
    CohomologicalSpectralSequence B 0 :=
  S.associated.sequence

/-- The concrete association of a right-derived realization with its filtered model. -/
@[stacks 0BKK "association of a filtered right-derived realization"]
noncomputable abbrev association {K : FilteredComplex A} (S : Realization F K) :
    FilteredComplex.Association S.filtered S.sequence :=
  S.associated.association

/-- The first page of a realization is total right-derived cohomology of the graded pieces. -/
@[stacks 0BKK "first page of an unbounded filtered right-derived spectral sequence"]
noncomputable abbrev pageOneIso {G : A ⥤ B} [G.Additive] [G.PreservesMonomorphisms]
    [Functor.RightDerived.KInjective.HasDerived G]
    {K : FilteredComplex A} (S : Realization G K) (p q : ℤ) :
    (S.sequence.page 1).X (p, q) ≅ cochainCohomology G (K.gradedPiece p) (p + q) :=
  S.association.pageOneIso p q ≪≫ S.comparison.gradedPieceIso p (p + q)

/-- The forward first-page comparison is the association comparison followed by the model
graded-piece comparison. -/
@[simp, stacks 0BKK "forward first-page comparison for a right-derived realization"]
theorem pageOneIso_hom {G : A ⥤ B} [G.Additive] [G.PreservesMonomorphisms]
    [Functor.RightDerived.KInjective.HasDerived G]
    {K : FilteredComplex A} (S : Realization G K) (p q : ℤ) :
    (S.pageOneIso p q).hom =
      (S.association.pageOneIso p q).hom ≫
        (S.comparison.gradedPieceIso p (p + q)).hom := by
  rfl

/-- The inverse first-page comparison first returns through the model graded-piece comparison and
then through the association comparison. -/
@[simp, stacks 0BKK "inverse first-page comparison for a right-derived realization"]
theorem pageOneIso_inv {G : A ⥤ B} [G.Additive] [G.PreservesMonomorphisms]
    [Functor.RightDerived.KInjective.HasDerived G]
    {K : FilteredComplex A} (S : Realization G K) (p q : ℤ) :
    (S.pageOneIso p q).inv =
      (S.comparison.gradedPieceIso p (p + q)).inv ≫
        (S.association.pageOneIso p q).inv := by
  rfl

/-- The cohomology of the filtered model is total right-derived cohomology of the underlying
complex. -/
@[stacks 0BKK "abutment of an unbounded filtered right-derived spectral sequence"]
noncomputable abbrev targetIso {G : A ⥤ B} [G.Additive] [G.PreservesMonomorphisms]
    [Functor.RightDerived.KInjective.HasDerived G]
    {K : FilteredComplex A} (S : Realization G K) (n : ℤ) :
    S.filtered.underlying.homology n ≅ cochainCohomology G K.underlying n :=
  S.comparison.underlyingIso n

/-- The public first-page comparison is anchored to the actual graded resolution map,
cokernel comparison, and cochain unit. -/
@[reassoc]
theorem pageOneIso_normalization {K : FilteredComplex A} (S : Realization F K) (p q : ℤ) :
    (S.pageOneIso p q).hom ≫
        cochainCohomologyMap F (gradedPieceMap S.resolution.ι p) (p + q) =
      (S.association.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap
          (Model.gradedPieceEvaluation F S.resolution.complex p) (p + q) ≫
        cochainUnitHomology F (S.resolution.complex.gradedPiece p) (p + q) := by
  change ((S.association.pageOneIso p q).hom ≫
    (S.comparison.gradedPieceIso p (p + q)).hom) ≫ _ = _
  erw [Category.assoc, S.comparison.gradedPiece_normalization]
  rfl

/-- The public abutment comparison is normalized by the actual resolution and cochain unit. -/
@[reassoc]
theorem targetIso_normalization {K : FilteredComplex A} (S : Realization F K) (n : ℤ) :
    (S.targetIso n).hom ≫ cochainCohomologyMap F (underlyingMap S.resolution.ι) n =
      cochainUnitHomology F S.resolution.complex.underlying n :=
  S.comparison.underlying_normalization n

/-- A right-derived realization supplies the canonical existential association predicate. -/
@[stacks 0BKK "association of a right-derived spectral sequence"]
theorem isAssociated {K : FilteredComplex A} (S : Realization F K) :
    FilteredComplex.IsAssociated S.filtered S.sequence := sorry

end Realization

end SpectralSequence

end CategoryTheory.FilteredComplex.RightDerived
