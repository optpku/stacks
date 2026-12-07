module

public import ReasLib.CategoryTheory.Filtration.Complex.Quotient
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Postcomposition
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Chain-level models of a target-filtered Hom complex

The filtration in Stacks 0G1X is `Hom(N, FᵖJ) ⊆ Hom(N, J)`.  A model records
explicit chain isomorphisms, including the quotient comparison, and their compatibility
with the canonical inclusions and projections.  In particular the graded comparison
cannot be changed independently of the stage comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.CochainComplex

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Explicit chain-level comparison with the filtered Hom complex out of `N`.

For a termwise split target filtration the graded comparison is induced by
`Hom(N, FᵖJ) ⟶ Hom(N, grᵖJ)`.  Keeping its projection square is essential:
an unrelated isomorphism on graded cohomology is insufficient. -/
structure HomModel (N : CochainComplex A ℤ) (J : FilteredComplex A)
    (F : FilteredComplex AddCommGrpCat.{v}) where
  /-- Comparison with the whole Hom complex. -/
  underlyingIso : F.underlying ≅ CochainComplex.HomComplex N J.underlying
  /-- Comparison with each filtration stage of the Hom complex. -/
  stageIso : ∀ p : ℤ, F.stage p ≅ CochainComplex.HomComplex N (J.stage p)
  /-- The stages are included by postcomposition with `FᵖJ ⟶ J`. -/
  stageInclusion_hom : ∀ p : ℤ,
    F.stageInclusion p ≫ underlyingIso.hom =
      (stageIso p).hom ≫ homComplexPostcomp (J.stageInclusion p)
  /-- Comparison with the Hom complex into each graded piece. -/
  gradedIso : ∀ p : ℤ,
    F.gradedPiece p ≅ CochainComplex.HomComplex N (J.gradedPiece p)
  /-- The graded comparison is induced by the canonical stage projection. -/
  stageToGradedPiece_hom : ∀ p : ℤ,
    F.stageToGradedPiece p ≫ (gradedIso p).hom =
      (stageIso p).hom ≫ homComplexPostcomp (J.stageToGradedPiece p)

namespace HomModel

/-- Fixing the stage comparison fixes the graded comparison: the canonical projection
to the graded piece is an epimorphism. -/
theorem gradedIso_hom_ext
    {N : CochainComplex A ℤ} {J : FilteredComplex A}
    {F : FilteredComplex AddCommGrpCat.{v}}
    (H H' : HomModel N J F) (p : ℤ)
    (hstage : (H.stageIso p).hom = (H'.stageIso p).hom) :
    (H.gradedIso p).hom = (H'.gradedIso p).hom := by
  letI : Epi (F.stageToGradedPiece p) :=
    Cofork.IsColimit.epi (F.gradedPieceIsCokernel p)
  apply (cancel_epi (F.stageToGradedPiece p)).1
  rw [H.stageToGradedPiece_hom, H'.stageToGradedPiece_hom, hstage]

/-- A filtered map represents postcomposition with `g` when its whole-complex and
stage comparisons commute.  No assertion about Ext or spectral-sequence pages is assumed. -/
structure IsCompatible {N : CochainComplex A ℤ} {J J' : FilteredComplex A}
    {F F' : FilteredComplex AddCommGrpCat.{v}}
    (H : HomModel N J F) (H' : HomModel N J' F')
    (φ : F ⟶ F') (g : J ⟶ J') : Prop where
  /-- The whole-complex square. -/
  underlying_hom : underlyingMap φ ≫ H'.underlyingIso.hom =
    H.underlyingIso.hom ≫ homComplexPostcomp (underlyingMap g)
  /-- The square on each stage. -/
  stage_hom : ∀ p : ℤ, stageMap φ p ≫ (H'.stageIso p).hom =
    (H.stageIso p).hom ≫ homComplexPostcomp (stageMap g p)

/-- The graded square follows from the stage square and the canonical quotient projections. -/
theorem IsCompatible.graded_hom
    {N : CochainComplex A ℤ} {J J' : FilteredComplex A}
    {F F' : FilteredComplex AddCommGrpCat.{v}}
    {H : HomModel N J F} {H' : HomModel N J' F'}
    {φ : F ⟶ F'} {g : J ⟶ J'} (h : IsCompatible H H' φ g) (p : ℤ) :
    gradedPieceMap φ p ≫ (H'.gradedIso p).hom =
      (H.gradedIso p).hom ≫ homComplexPostcomp (gradedPieceMap g p) := by
  letI : Epi (F.stageToGradedPiece p) :=
    Cofork.IsColimit.epi (F.gradedPieceIsCokernel p)
  apply (cancel_epi (F.stageToGradedPiece p)).1
  calc
    F.stageToGradedPiece p ≫ gradedPieceMap φ p ≫ (H'.gradedIso p).hom =
        stageMap φ p ≫ F'.stageToGradedPiece p ≫ (H'.gradedIso p).hom := by
      rw [← stageToGradedPiece_naturality_assoc]
    _ = stageMap φ p ≫ (H'.stageIso p).hom ≫
        homComplexPostcomp (J'.stageToGradedPiece p) := by
      rw [H'.stageToGradedPiece_hom]
    _ = (H.stageIso p).hom ≫ homComplexPostcomp (stageMap g p) ≫
        homComplexPostcomp (J'.stageToGradedPiece p) := by
      rw [← Category.assoc, h.stage_hom, Category.assoc]
    _ = (H.stageIso p).hom ≫ homComplexPostcomp (J.stageToGradedPiece p) ≫
        homComplexPostcomp (gradedPieceMap g p) := by
      rw [← homComplexPostcomp_comp, stageToGradedPiece_naturality,
        homComplexPostcomp_comp]
    _ = F.stageToGradedPiece p ≫ (H.gradedIso p).hom ≫
        homComplexPostcomp (gradedPieceMap g p) := by
      rw [← Category.assoc, ← H.stageToGradedPiece_hom, Category.assoc]

end HomModel

end CategoryTheory.FilteredComplex
