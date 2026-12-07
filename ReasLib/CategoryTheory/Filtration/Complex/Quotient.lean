module

public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Subquotient
public import ReasLib.CategoryTheory.Filtration.Quotient.Preadditive
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Subquotient.Preadditive
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Subquotient.IsIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotients of Filtered Complexes

This module lifts the quotient-by-a-filtration-stage functor from filtered objects to cochain
complexes and exposes the canonical map from the underlying complex to each quotient.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The functor sending a filtered cochain complex to its quotient by `F^p`.

This is the cochain-complex owner for quotient constructions.  Statements about a fixed quotient
should use `quotientFunctor p` and its object/map computations instead of rebuilding
`mapHomologicalComplex` at each use site.
-/
@[stacks 0BKI "filtered-complex quotient functor"]
noncomputable abbrev quotientFunctor (p : ℤ) :
    FilteredComplex A ⥤ CochainComplex A ℤ :=
  (DecreasingFilteredObject.quotientFunctor (C := A) p).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The quotient cochain complex `K / F^p K`, computed degreewise. -/
@[stacks 0BKI "filtered-complex quotient"]
abbrev quotient (K : FilteredComplex A) (p : ℤ) : CochainComplex A ℤ :=
  (quotientFunctor p).obj K

@[simp]
theorem quotientFunctor_obj (K : FilteredComplex A) (p : ℤ) :
    (quotientFunctor p).obj K = K.quotient p := rfl

/-- The map on quotient complexes induced by a morphism of filtered complexes. -/
@[stacks 0BKI "filtered-complex quotient map"]
abbrev quotientMap {K L : FilteredComplex A} (f : K ⟶ L) (p : ℤ) :
    K.quotient p ⟶ L.quotient p :=
  (quotientFunctor p).map f

@[simp]
theorem quotientFunctor_map {K L : FilteredComplex A} (f : K ⟶ L) (p : ℤ) :
    (quotientFunctor p).map f = K.quotientMap f p := rfl

/-- The degreewise quotient projections commute with the differentials. -/
@[reassoc, stacks 0BKI "naturality of the filtered-complex quotient projection"]
theorem underlyingToQuotient_comm (K : FilteredComplex A) (p i j : ℤ)
    (_ : (ComplexShape.up ℤ).Rel i j) :
    cokernel.π ((K.X i).filtration.stage p).arrow ≫ (K.quotient p).d i j =
      K.underlying.d i j ≫ cokernel.π ((K.X j).filtration.stage p).arrow := sorry

/-- The canonical morphism from the underlying complex to the quotient `K / F^p K`. -/
@[stacks 0BKI "underlying complex to filtration quotient"]
noncomputable def underlyingToQuotient (K : FilteredComplex A) (p : ℤ) :
    K.underlying ⟶ K.quotient p where
  f n := cokernel.π ((K.X n).filtration.stage p).arrow
  comm' := underlyingToQuotient_comm K p

/-- The filtration subquotient complex `F^p K / F^q K` for `p ≤ q`. -/
@[stacks 0BKI "filtered cochain-complex subquotient"]
abbrev subquotient (K : FilteredComplex A) {p q : ℤ} (hpq : p ≤ q) :
    CochainComplex A ℤ :=
  HomologicalComplex.Filtered.Subquotient.complex K hpq

/-- The map on filtration subquotient complexes induced by a filtered-complex morphism. -/
@[stacks 0BKI "map of filtered cochain-complex subquotients"]
abbrev subquotientMap {K L : FilteredComplex A} (f : K ⟶ L)
    {p q : ℤ} (hpq : p ≤ q) : K.subquotient hpq ⟶ L.subquotient hpq :=
  HomologicalComplex.Filtered.Subquotient.map f hpq

/-- The functor taking a filtered cochain complex to a fixed filtration subquotient. -/
@[stacks 0BKI "filtered cochain-complex subquotient functor"]
abbrev subquotientFunctor {p q : ℤ} (hpq : p ≤ q) :
    FilteredComplex A ⥤ CochainComplex A ℤ :=
  HomologicalComplex.Filtered.Subquotient.functor hpq

/-- The degreewise cokernel projections form the canonical map to a graded-piece complex. -/
noncomputable def stageToGradedPiece (K : FilteredComplex A) (p : ℤ) :
    K.stage p ⟶ K.gradedPiece p where
  f n := cokernel.π ((K.X n).succInclusion p)
  comm' i j _ := by
    change cokernel.π ((K.X i).succInclusion p) ≫ (K.d i j).gradedPieceMap p =
      (K.d i j).stageMap p ≫ cokernel.π ((K.X j).succInclusion p)
    exact cokernel.π_desc _ _ _

/-- The projection to the graded piece kills the successor stage. -/
@[reassoc (attr := simp)]
theorem stageComparison_stageToGradedPiece (K : FilteredComplex A) (p : ℤ) :
    K.stageComparison (show p ≤ p + 1 by omega) ≫ stageToGradedPiece K p = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  exact cokernel.condition _

/-- The actual graded-piece complex is a cokernel of the successor-stage comparison. -/
noncomputable def gradedPieceIsCokernel (K : FilteredComplex A) (p : ℤ) :
    IsColimit (CokernelCofork.ofπ (stageToGradedPiece K p)
      (stageComparison_stageToGradedPiece K p)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  exact (isColimitMapCoconeCoforkEquiv' (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
    (stageComparison_stageToGradedPiece K p)).symm
      (cokernelIsCokernel ((K.X n).succInclusion p))

/-- The successor subquotient and the actual degreewise graded piece are the same cokernel.
Both directions are induced by their cokernel projections. -/
noncomputable def successorSubquotientIsoGradedPiece (K : FilteredComplex A) (p : ℤ) :
    K.subquotient (show p ≤ p + 1 by omega) ≅ K.gradedPiece p :=
  (cokernelIsCokernel (K.stageComparison (show p ≤ p + 1 by omega))).coconePointUniqueUpToIso
    (gradedPieceIsCokernel K p)

/-- The successor-subquotient identification preserves the canonical projections. -/
@[reassoc (attr := simp)]
theorem successorSubquotientIsoGradedPiece_π (K : FilteredComplex A) (p : ℤ) :
    cokernel.π (K.stageComparison (show p ≤ p + 1 by omega)) ≫
        (successorSubquotientIsoGradedPiece K p).hom = stageToGradedPiece K p :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (K.stageComparison (show p ≤ p + 1 by omega)))
    (gradedPieceIsCokernel K p) WalkingParallelPair.one

/-- Naturality of the actual projection to a graded piece. -/
@[reassoc]
theorem stageToGradedPiece_naturality {K L : FilteredComplex A} (f : K ⟶ L) (p : ℤ) :
    stageMap f p ≫ stageToGradedPiece L p =
      stageToGradedPiece K p ≫ gradedPieceMap f p := by
  apply HomologicalComplex.hom_ext
  intro n
  change (f.f n).stageMap p ≫ cokernel.π ((L.X n).succInclusion p) =
    cokernel.π ((K.X n).succInclusion p) ≫ (f.f n).gradedPieceMap p
  exact (cokernel.π_desc _ _ _).symm

/-- The successor-subquotient identification is natural in the filtered complex. -/
@[reassoc]
theorem successorSubquotientIsoGradedPiece_naturality {K L : FilteredComplex A}
    (f : K ⟶ L) (p : ℤ) :
    subquotientMap f (show p ≤ p + 1 by omega) ≫
        (successorSubquotientIsoGradedPiece L p).hom =
      (successorSubquotientIsoGradedPiece K p).hom ≫ gradedPieceMap f p := by
  apply (cancel_epi (cokernel.π (K.stageComparison (show p ≤ p + 1 by omega)))).1
  dsimp only [subquotientMap, HomologicalComplex.Filtered.Subquotient.map]
  rw [← Category.assoc, cokernel.π_desc, Category.assoc,
    successorSubquotientIsoGradedPiece_π, stageToGradedPiece_naturality,
    ← Category.assoc, successorSubquotientIsoGradedPiece_π]

end CategoryTheory.FilteredComplex
