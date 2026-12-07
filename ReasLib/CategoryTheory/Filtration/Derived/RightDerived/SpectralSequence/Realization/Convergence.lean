module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.Views
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.StageCohomology
public import ReasLib.CategoryTheory.Filtration.Complex.ConvergenceCriteria
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Convergence of unbounded filtered right-derived realizations

Stagewise vanishing and stabilization imply boundedness, finite abutment filtrations, and convergence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open Functor.RightDerived.Homotopy

noncomputable section

universe w wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F]

namespace SpectralSequence.Realization

/-- Stagewise vanishing and stabilization make a right-derived realization bounded. -/
@[stacks 0BKK "boundedness of an unbounded filtered right-derived spectral sequence"]
theorem isBounded {K : FilteredComplex A} (S : Realization F K)
    (hvanish : StageCohomology.eventuallyVanishesAbove F K)
    (hstabilize : StageCohomology.eventuallyStabilizesBelow F K) :
    S.sequence.IsBounded := sorry

/-- Stagewise vanishing and stabilization make the induced cohomology filtrations finite. -/
@[stacks 0BKK "finite filtration from an unbounded filtered right-derived spectral sequence"]
theorem finite {K : FilteredComplex A} (S : Realization F K)
    (hvanish : StageCohomology.eventuallyVanishesAbove F K)
    (hstabilize : StageCohomology.eventuallyStabilizesBelow F K) :
    FilteredComplex.Cohomology.Filtration.IsFinite S.filtered := by
  intro n
  obtain ⟨a, ha⟩ := hstabilize n
  obtain ⟨b, hb⟩ := hvanish n
  haveI : IsIso (cochainCohomologyMap F (K.stageInclusion a) n) := ha le_rfl
  have hsq := (S.comparison.stageInclusionSq a n).w
  have heq : S.filtered.cohomologyMap a n =
      (S.comparison.stageIso a n).hom ≫
        cochainCohomologyMap F (K.stageInclusion a) n ≫
          (S.comparison.underlyingIso n).inv := by
    rw [← Category.assoc, ← hsq]
    simp
  haveI : IsIso (S.filtered.cohomologyMap a n) := by
    rw [heq]
    infer_instance
  refine ⟨a, b, ?_, ?_⟩
  · change imageSubobject (S.filtered.cohomologyMap a n) = ⊤
    rw [imageSubobject_mono, Subobject.mk_eq_top_of_isIso]
  · have hz : IsZero ((S.filtered.stage b).homology n) :=
      (hb le_rfl).of_iso (S.comparison.stageIso b n)
    change imageSubobject (S.filtered.cohomologyMap b n) = ⊥
    rw [hz.eq_of_src (S.filtered.cohomologyMap b n) 0, imageSubobject_zero]

/-- Stagewise vanishing and stabilization imply convergence of a right-derived realization. -/
@[stacks 0BKK "convergence of an unbounded filtered right-derived spectral sequence"]
theorem converges {K : FilteredComplex A} (S : Realization F K)
    (hvanish : StageCohomology.eventuallyVanishesAbove F K)
    (hstabilize : StageCohomology.eventuallyStabilizesBelow F K) :
    FilteredComplex.Cohomology.Convergence.Converges S.filtered S.sequence := by
  apply FilteredComplex.StageCohomology.associated_converges S.filtered S.sequence
    ⟨S.association⟩
  · intro n
    obtain ⟨b, hb⟩ := hvanish n
    exact ⟨b, fun p hp => (hb hp).of_iso (S.comparison.stageIso p n)⟩
  · intro n
    obtain ⟨a, ha⟩ := hstabilize n
    refine ⟨a, ?_⟩
    intro p hp
    haveI : IsIso (cochainCohomologyMap F (K.stageInclusion p) n) := ha hp
    have hsq := (S.comparison.stageInclusionSq p n).w
    have heq : S.filtered.cohomologyMap p n =
        (S.comparison.stageIso p n).hom ≫
          cochainCohomologyMap F (K.stageInclusion p) n ≫
            (S.comparison.underlyingIso n).inv := by
      rw [← Category.assoc, ← hsq]
      simp
    rw [heq]
    infer_instance

/-- Generic model stage criteria imply boundedness of the right-derived realization. -/
@[stacks 0BKK "generic-model boundedness of an unbounded filtered right-derived realization"]
theorem isBounded_of_generic {K : FilteredComplex A} (S : Realization F K)
    (hvanish : FilteredComplex.StageCohomology.eventuallyVanishesAbove
      (model F S.resolution))
    (hstabilize : FilteredComplex.StageCohomology.eventuallyStabilizesBelow
      (model F S.resolution)) :
    S.sequence.IsBounded := sorry

/-- Generic model stage criteria imply finite abutment filtrations of the realization. -/
@[stacks 0BKK "generic-model finite filtration of an unbounded filtered right-derived realization"]
theorem finite_of_generic {K : FilteredComplex A} (S : Realization F K)
    (hvanish : FilteredComplex.StageCohomology.eventuallyVanishesAbove
      (model F S.resolution))
    (hstabilize : FilteredComplex.StageCohomology.eventuallyStabilizesBelow
      (model F S.resolution)) :
    FilteredComplex.Cohomology.Filtration.IsFinite S.filtered := by
  intro n
  obtain ⟨a, ha⟩ := hstabilize n
  obtain ⟨b, hb⟩ := hvanish n
  haveI : IsIso (S.filtered.cohomologyMap a n) := ha le_rfl
  refine ⟨a, b, ?_, ?_⟩
  · change imageSubobject (S.filtered.cohomologyMap a n) = ⊤
    rw [imageSubobject_mono, Subobject.mk_eq_top_of_isIso]
  · change imageSubobject (S.filtered.cohomologyMap b n) = ⊥
    rw [(hb le_rfl).eq_of_src (S.filtered.cohomologyMap b n) 0, imageSubobject_zero]

/-- Generic model stage criteria imply convergence of the right-derived realization. -/
@[stacks 0BKK "generic-model convergence of an unbounded filtered right-derived realization"]
theorem converges_of_generic {K : FilteredComplex A} (S : Realization F K)
    (hvanish : FilteredComplex.StageCohomology.eventuallyVanishesAbove
      (model F S.resolution))
    (hstabilize : FilteredComplex.StageCohomology.eventuallyStabilizesBelow
      (model F S.resolution)) :
    FilteredComplex.Cohomology.Convergence.Converges S.filtered S.sequence := by
  exact FilteredComplex.StageCohomology.associated_converges S.filtered S.sequence
    ⟨S.association⟩ hvanish hstabilize

end SpectralSequence.Realization

end CategoryTheory.FilteredComplex.RightDerived
