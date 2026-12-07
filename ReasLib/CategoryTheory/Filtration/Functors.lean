module

public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import ReasLib.CategoryTheory.Filtration.Preadditive
public import ReasLib.CategoryTheory.GradedObject.Instances

/-!
# Functors on Filtered Objects

This module owns the category-independent functors attached to a filtered object:
stage evaluation, quotients by a stage, and the associated-graded construction. Complex-level
facades import this file; the owner does not depend on the cochain-complex specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject

section StagePreadditive

variable [Preadditive C]

/-- The induced map on filtration stages preserves addition. -/
private theorem Hom.stageMap_add {X Y : DecreasingFilteredObject C} (f g : X ⟶ Y) (p : ℤ) :
    (f + g).stageMap p = f.stageMap p + g.stageMap p := by
  apply (cancel_mono (Y.filtration.stage p).arrow).1
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- The filtration-stage functor is additive in a preadditive ambient category. -/
@[stacks 0121 "filtration stage functor is additive"]
instance (p : ℤ) : (Stage.functor p : DecreasingFilteredObject C ⥤ C).Additive where
  map_add {X Y : DecreasingFilteredObject C} {f g : X ⟶ Y} := Hom.stageMap_add f g p

end StagePreadditive

section Graded

variable [HasZeroMorphisms C] [HasCokernels C]

section Preadditive

variable [Preadditive C]

/-- The induced map on graded pieces preserves addition. -/
private theorem Hom.gradedPieceMap_add {X Y : DecreasingFilteredObject C} (f g : X ⟶ Y) (p : ℤ) :
    (f + g).gradedPieceMap p = f.gradedPieceMap p + g.gradedPieceMap p := by
  refine (cancel_epi (cokernel.π (X.filtration.succInclusion p))).1 ?_
  simp [Hom.gradedPieceMap, Hom.stageMap_add]

/-- The induced map on associated graded objects preserves addition. -/
private theorem Hom.associatedGradedMap_add {X Y : DecreasingFilteredObject C} (f g : X ⟶ Y) :
    (f + g).associatedGradedMap = f.associatedGradedMap + g.associatedGradedMap := by
  funext p
  exact Hom.gradedPieceMap_add f g p

instance :
    (associatedGradedFunctor : DecreasingFilteredObject C ⥤ GradedObject ℤ C).Additive where
  map_add {X Y f g} := Hom.associatedGradedMap_add (X := X) (Y := Y) f g

end Preadditive

end Graded

end DecreasingFilteredObject

end CategoryTheory
