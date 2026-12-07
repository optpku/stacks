module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import ReasLib.CategoryTheory.Monoidal.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact colimits of flat objects

Flatness is stable under a colimit when that colimit is exact and tensoring in the varying
factor preserves it.  This categorical owner is shared by graded modules, complexes, sheaves,
and later base-change-stable flatness properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v uI vI

namespace CategoryTheory.MonoidalCategory.IsFlat

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
/- The colimit varies the flat factor in the second tensor slot of each test
short exact sequence, so the relevant comparison is supplied by `tensorLeft`. -/
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An exact colimit of flat objects is flat when tensoring in the other variable preserves the
colimit. -/
@[stacks 06YR "flat-object exact-colimit companion"]
theorem colimit_of_exact (F : I ⥤ C) (hF : ∀ i, IsFlat (F.obj i)) :
    IsFlat (colimit F) := by
  let T : C ⥤ I ⥤ C := (F ⋙ tensoringRight C).flip
  haveI : PreservesFiniteLimits T :=
    preservesFiniteLimits_of_evaluation T (fun i ↦ by
      change PreservesFiniteLimits (tensorRight (F.obj i))
      letI := hF i
      infer_instance)
  haveI : PreservesFiniteColimits T :=
    preservesFiniteColimits_of_evaluation T (fun i ↦ by
      change PreservesFiniteColimits (tensorRight (F.obj i))
      letI := hF i
      infer_instance)
  let e : T ⋙ colim ≅ tensorRight (colimit F) := NatIso.ofComponents
    (fun X ↦ (preservesColimitIso (tensorLeft X) F).symm)
    (by
      intro X Y f
      apply colimit.hom_ext
      intro i
      dsimp [T]
      change colimit.ι (F ⋙ tensorLeft X) i ≫
          colimMap ((F ⋙ tensoringRight C).flip.map f) ≫
            (preservesColimitIso (tensorLeft Y) F).inv =
        colimit.ι (F ⋙ tensorLeft X) i ≫
          (preservesColimitIso (tensorLeft X) F).inv ≫ f ▷ colimit F
      rw [ι_colimMap_assoc]
      change (f ▷ F.obj i) ≫ colimit.ι (F ⋙ tensorLeft Y) i ≫
          (preservesColimitIso (tensorLeft Y) F).inv =
        colimit.ι (F ⋙ tensorLeft X) i ≫
          (preservesColimitIso (tensorLeft X) F).inv ≫ f ▷ colimit F
      rw [ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
      exact (whisker_exchange f (colimit.ι F i)).symm)
  exact ⟨ObjectProperty.prop_of_iso (exactFunctor C C) e
    ⟨comp_preservesFiniteLimits T colim, comp_preservesFiniteColimits T colim⟩⟩

end CategoryTheory.MonoidalCategory.IsFlat
