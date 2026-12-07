module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.Functor.Additive.Constant
public import ReasLib.CategoryTheory.Monoidal.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Tower
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct.Sequential.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor

/-!
# Tensor Products and Sequential Derived Limits

This leaf owns the two variable-fixed composites formed from the derived
constant-diagram functor, fixed-factor derived tensoring, and the total right
derived sequential inverse limit. The construction is independent of any
particular coefficient category.
@stack 091J
@stack 091K
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit

section

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]
variable [MonoidalCategory A]
variable [h_monoidalPreadditive : MonoidalPreadditive (SequentialInverseSystem A)]
variable [∀ (K L : CochainComplex (SequentialInverseSystem A) ℤ),
  HomologicalComplex.HasMapBifunctor K L
    (curriedTensor (SequentialInverseSystem A)) (up ℤ)]
variable [HasLimitsOfShape ℕᵒᵖ A]
variable [h_lim_additive : (lim : SequentialInverseSystem A ⥤ A).Additive]
variable [h_derivedFunctor : HasDerivedFunctor A]

/-- The derived constant-diagram functor followed by fixed-right derived tensoring with `E`. -/
@[stacks 08U1 "fixed-right tensor before derived limit"]
noncomputable abbrev tensorRightFactor
    (E : DerivedCategory (SequentialInverseSystem A))
    [h_tensor : DerivedCategory.DerivedTensor.Right.Has (C := SequentialInverseSystem A)] :
    DerivedCategory A ⥤ DerivedCategory (SequentialInverseSystem A) :=
  (((Functor.const ℕᵒᵖ : A ⥤ SequentialInverseSystem A).mapDerivedCategory :
    DerivedCategory A ⥤ DerivedCategory (SequentialInverseSystem A)) ⋙
      DerivedCategory.DerivedTensor.Right.functor E)

/-- Tensor a derived object of `A` with a fixed derived sequential inverse system, then take the
total right derived inverse limit. -/
@[stacks 08U1, stacks 091J "fixed-right tensor derived limit"]
noncomputable abbrev tensorRight
    (E : DerivedCategory (SequentialInverseSystem A))
    [h_tensor : DerivedCategory.DerivedTensor.Right.Has (C := SequentialInverseSystem A)] :
    DerivedCategory A ⥤ DerivedCategory A :=
  tensorRightFactor E ⋙ functor A

/-- Fixed-left derived tensoring after the derived constant-diagram functor on `K`. This is the
endofunctor of derived sequential inverse systems that precedes the derived inverse limit. -/
@[stacks 08U1 "fixed-left tensor before derived limit"]
noncomputable abbrev tensorLeftFactor
    (K : DerivedCategory A)
    [h_tensor : DerivedCategory.DerivedTensor.Left.Has (C := SequentialInverseSystem A)] :
    DerivedCategory (SequentialInverseSystem A) ⥤
      DerivedCategory (SequentialInverseSystem A) :=
  DerivedCategory.DerivedTensor.Left.functor
    (((Functor.const ℕᵒᵖ : A ⥤ SequentialInverseSystem A).mapDerivedCategory :
      DerivedCategory A ⥤ DerivedCategory (SequentialInverseSystem A)).obj K)

/-- Tensor a fixed derived object of `A` with a variable derived sequential inverse system, then
take the total right derived inverse limit. -/
@[stacks 08U1, stacks 091K "fixed-left tensor derived limit"]
noncomputable abbrev tensorLeft
    (K : DerivedCategory A)
    [h_tensor : DerivedCategory.DerivedTensor.Left.Has (C := SequentialInverseSystem A)] :
    DerivedCategory (SequentialInverseSystem A) ⥤ DerivedCategory A :=
  tensorLeftFactor K ⋙ functor A

end

section Modules

variable {R : Type u} [CommRing R]

/-- For modules, fixed-left tensoring evaluates to the tower of stagewise derived tensors.
The isomorphism is between functors in the system variable, so it is natural in the system;
its components are isomorphisms of towers, including all transition maps.  We state existence
in `Prop` rather than select comparison data from an unproved existence statement. -/
@[stacks 091K "stagewise tensor comparison, natural in the system"]
theorem tensorLeftFactor_tower_comparison (K : DerivedCategory (ModuleCat R)) :
    Nonempty
      (tensorLeftFactor K ⋙ Stage.towerFunctor (ModuleCat R) ≅
        Stage.towerFunctor (ModuleCat R) ⋙
          (Functor.whiskeringRight ℕᵒᵖ (DerivedCategory (ModuleCat R))
            (DerivedCategory (ModuleCat R))).obj
              (DerivedCategory.DerivedTensor.Left.functor K)) := sorry

/-- The fixed-right construction evaluates to fixed-right derived tensoring at each stage,
naturally in its variable left argument. -/
@[stacks 091J "fixed-right evaluation comparison"]
theorem tensorRightFactor_evaluation_comparison
    (E : DerivedCategory (SequentialInverseSystem (ModuleCat R))) (n : ℕ) :
    Nonempty
      (tensorRightFactor E ⋙ Stage.derivedEvaluation (ModuleCat R) n ≅
        DerivedCategory.DerivedTensor.Right.functor
          ((Stage.derivedEvaluation (ModuleCat R) n).obj E)) := sorry

/-- Both fixed-factor constructions represent the same ordered tensor `Δ(K) ⊗ᴸ E`.
This compares the two derivations without exchanging the tensor factors. -/
@[stacks 091J "fixed-right and fixed-left tensor comparison"]
theorem tensorRightFactor_tensorLeftFactor_comparison
    (E : DerivedCategory (SequentialInverseSystem (ModuleCat R)))
    (K : DerivedCategory (ModuleCat R)) :
    Nonempty ((tensorRightFactor E).obj K ≅ (tensorLeftFactor K).obj E) := sorry

/-- The fixed-right construction has the same stagewise tensor tower, with its transition
maps, as the fixed-left construction used in the distinguished-triangle formulation. -/
@[stacks 091J "fixed-right tower comparison"]
theorem tensorRightFactor_tower_comparison
    (E : DerivedCategory (SequentialInverseSystem (ModuleCat R)))
    (K : DerivedCategory (ModuleCat R)) :
    Nonempty
      (Stage.tower ((tensorRightFactor E).obj K) ≅
        Stage.tower E ⋙ DerivedCategory.DerivedTensor.Left.functor K) := by
  obtain ⟨e⟩ := tensorRightFactor_tensorLeftFactor_comparison E K
  obtain ⟨t⟩ := tensorLeftFactor_tower_comparison K
  exact ⟨(Stage.towerFunctor (ModuleCat R)).mapIso e ≪≫ t.app E⟩

/-- Taking derived inverse limits preserves the comparison of the two fixed-factor forms. -/
@[stacks 091J, stacks 091K "comparison after derived inverse limit"]
theorem tensorRight_tensorLeft_comparison
    [HasDerivedFunctor (ModuleCat R)]
    (E : DerivedCategory (SequentialInverseSystem (ModuleCat R)))
    (K : DerivedCategory (ModuleCat R)) :
    Nonempty ((tensorRight E).obj K ≅ (tensorLeft K).obj E) := by
  obtain ⟨e⟩ := tensorRightFactor_tensorLeftFactor_comparison E K
  exact ⟨(functor (ModuleCat R)).mapIso e⟩

end Modules

end CategoryTheory.DerivedLimit
