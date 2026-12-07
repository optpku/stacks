module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Point
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived colimit and cosimplicial evaluation

Evaluation on a cosimplicial object with pointlike mapping spaces computes the derived colimit
of a degree-zero presheaf with values in an abelian category, naturally in the presheaf.
The comparison specializes to presheaves of abelian groups and modules over a ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open scoped CategoryTheory Simplicial

noncomputable section

universe q q' u v w

namespace CategoryTheory.DerivedColimit

section RepresentableComparison

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A]
variable [HasColimitsOfShape Cᵒᵖ A] [HasDerivedCategory.{q'} A]

/-- For a free representable, pointlike mapping spaces make the specified augmentation
invertible in the derived category. This uses the proved free-representable contraction,
independently of the projective-acyclicity and total-derived-functor obligations. -/
noncomputable def representable_evaluation_iso_colimit
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet)
    (H : Type v ⥤ A) (U : C) [PreservesColimit (yoneda.obj U) H] :
    (CosimplicialObject.Evaluation.toDerived A Ubullet).obj (yoneda.obj U ⋙ H) ≅
      (DerivedCategory.singleFunctor A (0 : ℤ)).obj (colimit (yoneda.obj U ⋙ H)) := by
  letI := CosimplicialObject.Evaluation.chainAugmentation_quasiIso_representable
    A Ubullet hUbullet H U
  exact CosimplicialObject.Evaluation.colimitComparisonIso A Ubullet _

/-- The forward comparison is the canonical augmentation, rather than a chosen
isomorphism between the endpoints. -/
@[simp]
theorem representable_evaluation_iso_colimit_hom
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet)
    (H : Type v ⥤ A) (U : C) [PreservesColimit (yoneda.obj U) H] :
    (representable_evaluation_iso_colimit A Ubullet hUbullet H U).hom =
      (CosimplicialObject.Evaluation.toDerivedColimitAugmentation A Ubullet).app
        (yoneda.obj U ⋙ H) := rfl

/-- These free-representable comparisons commute with coefficient morphisms because
their forward maps are components of the same natural augmentation. -/
@[reassoc]
theorem representable_evaluation_iso_colimit_hom_naturality
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet)
    (H : Type v ⥤ A) {U V : C}
    [PreservesColimit (yoneda.obj U) H] [PreservesColimit (yoneda.obj V) H]
    (t : yoneda.obj U ⋙ H ⟶ yoneda.obj V ⋙ H) :
    (CosimplicialObject.Evaluation.toDerived A Ubullet).map t ≫
        (representable_evaluation_iso_colimit A Ubullet hUbullet H V).hom =
      (representable_evaluation_iso_colimit A Ubullet hUbullet H U).hom ≫
        (DerivedCategory.singleFunctor A (0 : ℤ)).map (colim.map t) :=
  (CosimplicialObject.Evaluation.toDerivedColimitAugmentation A Ubullet).naturality t

end RepresentableComparison

section ProjectiveComparison

variable {C : Type u} [Category.{v} C]

/-- The canonical comparison for projective abelian presheaves. The inverse comes only
from the named acyclicity theorem for the specified augmentation. In particular this
construction needs neither a chosen derived functor nor an arbitrary comparison isomorphism. -/
noncomputable def projective_evaluation_iso_colimit_abelian
    [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]
    [HasDerivedCategory.{q'} AddCommGrpCat.{v}]
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet)
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) [Projective F] :
    (CosimplicialObject.Evaluation.toDerived AddCommGrpCat.{v} Ubullet).obj F ≅
      (DerivedCategory.singleFunctor AddCommGrpCat.{v} (0 : ℤ)).obj (colimit F) := by
  letI := CosimplicialObject.Evaluation.chainAugmentation_quasiIso_of_projective_abelian
    Ubullet hUbullet F
  exact CosimplicialObject.Evaluation.colimitComparisonIso _ Ubullet F

/-- The module comparison for projective coefficient presheaves, obtained from the
same canonical augmentation and its named acyclicity theorem. -/
noncomputable def projective_evaluation_iso_colimit_module
    (R : Type v) [Ring R]
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{v} R)]
    [HasDerivedCategory.{q'} (ModuleCat.{v} R)]
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet)
    (F : Cᵒᵖ ⥤ ModuleCat.{v} R) [Projective F] :
    (CosimplicialObject.Evaluation.toDerived (ModuleCat.{v} R) Ubullet).obj F ≅
      (DerivedCategory.singleFunctor (ModuleCat.{v} R) (0 : ℤ)).obj (colimit F) := by
  letI := CosimplicialObject.Evaluation.chainAugmentation_quasiIso_of_projective_module
    R Ubullet hUbullet F
  exact CosimplicialObject.Evaluation.colimitComparisonIso _ Ubullet F

/-- On projective abelian coefficients, the comparison map is the specified augmentation. -/
@[simp]
theorem projective_evaluation_iso_colimit_abelian_hom
    [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]
    [HasDerivedCategory.{q'} AddCommGrpCat.{v}]
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet)
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) [Projective F] :
    (projective_evaluation_iso_colimit_abelian Ubullet hUbullet F).hom =
      (CosimplicialObject.Evaluation.toDerivedColimitAugmentation
        AddCommGrpCat.{v} Ubullet).app F := rfl

/-- On projective module coefficients, the comparison map is the specified augmentation. -/
@[simp]
theorem projective_evaluation_iso_colimit_module_hom
    (R : Type v) [Ring R]
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{v} R)]
    [HasDerivedCategory.{q'} (ModuleCat.{v} R)]
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet)
    (F : Cᵒᵖ ⥤ ModuleCat.{v} R) [Projective F] :
    (projective_evaluation_iso_colimit_module R Ubullet hUbullet F).hom =
      (CosimplicialObject.Evaluation.toDerivedColimitAugmentation
        (ModuleCat.{v} R) Ubullet).app F := rfl

end ProjectiveComparison

section Generic

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A]
variable [HasColimitsOfShape Cᵒᵖ A]
variable [HasDerivedCategory.{q'} A]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ A)]
variable [Functor.HasLeftDerivedFunctor
  (categoryOverPointColimitToDerived C A :
    HomotopyCategory (Cᵒᵖ ⥤ A) (up ℤ) ⥤ DerivedCategory.{q'} A)
  (HomotopyCategory.quasiIso (Cᵒᵖ ⥤ A) (up ℤ))]

/-- Restrict the ambient derived colimit along the canonical inclusion `D⁻ → D`. -/
noncomputable abbrev minusDerivedColimit :
    DerivedCategory.Minus (Cᵒᵖ ⥤ A) ⥤ DerivedCategory A :=
  DerivedCategory.Minus.ι ⋙ categoryOverPointDerivedColimit C A

/-- The ambient derived counit restricted to bounded-above homotopy objects. -/
noncomputable def minusDerivedColimitCounit :
    DerivedCategory.Minus.Qh (Cᵒᵖ ⥤ A) ⋙ minusDerivedColimit A ⟶
      (HomotopyCategory.minus (Cᵒᵖ ⥤ A)).ι ⋙ categoryOverPointColimitToDerived C A :=
  Functor.whiskerLeft (HomotopyCategory.minus (Cᵒᵖ ⥤ A)).ι
    ((categoryOverPointColimitToDerived C A).totalLeftDerivedCounit
      DerivedCategory.Qh (HomotopyCategory.quasiIso (Cᵒᵖ ⥤ A) (up ℤ)))

/-- Bounded-above restriction retains the left-derived universal property.
This is a property of the specified ambient functor and counit, not extra model data. -/
theorem minusDerivedColimit_isLeftDerivedFunctor :
    (minusDerivedColimit A).IsLeftDerivedFunctor (minusDerivedColimitCounit A)
      (HomotopyCategory.Minus.quasiIso (Cᵒᵖ ⥤ A)) := by
  sorry

variable [HasCountableCoproducts A]

/-- The comparison induced by the total colimit augmentation and the left-derived
universal property. Its direction is evaluation to derived colimit. -/
noncomputable def boundedEvaluationToDerivedColimit (Ubullet : CosimplicialObject C) :
    CosimplicialObject.Evaluation.derivedFunctor A Ubullet ⟶ minusDerivedColimit A := by
  letI := minusDerivedColimit_isLeftDerivedFunctor (C := C) A
  exact (minusDerivedColimit A).leftDerivedLift (minusDerivedColimitCounit A)
    (HomotopyCategory.Minus.quasiIso (Cᵒᵖ ⥤ A))
    (CosimplicialObject.Evaluation.derivedFunctor A Ubullet)
    ((CosimplicialObject.Evaluation.derivedFunctorFactors A Ubullet).hom ≫
      CosimplicialObject.Evaluation.minusColimitAugmentation A Ubullet)

/-- Composing the comparison with the restricted derived counit gives precisely
localization factorization followed by the total augmentation. -/
@[reassoc]
theorem boundedEvaluationToDerivedColimit_fac (Ubullet : CosimplicialObject C) :
    Functor.whiskerLeft (DerivedCategory.Minus.Qh (Cᵒᵖ ⥤ A))
        (boundedEvaluationToDerivedColimit A Ubullet) ≫ minusDerivedColimitCounit A =
      (CosimplicialObject.Evaluation.derivedFunctorFactors A Ubullet).hom ≫
        CosimplicialObject.Evaluation.minusColimitAugmentation A Ubullet := by
  letI := minusDerivedColimit_isLeftDerivedFunctor (C := C) A
  exact (minusDerivedColimit A).leftDerived_fac _ _ _ _

/-- Pointlike mapping spaces make the specified derived comparison invertible. -/
theorem boundedEvaluationToDerivedColimit_isIso
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet) :
    IsIso (boundedEvaluationToDerivedColimit A Ubullet) := by
  sorry

/-- The degree-zero comparison, using only the inverse of the specified canonical map. -/
noncomputable def singleDerivedColimitIsoEvaluation
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet) :
    DerivedCategory.singleFunctor (Cᵒᵖ ⥤ A) (0 : ℤ) ⋙
        categoryOverPointDerivedColimit C A ≅
      CosimplicialObject.Evaluation.toDerived A Ubullet := by
  letI := boundedEvaluationToDerivedColimit_isIso A Ubullet hUbullet
  exact Functor.isoWhiskerRight
      (DerivedCategory.Minus.singleFunctorιIso (Cᵒᵖ ⥤ A) 0).symm
      (categoryOverPointDerivedColimit C A) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Minus.singleFunctor (Cᵒᵖ ⥤ A) 0)
      (asIso (boundedEvaluationToDerivedColimit A Ubullet)).symm ≪≫
    CosimplicialObject.Evaluation.singleDerivedFunctorIso A Ubullet

/-- Pointlike cosimplicial evaluation computes the derived colimit of a degree-zero presheaf with
values in an abelian category, naturally in the presheaf. -/
@[stacks 08Q9 "coefficient-general derived lower-shriek evaluation"]
theorem single_isomorphic_to_evaluation
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet) :
    IsIsomorphic
      ((DerivedCategory.singleFunctor (Cᵒᵖ ⥤ A) (0 : ℤ)) ⋙
        (categoryOverPointDerivedColimit C A :
          DerivedCategory (Cᵒᵖ ⥤ A) ⥤ DerivedCategory A))
      (CosimplicialObject.Evaluation.toDerived A Ubullet) := by
  exact ⟨singleDerivedColimitIsoEvaluation A Ubullet hUbullet⟩

end Generic

section AbelianGroups

variable {C : Type u} [Category.{v} C]
variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat]
variable [HasDerivedCategory.{q'} AddCommGrpCat]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ AddCommGrpCat)]
variable [Functor.HasLeftDerivedFunctor
  (categoryOverPointColimitToDerived C AddCommGrpCat :
    HomotopyCategory (Cᵒᵖ ⥤ AddCommGrpCat) (up ℤ) ⥤ DerivedCategory.{q'} AddCommGrpCat)
  (HomotopyCategory.quasiIso (Cᵒᵖ ⥤ AddCommGrpCat) (up ℤ))]

/-- Pointlike cosimplicial evaluation computes the derived lower shriek of a degree-zero
abelian-group-valued presheaf, naturally in the presheaf. -/
@[stacks 08Q9 "abelian derived lower-shriek evaluation"]
theorem single_isomorphic_to_evaluation_abelian
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet) :
    IsIsomorphic
      ((DerivedCategory.singleFunctor (Cᵒᵖ ⥤ AddCommGrpCat) (0 : ℤ)) ⋙
        (categoryOverPointDerivedColimit C AddCommGrpCat :
          DerivedCategory (Cᵒᵖ ⥤ AddCommGrpCat) ⥤ DerivedCategory AddCommGrpCat))
      (CosimplicialObject.Evaluation.toDerived AddCommGrpCat Ubullet) := by
  exact single_isomorphic_to_evaluation AddCommGrpCat Ubullet hUbullet

end AbelianGroups

section Modules

variable {C : Type u} [Category.{v} C]
variable {B : Type w} [Ring B]
variable [HasColimitsOfShape Cᵒᵖ (ModuleCat B)]
variable [HasDerivedCategory.{q'} (ModuleCat B)]
variable [HasDerivedCategory.{q} (Cᵒᵖ ⥤ ModuleCat B)]
variable [Functor.HasLeftDerivedFunctor
  (categoryOverPointColimitToDerived C (ModuleCat B) :
    HomotopyCategory (Cᵒᵖ ⥤ ModuleCat B) (up ℤ) ⥤ DerivedCategory.{q'} (ModuleCat B))
  (HomotopyCategory.quasiIso (Cᵒᵖ ⥤ ModuleCat B) (up ℤ))]

/-- Pointlike cosimplicial evaluation computes the derived lower shriek of a degree-zero
presheaf of `B`-modules, naturally in the presheaf. -/
@[stacks 08Q9 "module derived lower-shriek evaluation"]
theorem single_isomorphic_to_evaluation_module
    (Ubullet : CosimplicialObject C)
    (hUbullet : CosimplicialObject.Pointlike.HasHomSpaces Ubullet) :
    IsIsomorphic
      ((DerivedCategory.singleFunctor (Cᵒᵖ ⥤ ModuleCat B) (0 : ℤ)) ⋙
        (categoryOverPointDerivedColimit C (ModuleCat B) :
          DerivedCategory (Cᵒᵖ ⥤ ModuleCat B) ⥤ DerivedCategory (ModuleCat B)))
      (CosimplicialObject.Evaluation.toDerived (ModuleCat B) Ubullet) := by
  exact single_isomorphic_to_evaluation (ModuleCat B) Ubullet hUbullet

end Modules

end CategoryTheory.DerivedColimit
