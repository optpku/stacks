module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Transport
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Denominator.Final
public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFractionColimit

/-!
# Derived definedness on denominator categories

The comma-category diagrams in the canonical definitions of pointwise derived functors can be
tested on ordinary target or source denominators.  This file owns those smaller diagrams and the
Prop-valued comparison API.  Concrete comparisons of their (co)limits with pointwise derived
values live in `PointwiseValue/Denominator`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace RightDerived.Denominator

/-- The target-denominator diagram which computes the pointwise right-derived value at `X`. -/
@[stacks 05S9 "target-denominator diagram for a pointwise right-derived value"]
noncomputable abbrev diagram (F : C ⥤ D) (S : MorphismProperty C) (X : C) :
    MorphismProperty.Under S ⊤ X ⥤ D :=
  MorphismProperty.Under.toCostructuredArrow S X ⋙
    CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F

/-- The target-denominator diagram evaluates a denominator at its target. -/
@[simp]
theorem diagram_obj (F : C ⥤ D) (S : MorphismProperty C) (X : C)
    (U : MorphismProperty.Under S ⊤ X) :
    (diagram F S X).obj U = F.obj U.right := rfl

/-- The target-denominator diagram acts on a refinement through its target map. -/
@[simp]
theorem diagram_map (F : C ⥤ D) (S : MorphismProperty C) (X : C)
    {U V : MorphismProperty.Under S ⊤ X} (f : U ⟶ V) :
    (diagram F S X).map f = F.map f.right := rfl

/-- The target-denominator category is filtered under a left calculus of fractions. -/
theorem isFiltered (S : MorphismProperty C) [S.HasLeftCalculusOfFractions] (X : C) :
    IsFiltered (MorphismProperty.Under S ⊤ X) where
  nonempty := ⟨MorphismProperty.Under.mk ⊤ (𝟙 X) (S.id_mem X)⟩
  cocone_objs U V := by
    obtain ⟨φ, hφ⟩ :=
      (MorphismProperty.RightFraction.mk U.hom U.prop V.hom).exists_leftFraction
    exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ φ.s)
      (S.comp_mem _ _ V.prop φ.hs),
      MorphismProperty.Under.homMk φ.f hφ.symm,
      MorphismProperty.Under.homMk φ.s rfl, trivial⟩
  cocone_maps {U V} f g := by
    obtain ⟨Z, t, ht, h⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext
      f.right g.right U.hom U.prop
      ((MorphismProperty.Under.w f).trans (MorphismProperty.Under.w g).symm)
    exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ t)
      (S.comp_mem _ _ V.prop ht),
      MorphismProperty.Under.homMk t rfl, MorphismProperty.Under.Hom.ext h⟩

end RightDerived.Denominator

namespace LeftDerived.Denominator

/-- The source-denominator diagram which computes the pointwise left-derived value at `X`. -/
@[stacks 05S9 "source-denominator diagram for a pointwise left-derived value"]
noncomputable abbrev diagram (F : C ⥤ D) (S : MorphismProperty C) (X : C) :
    MorphismProperty.Over S ⊤ X ⥤ D :=
  MorphismProperty.Over.toStructuredArrow S X ⋙
    StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F

/-- The source-denominator diagram evaluates a denominator at its source. -/
@[simp]
theorem diagram_obj (F : C ⥤ D) (S : MorphismProperty C) (X : C)
    (U : MorphismProperty.Over S ⊤ X) :
    (diagram F S X).obj U = F.obj U.left := rfl

/-- The source-denominator diagram acts on a refinement through its source map. -/
@[simp]
theorem diagram_map (F : C ⥤ D) (S : MorphismProperty C) (X : C)
    {U V : MorphismProperty.Over S ⊤ X} (f : U ⟶ V) :
    (diagram F S X).map f = F.map f.left := rfl

end LeftDerived.Denominator

/-- Source-definedness of a pointwise right-derived value is detected on the ordinary
target-denominator diagram. -/
@[stacks 05S9 "right-derived definedness on target denominators"]
theorem RightDerived.DefinedAt.iff_denominator (F : C ⥤ D) (S : MorphismProperty C)
    [S.HasLeftCalculusOfFractions] (X : C) :
    RightDerived.DefinedAt F S X ↔
      IsFiltered.IsEssentiallyConstant (RightDerived.Denominator.diagram F S X) := by
  letI := RightDerived.Denominator.isFiltered S X
  exact ⟨fun h ↦ IsFiltered.IsEssentiallyConstant.whiskerFinal
      (MorphismProperty.Under.toCostructuredArrow S X) h.isEssentiallyConstant,
    fun h ↦ ⟨IsFiltered.IsEssentiallyConstant.of_whiskerFinal
      (MorphismProperty.Under.toCostructuredArrow S X) h⟩⟩

/-- Source-definedness supplies essential constancy of the target-denominator diagram. -/
theorem RightDerived.DefinedAt.denominator_isEssentiallyConstant
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasLeftCalculusOfFractions]
    (X : C) [RightDerived.DefinedAt F S X] :
    IsFiltered.IsEssentiallyConstant (RightDerived.Denominator.diagram F S X) :=
  (RightDerived.DefinedAt.iff_denominator F S X).mp inferInstance

/-- Source-definedness of a pointwise left-derived value is detected on the ordinary
source-denominator diagram. -/
@[stacks 05S9 "left-derived definedness on source denominators"]
theorem LeftDerived.DefinedAt.iff_denominator (F : C ⥤ D) (S : MorphismProperty C)
    [S.HasRightCalculusOfFractions] (X : C) :
    LeftDerived.DefinedAt F S X ↔
      IsCofiltered.IsEssentiallyConstant (LeftDerived.Denominator.diagram F S X) := by
  exact ⟨fun h ↦ IsCofiltered.IsEssentiallyConstant.whiskerInitial
      (MorphismProperty.Over.toStructuredArrow S X) h.isEssentiallyConstant,
    fun h ↦ ⟨IsCofiltered.IsEssentiallyConstant.of_whiskerInitial
      (MorphismProperty.Over.toStructuredArrow S X) h⟩⟩

/-- Source-definedness supplies essential constancy of the source-denominator diagram. -/
theorem LeftDerived.DefinedAt.denominator_isEssentiallyConstant
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasRightCalculusOfFractions]
    (X : C) [LeftDerived.DefinedAt F S X] :
    IsCofiltered.IsEssentiallyConstant (LeftDerived.Denominator.diagram F S X) :=
  (LeftDerived.DefinedAt.iff_denominator F S X).mp inferInstance

/-- Mathlib's pointwise right-derived existence predicate is equivalent to existence of the
target-denominator colimit. -/
theorem RightDerived.hasPointwiseAt_iff_denominator
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasLeftCalculusOfFractions] (X : C) :
    F.HasPointwiseRightDerivedFunctorAt S X ↔
      HasColimit (RightDerived.Denominator.diagram F S X) := by
  rw [Functor.hasPointwiseRightDerivedFunctorAt_iff F S.Q S X]
  exact (MorphismProperty.Under.hasColimit_comp_iff S X _).symm

/-- A source-defined right-derived value canonically supplies the target-denominator colimit. -/
noncomputable instance RightDerived.DefinedAt.denominatorHasColimit
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasLeftCalculusOfFractions]
    (X : C) [RightDerived.DefinedAt F S X] :
    HasColimit (RightDerived.Denominator.diagram F S X) :=
  (RightDerived.hasPointwiseAt_iff_denominator F S X).mp inferInstance

/-- Mathlib's pointwise left-derived existence predicate is equivalent to existence of the
source-denominator limit. -/
theorem LeftDerived.hasPointwiseAt_iff_denominator
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasRightCalculusOfFractions] (X : C) :
    F.HasPointwiseLeftDerivedFunctorAt S X ↔
      HasLimit (LeftDerived.Denominator.diagram F S X) := by
  rw [Functor.hasPointwiseLeftDerivedFunctorAt_iff F S.Q S X]
  exact (MorphismProperty.Over.hasLimit_comp_iff S X _).symm

/-- A source-defined left-derived value canonically supplies the source-denominator limit. -/
noncomputable instance LeftDerived.DefinedAt.denominatorHasLimit
    (F : C ⥤ D) (S : MorphismProperty C) [S.HasRightCalculusOfFractions]
    (X : C) [LeftDerived.DefinedAt F S X] :
    HasLimit (LeftDerived.Denominator.diagram F S X) :=
  (LeftDerived.hasPointwiseAt_iff_denominator F S X).mp inferInstance




end CategoryTheory.Functor
