module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat.Sequential
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Pro

@[expose] public section

/-!
# Pro-Invariance of Sequential Derived Limit

This module isolates the reusable pro-invariance property and states its
unconditional abelian-group case for the canonical derived inverse-limit functor.
@stack 091B
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Pro

/-- A model in which total right derived sequential inverse limit is invariant
under stagewise pro-isomorphisms. -/
class Invariant (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{wA} A]
    [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]
    [HasLimitsOfShape ℕᵒᵖ A]
    [(lim : SequentialInverseSystem A ⥤ A).Additive]
    [HasDerivedFunctor A] : Prop where
  /-- Derived inverse limit inverts the stagewise pro-isomorphism property. -/
  isInvertedBy : (isomorphisms A).IsInvertedBy (functor A)

/-- Lemma 15.87.13 (091B): a morphism of derived sequential inverse systems of
abelian groups whose stagewise pro-morphism is invertible induces an isomorphism
on total right derived inverse limits. The standard derived-category structures
and derivability instance are supplied by the imports, with no pro-invariance
hypothesis. -/
@[stacks 091B]
theorem map_isIso
    {K L : DerivedCategory (SequentialInverseSystem AddCommGrpCat.{u})} (f : K ⟶ L)
    (hf : isomorphisms AddCommGrpCat.{u} f) :
    _root_.CategoryTheory.IsIso ((functor AddCommGrpCat.{u}).map f) := sorry

end Pro

end CategoryTheory.DerivedLimit
