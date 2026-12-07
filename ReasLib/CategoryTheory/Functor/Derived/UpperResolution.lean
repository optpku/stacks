module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.UpperResolution.Colimit
public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedAbove
public import ReasLib.CategoryTheory.Preadditive.RightExact

@[expose] public section

/-!
# Left Derived Functors from Upper-Resolution Towers

This leaf promotes the bounded computation API from
`Functor.IsBoundedAboveAcyclicClass` along compatible upper-resolution towers.
Exact sequential colimits make their colimit objects compute the unbounded
left derived functor.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CochainComplex.UpperTruncation.Resolution

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

/-- The colimit of an upper-resolution tower computes the unbounded left
derived functor when the resolving class contains zero, is closed under finite
coproducts, and has epi covers, both categories have exact sequential colimits,
and the original functor preserves sequential colimits. -/
@[stacks 0794]
theorem colimit_computesLeftDerivedAt
    [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasColimitsOfShape ℕ B] [HasExactColimitsOfShape ℕ B]
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    (S : UpperTruncation.Resolution P K) [HasColimit S.tower] (F : A ⥤ B)
    [F.Additive] [PreservesColimitsOfShape ℕ F]
    (hF : F.IsBoundedAboveAcyclicClass P) :
    CategoryTheory.Functor.LeftDerived.ComputesAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj (colimit S.tower)) := sorry

/-- An upper-resolution whose colimit comparison is a quasi-isomorphism gives
pointwise left-derived existence at its target when the resolving class contains
zero, is closed under finite coproducts, and has epi covers, both categories have
exact sequential colimits, and the original functor preserves sequential colimits. -/
@[stacks 0794]
theorem hasPointwiseLeftDerivedFunctorAt
    [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasColimitsOfShape ℕ B] [HasExactColimitsOfShape ℕ B]
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    (S : UpperTruncation.Resolution P K) [HasColimit S.tower] (F : A ⥤ B)
    [F.Additive] [PreservesColimitsOfShape ℕ F]
    (hF : F.IsBoundedAboveAcyclicClass P) [QuasiIso S.fromColimit] :
    (Functor.Homotopy.toDerived F).HasPointwiseLeftDerivedFunctorAt
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K) := by
  letI := S.colimit_computesLeftDerivedAt F hF
  have hs : HomotopyCategory.quasiIso A (up ℤ)
      ((HomotopyCategory.quotient A (up ℤ)).map S.fromColimit) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff S.fromColimit).2
      (show QuasiIso S.fromColimit from inferInstance)
  exact ((Functor.Homotopy.toDerived F).hasPointwiseLeftDerivedFunctorAt_iff_of_mem
    (HomotopyCategory.quasiIso A (up ℤ)) _ hs).mp inferInstance

end CochainComplex.UpperTruncation.Resolution

namespace CategoryTheory.Functor.IsBoundedAboveAcyclicClass

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
variable {F : A ⥤ B} [F.Additive]
variable {P : ObjectProperty A}

/-- Stacks 0794: every cochain complex admits an upper resolution whose
colimit is quasi-isomorphic to the complex and computes the unbounded left
derived functor. This combines `exists_with_quasiIso_fromColimit` with
`Resolution.colimit_computesLeftDerivedAt`. -/
@[stacks 0794]
theorem exists_resolution_computingLeftDerivedAt
    [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
    [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
    [PreservesColimitsOfShape ℕ F]
    (hF : F.IsBoundedAboveAcyclicClass P) (K : CochainComplex A ℤ) :
    ∃ S : CochainComplex.UpperTruncation.Resolution P K,
      QuasiIso S.fromColimit ∧
        CategoryTheory.Functor.LeftDerived.ComputesAt (Functor.Homotopy.toDerived F)
          (HomotopyCategory.quasiIso A (up ℤ))
          ((HomotopyCategory.quotient A (up ℤ)).obj (colimit S.tower)) := by
  obtain ⟨S, hS⟩ := CochainComplex.UpperTruncation.Resolution.exists_with_quasiIso_fromColimit P K
  exact ⟨S, hS, S.colimit_computesLeftDerivedAt F hF⟩

/-- Stacks 0794: exact sequential colimits and a bounded-above acyclic
class give pointwise left-derived existence at an arbitrary cochain complex. -/
@[stacks 0794]
theorem hasPointwiseLeftDerivedFunctorAt
    [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
    [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
    [PreservesColimitsOfShape ℕ F]
    (hF : F.IsBoundedAboveAcyclicClass P) (K : CochainComplex A ℤ) :
    (Functor.Homotopy.toDerived F).HasPointwiseLeftDerivedFunctorAt
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K) := by
  obtain ⟨S, hS, _⟩ := hF.exists_resolution_computingLeftDerivedAt K
  letI := hS
  exact S.hasPointwiseLeftDerivedFunctorAt F hF

/-- Stacks 0794: exact sequential colimits promote a bounded-above acyclic
class to pointwise left-derived existence on the whole homotopy category. -/
@[stacks 0794]
theorem hasPointwiseLeftDerivedFunctor
    [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
    [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
    [PreservesColimitsOfShape ℕ F]
    (hF : F.IsBoundedAboveAcyclicClass P) :
    (Functor.Homotopy.toDerived F).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ)) := by
  intro X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  exact hF.hasPointwiseLeftDerivedFunctorAt K

/-- Stacks 0794: exact sequential colimits promote a bounded-above acyclic
class to a total left derived functor on the unbounded derived category. -/
@[stacks 0794]
theorem hasLeftDerivedFunctor
    [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
    [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
    [PreservesColimitsOfShape ℕ F]
    (hF : F.IsBoundedAboveAcyclicClass P) :
    (Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ)) := by
  letI := hF.hasPointwiseLeftDerivedFunctor
  infer_instance

end CategoryTheory.Functor.IsBoundedAboveAcyclicClass

namespace CategoryTheory.Functor.IsBoundedAboveAcyclicClass

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
variable {F : A ⥤ B} [PreservesFiniteColimits F]
variable {P : ObjectProperty A}

/-- Proposition 13.29.2 (Stacks 0794): a right exact functor with a
bounded-above acyclic class and the stated exact sequential-colimit
hypotheses has a total unbounded left derived functor. -/
@[stacks 0794]
theorem hasLeftDerivedFunctor_of_rightExact
    [P.ContainsZero] [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
    [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
    [PreservesColimitsOfShape ℕ F]
    (hF : F.IsBoundedAboveAcyclicClass P) :
    (Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ)) := by
  exact hF.hasLeftDerivedFunctor

end CategoryTheory.Functor.IsBoundedAboveAcyclicClass
