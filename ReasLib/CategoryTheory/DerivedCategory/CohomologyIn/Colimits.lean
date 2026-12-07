module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of Cohomology-In Objects

This leaf isolates the colimit assumptions from the finite-limit and triangulated structure of
cohomology-in subcategories.
-/

@[expose] public section

noncomputable section

universe w u v

open CategoryTheory

namespace CategoryTheory

open Limits ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace DerivedCategory.CohomologyIn

/-- Homology in a fixed degree preserves coproducts whose coefficient-category coproducts are
exact.  The comparison is transported from the homology functor on cochain complexes through
the canonical localization factorization. -/
theorem homologyFunctor_preservesCoproducts_of_exact
    {J : Type*} [HasCoproductsOfShape J A]
    [HasExactColimitsOfShape (Discrete J) A] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.homologyFunctor A n) := by
  classical
  constructor
  intro F
  let K : J → CochainComplex A ℤ := fun j ↦
    (DerivedCategory.Q (C := A)).objPreimage (F.obj (Discrete.mk j))
  letI : PreservesColimit (Discrete.functor K)
      (DerivedCategory.Q (C := A) ⋙ DerivedCategory.homologyFunctor A n) :=
    preservesColimit_of_natIso (Discrete.functor K)
      (DerivedCategory.homologyFunctorFactors A n).symm
  let hc := colimit.isColimit (Discrete.functor K)
  letI : PreservesColimit (Discrete.functor K ⋙ DerivedCategory.Q)
      (DerivedCategory.homologyFunctor A n) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves DerivedCategory.Q hc)
      (isColimitOfPreserves
        (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A n) hc)
  exact preservesColimit_of_iso_diagram (DerivedCategory.homologyFunctor A n)
    (show Discrete.functor K ⋙ (DerivedCategory.Q (C := A)) ≅ F from
      Discrete.natIso fun j ↦
        (DerivedCategory.Q (C := A)).objObjPreimageIso (F.obj j))

/-- The cohomology-in property is closed under `J`-indexed colimits when `P` is and every
cohomology functor preserves such colimits. -/
instance closedUnderColimits (P : ObjectProperty A) {J : Type*} [Category J]
    [P.IsClosedUnderColimitsOfShape J]
    [∀ n : ℤ, PreservesColimitsOfShape J (DerivedCategory.homologyFunctor A n)] :
    (DerivedCategory.cohomologyIn P).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨hX⟩
    intro n
    apply P.prop_of_isColimit
      (isColimitOfPreserves (DerivedCategory.homologyFunctor A n) hX.isColimit)
    intro j
    exact hX.prop_diag_obj j n

end DerivedCategory.CohomologyIn

end CategoryTheory
