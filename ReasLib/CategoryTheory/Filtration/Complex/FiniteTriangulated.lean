module

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import ReasLib.CategoryTheory.Filtration.FiniteBiproduct
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated structure on finite filtered homotopy complexes

Finite filtered objects inherit the canonical biproducts of filtered objects.  This leaf records
the resulting pretriangulated and triangulated structures on their homotopy category, without
mentioning derived localizations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Finite.AssociatedGraded

/-- The graded target has the canonical abelian homology package for any selected zero
morphisms. The equality of zero structures transports the proved abelian construction. -/
theorem homologyWithZero (hzero : HasZeroMorphisms (GradedObject ℤ C)) :
    @CategoryWithHomology (GradedObject ℤ C) _ hzero := by
  have hz : hzero =
      @Preadditive.preadditiveHasZeroMorphisms (GradedObject ℤ C) _ inferInstance :=
    Subsingleton.elim _ _
  cases hz
  exact categoryWithHomology_of_abelian

end Finite.AssociatedGraded

namespace Finite.AssociatedGraded.Homotopy

/-- The finite associated-graded homotopy functor is triangulated. -/
@[stacks 05S1 "finite filtered associated-graded homotopy functor"]
noncomputable instance isTriangulated :
    (Finite.AssociatedGraded.homotopy C).IsTriangulated :=
  inferInstanceAs
    (((Finite.AssociatedGraded.functor C).mapHomotopyCategory (up ℤ)).IsTriangulated)

end Finite.AssociatedGraded.Homotopy

namespace Finite.Forget.Homotopy

/-- The finite filtered forgetful homotopy functor is triangulated. -/
@[stacks 05S1 "finite filtered forgetful homotopy functor"]
noncomputable instance isTriangulated :
    (Finite.Forget.homotopy C).IsTriangulated :=
  inferInstanceAs
    (((Finite.Forget.functor C).mapHomotopyCategory (up ℤ)).IsTriangulated)

end Finite.Forget.Homotopy

end CategoryTheory.DecreasingFilteredObject
