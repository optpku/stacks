module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Forgetful Functor from Total Postnikov Systems

This leaf specializes the generic displayed-total projection to finite Postnikov systems.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {n : ℕ}

variable (D) in
/-- Forget the Postnikov system while retaining its underlying finite row. -/
@[stacks 0D7Z "forgetful functor from finite Postnikov systems"]
abbrev forget (n : ℕ) : Total D n ⥤ ComposableArrows D n :=
  DisplayedCategory.Total.forget (PostnikovSystem.Morphism.displayedCategory D n)

/-- The forgetful functor sends a total object to its underlying finite row. -/
@[simp, stacks 0D7Z]
theorem forget_obj (P : Total D n) : (forget D n).obj P = P.base := rfl

/-- The forgetful functor sends a total morphism to its base component. -/
@[simp, stacks 0D7Z]
theorem forget_map {P Q : Total D n} (f : P ⟶ Q) :
    (forget D n).map f = f.base := rfl

/-! The forgetful functor is the canonical displayed projection of a total Postnikov system.  It
inherits the generic hom-lift instance; the traditional theorem names below only forward its API. -/

/-- Every total Postnikov-system morphism is canonically a hom-lift over its base arrow. -/
@[stacks 0D7Z "hom-lift instance for the total Postnikov-system projection"]
theorem hom_isHomLift {P Q : Total D n} (f : P ⟶ Q) :
    (forget D n).IsHomLift f.base f :=
  DisplayedCategory.Total.hom_isHomLift f

/-- A total Postnikov-system morphism lifts any propositionally equal base arrow. -/
@[stacks 0D7Z "hom-lift transport for the total Postnikov-system projection"]
theorem isHomLift_of_eq {P Q : Total D n} {g : P.base ⟶ Q.base} (f : P ⟶ Q)
    (h : g = f.base) :
    (forget D n).IsHomLift g f :=
  DisplayedCategory.Total.isHomLift_of_eq f h

/-- The hom-lift predicate for the Postnikov-system projection is exactly equality with the stored
base component. -/
@[simp, stacks 0D7Z "hom-lift characterization for the total Postnikov-system projection"]
theorem isHomLift_iff {P Q : Total D n} (g : P.base ⟶ Q.base) (f : P ⟶ Q) :
    (forget D n).IsHomLift g f ↔ g = f.base :=
  DisplayedCategory.Total.isHomLift_iff g f

end CategoryTheory.PostnikovSystem.Total
