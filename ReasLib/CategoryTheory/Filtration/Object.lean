module

public import ReasLib.CategoryTheory.Filtration.Indexed
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.GradedObject

/-!
# Filtered Objects

A filtered object in a category `C` is an object equipped with a decreasing `ℤ`-indexed filtration
by subobjects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- An object of `C` equipped with an explicit decreasing `ℤ`-indexed filtration. -/
structure DecreasingFilteredObject.Data where
  /-- The underlying object. -/
  obj : C
  /-- The decreasing filtration on the underlying object. -/
  filtration : DecreasingFiltration obj

/-- Construct filtration data from an ambient object and a decreasing filtration. -/
def DecreasingFilteredObject.Data.ofFiltration (obj : C) (filtration : DecreasingFiltration obj) :
    DecreasingFilteredObject.Data C :=
  ⟨obj, filtration⟩

/-- The category-facing type of objects equipped with decreasing integer-indexed filtrations. -/
@[stacks 0121]
def DecreasingFilteredObject := DecreasingFilteredObject.Data C

/-- Notation for the type of filtered objects. -/
scoped notation "Fil(" C ")" => DecreasingFilteredObject C

variable {C}

namespace DecreasingFilteredObject

/-- View explicit filtration data as a filtered object. -/
def fromData (A : Data C) : DecreasingFilteredObject C := A

/-- Recover the explicit ambient object and filtration of a filtered object. -/
def toData (A : DecreasingFilteredObject C) : Data C := A

/-- Recovering the data of its categorical view returns the original data. -/
@[simp] theorem toData_fromData (A : Data C) : (fromData A).toData = A := rfl

/-- The categorical view of a filtered object's data is the original filtered object. -/
@[simp] theorem fromData_toData (A : DecreasingFilteredObject C) : fromData A.toData = A := rfl

/-- The ambient object underlying a filtered object. -/
abbrev obj (A : DecreasingFilteredObject C) : C := A.toData.obj

/-- The decreasing filtration underlying a filtered object. -/
abbrev filtration (A : DecreasingFilteredObject C) : DecreasingFiltration A.obj :=
  A.toData.filtration

/-- Construct a filtered object from its ambient object and filtration. -/
def mk (obj : C) (filtration : DecreasingFiltration obj) : DecreasingFilteredObject C :=
  fromData (Data.ofFiltration C obj filtration)

/-- Construct a filtered object from an object and a decreasing filtration on it. -/
def ofFiltration (C : Type u) [Category.{v} C] (obj : C)
    (filtration : DecreasingFiltration obj) : DecreasingFilteredObject C :=
  mk obj filtration

namespace Data

/-- The ambient object of a stage of explicit filtration data. -/
noncomputable abbrev stage (A : Data C) (p : ℤ) : C := A.filtration.stage p

/-- Consecutive stages of explicit filtration data are decreasing. -/
theorem succ_le (A : Data C) (p : ℤ) : A.filtration.stage (p + 1) ≤ A.filtration.stage p :=
  A.filtration.succ_le p

/-- The canonical inclusion between consecutive stages of explicit filtration data. -/
noncomputable abbrev succInclusion (A : Data C) (p : ℤ) : A.stage (p + 1) ⟶ A.stage p :=
  A.filtration.succInclusion p

end Data

variable (A : DecreasingFilteredObject C)

/-- The underlying object of the `p`-th filtration stage. -/
noncomputable abbrev stage (p : ℤ) : C := A.filtration.stage p

/-- Consecutive filtration stages satisfy
`A.filtration.stage (p + 1) ≤ A.filtration.stage p`. -/
theorem succ_le (p : ℤ) : A.filtration.stage (p + 1) ≤ A.filtration.stage p :=
  A.filtration.succ_le p

/-- The canonical inclusion from stage `p + 1` to stage `p`. -/
noncomputable abbrev succInclusion (p : ℤ) : A.stage (p + 1) ⟶ A.stage p :=
  A.filtration.succInclusion p

end DecreasingFilteredObject


namespace DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- The graded piece of a decreasing filtered object at an integer index. -/
@[stacks 0121 "graded pieces of filtered objects"]
noncomputable abbrev gradedPiece (A : DecreasingFilteredObject C) (p : ℤ) : C :=
  cokernel (A.filtration.succInclusion p)

/-- The associated graded object of a decreasing filtered object. -/
@[stacks 0121 "associated graded object"]
noncomputable def associatedGraded (A : DecreasingFilteredObject C) : GradedObject ℤ C :=
  fun p ↦ A.gradedPiece p

end DecreasingFilteredObject

end CategoryTheory
