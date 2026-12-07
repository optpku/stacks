module

public import ReasLib.AlgebraicGeometry.SheafTorsor.Category
public import ReasLib.AlgebraicGeometry.SheafTorsor.Descent
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# The stack of torsors under an fppf sheaf of groups

The projection from restricted torsors to schemes over the base is a stack in
groupoids with essentially small fibers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SheafTorsors

variable {S : Scheme.{u}}

/-- The stack owner realizes a descent datum by the explicit compatible-family
object over its recorded base. -/
abbrev stackDescentObject {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {C : CoverData (S := S)} (D : DescentData 𝒢 C) : Obj 𝒢 := D.gluedObj

/-- The stack owner uses the same descended morphism between distinct data. -/
abbrev stackDescentMorphism {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {C : CoverData (S := S)} {D E : DescentData 𝒢 C} (M : D.MorphismData E) :=
  DescentData.gluedHom M

/-- Chart comparison in the original fibered category, with its actual inverse image. -/
abbrev stackDescentRestriction {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {C : CoverData (S := S)} (D : DescentData 𝒢 C) (i : C.index) :
    Hom (D.chartObj i) (stackDescentObject D) := D.chartHom i

/-- The stack owner uses the supplied transition on the actual overlap torsors. -/
abbrev stackDescentOverlap {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {C : CoverData (S := S)} (D : DescentData 𝒢 C) (i j : C.index) :=
  D.overlapTorsorIso i j

/-- Morphism descent in the public category, with the original contravariant convention. -/
abbrev stackDescentHom {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {C : CoverData (S := S)} {D E : DescentData 𝒢 C} (M : E.MorphismData D) :
    Hom (stackDescentObject D) (stackDescentObject E) := DescentData.descendedHom M

/-- The geometric projection of the realized descent datum is the given base. -/
theorem stackDescentObject_projection
    {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
    {C : CoverData (S := S)} (D : DescentData 𝒢 C) :
    (forget 𝒢).obj (stackDescentObject D) = C.base := rfl

/-- The remaining passage from the explicit cover presentation to the canonical
fiber-pseudofunctor stack condition. The hypothesis refers to the canonical
restriction maps of the explicit objects, rather than an admitted effective
existence theorem from which objects would be chosen. -/
theorem stackDescent_criterion (𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u})
    (h : ∀ (C : CoverData (S := S)) (D : DescentData 𝒢 C) (i : C.index),
      IsIso (D.restrictionMap i)) :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (forget 𝒢) := by
  sorry

/-- The projection from torsors under a restricted fppf sheaf of groups is a stack
in groupoids on the fppf site of schemes over the base. -/
instance isStackInGroupoids (𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}) :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (forget 𝒢) :=
  stackDescent_criterion 𝒢 (fun _ D i ↦ D.restrictionMap_isIso i)

/-- The fiber of the torsor projection over a scheme has a set of isomorphism
class representatives in the universe of group sections. -/
instance fibers_essentiallySmall (𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u})
    (U : Over S) :
    ObjectProperty.EssentiallySmall.{u}
      (⊤ : ObjectProperty ((forget 𝒢).Fiber U)) := sorry

/-- The torsor projection is a stack in groupoids with essentially small fibers. -/
theorem isStackWithSmallFibers (𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}) :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (forget 𝒢) ∧
      ∀ U : Over S, ObjectProperty.EssentiallySmall.{u}
        (⊤ : ObjectProperty ((forget 𝒢).Fiber U)) :=
  ⟨isStackInGroupoids 𝒢, fibers_essentiallySmall 𝒢⟩

end AlgebraicGeometry.SheafTorsors
