module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Compatibility
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification
public import stacks_project.Chap78.Lemma_78_15_1_Action
public import stacks_project.Chap78.«78_20_0_1_Points»

/-!
# Quotient stacks of groupoids in algebraic spaces

The shared quotient owners supply the prestack `[U/_p R]`, its fppf stackification
`[U/R]`, and the canonical comparison. This module retains their chapter-facing imports.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open Functor.IsFibered.InGroupoids.Stackification
open Pseudofunctor.CoGrothendieck
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace


#check @preQuotient_p
#check @stackificationPresentation
#check @stackificationPresentation_spec
#check @quotientStack
#check @quotientStack_spec
#check @instIsStackInGroupoids_quotientStack
#check @stackificationHom
#check @stackificationHom_isStackification

end AlgebraicGeometry.GroupoidAlgebraicSpace
