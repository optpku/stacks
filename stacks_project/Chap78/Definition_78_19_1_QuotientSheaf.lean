module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Whiskering
public import stacks_project.Chap78.«78_19_0_1_QuotientPresheaf»
public import stacks_project.Chap78.Lemma_78_11_2_Groupoid
public import stacks_project.Chap78.Lemma_78_15_1_Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.QuotientSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf

/-!
# Compatibility names for universe-raised algebraic-space sheaves

This module retains the `uliftSheaf` and `uliftSheafMap` compatibility names for the
canonical universe-raised fppf sheaf functor `AlgebraicSpace.toSheaf`. Quotient sheaves,
quotient classes, and their canonical morphisms are supplied by the shared imports.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check @uliftSheaf_isSheaf
#check @uliftSheaf
#check @uliftSheaf_obj
#check @uliftSheafMap
#check @uliftSheafMap_hom

end AlgebraicGeometry.AlgebraicSpace
