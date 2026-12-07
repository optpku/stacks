module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Fibered.StronglyCartesianSubcategory
public import stacks_project.Chap67.Definition_67_40_1_FiniteType
public import stacks_project.Chap67.Definition_67_40_1_Proper
public import stacks_project.Chap67.Lemma_67_28_8_FinitePresentation
public import stacks_project.Chap67.Lemma_67_30_5_Flat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import stacks_project.Chap66.Definition_66_18_1_Site
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper

/-!
# Finite-type and fp-flat-proper groupoids of algebraic spaces

The primed categories `Spaces'_ft` and `Spaces'_{fp, flat, proper}` of algebraic
spaces over schemes over a base, with morphisms the cartesian squares.
-/

open CategoryTheory

universe u

#check (AlgebraicGeometry.AlgebraicSpace.Spaces.pFtGroupoids :
  ∀ S : AlgebraicGeometry.Scheme.{u},
    AlgebraicGeometry.AlgebraicSpace.Spaces.FtGroupoids S ⥤ CategoryTheory.Over S)

#check (AlgebraicGeometry.AlgebraicSpace.Spaces.pFpFlatProperGroupoids :
  ∀ S : AlgebraicGeometry.Scheme.{u},
    AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids S ⥤ CategoryTheory.Over S)
