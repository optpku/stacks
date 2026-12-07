module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import stacks_project.Chap65.Definition_65_6_3_Hom

/-!
# Fibre products of algebraic spaces over a sheaf

If `H` is an fppf sheaf on `Over S` with representable diagonal, and `F`, `G` are algebraic
spaces over `S` equipped with maps of sheaves to `H`, then the sheaf fibre product `F ×_H G` is
an algebraic space.
-/

