module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Diagonal.BaseChange

/-!
# Weakly étale morphisms under base change

Weak étaleness of scheme morphisms is preserved by canonical base change
(Stacks Project, Tag 094U (2)). This module re-exports the mathlib instance for
`AlgebraicGeometry.WeaklyEtale (CategoryTheory.Limits.pullback.fst g f)` when `f` is weakly
étale. For an explicit proof argument, use `CategoryTheory.MorphismProperty.pullback_fst`.
-/
