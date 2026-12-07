module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Preadditive.LeftExact
public import ReasLib.CategoryTheory.Filtration.Map.Preadditive

/-!
# Left-Exact Functors on Finite Filtered Objects

This is the left-exact front end for `Filtration.Map`. Mathlib derives preservation of
monomorphisms and zero morphisms from finite-limit preservation, while the neutral functor
support module supplies the corresponding additivity instance. The constructions are owned by
`DecreasingFilteredObject.mapFunctor` and `DecreasingFilteredObject.Finite.mapFunctor`; this module is an import
facade and introduces no declarations.
-/
