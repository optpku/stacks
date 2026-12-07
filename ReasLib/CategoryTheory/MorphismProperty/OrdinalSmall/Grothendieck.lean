module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import ReasLib.CategoryTheory.MorphismProperty.OrdinalSmall

/-!
# Ordinal-small objects in Grothendieck abelian categories

This file relates the cardinality of the subobject lattice of an object to its ordinal
smallness relative to monomorphisms. The canonical statement uses `HasCardinalLT`, so the
Grothendieck and ordinal universes need not be tied to the object universe.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.MorphismProperty.IsOrdinalSmall

/-- In a Grothendieck abelian category, an object is ordinal-small relative to monomorphisms
whenever its subobject lattice is smaller than the cofinality of the indexing ordinal. -/
@[stacks 079F "HasCardinalLT form"]
theorem monomorphisms_of_hasCardinalLT_cof
    {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
    (M : C) (α : Ordinal.{w}) (hM : HasCardinalLT (Subobject M) α.cof) :
    (monomorphisms C).IsOrdinalSmall M α := sorry

/-- Proposition 19.11.5: if the cardinality of the subobject lattice of `M` is smaller than
`α.cof`, then `M` is `α`-small relative to monomorphisms. The lifts compare cardinals
without requiring colimits in the object universe. -/
@[stacks 079F "subobject-cardinality form"]
theorem monomorphisms_of_cardinalMk_lt_cof
    {C : Type u} [Category.{v} C] [Abelian C]
    [IsGrothendieckAbelian.{w} C]
    (M : C) (α : Ordinal.{w})
    (hM : Cardinal.lift.{w} (Cardinal.mk (Subobject M)) <
      Cardinal.lift.{max u v} α.cof) :
    (monomorphisms C).IsOrdinalSmall M α :=
  monomorphisms_of_hasCardinalLT_cof M α hM

end CategoryTheory.MorphismProperty.IsOrdinalSmall
