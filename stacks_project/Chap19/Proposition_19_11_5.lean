module

public import ReasLib.CategoryTheory.MorphismProperty.OrdinalSmall.Grothendieck
import StacksCheckRecall

/-!
# Proposition 19.11.5

The reusable owner is
`MorphismProperty.IsOrdinalSmall.monomorphisms_of_cardinalMk_lt_cof`.
-/

@[expose] public section

open CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C]

/- Proposition 19.11.5: if the subobject cardinality is less than `α.cof` (compared
after universe lifts), then `M` is `α`-small relative to monomorphisms. -/
@[stacks 079F] #check
  fun (M : C) (α : Ordinal.{w})
      (hM : Cardinal.lift.{w} (Cardinal.mk (Subobject M)) <
        Cardinal.lift.{max u v} α.cof) ↦
    (MorphismProperty.IsOrdinalSmall.monomorphisms_of_cardinalMk_lt_cof M α hM :
      (MorphismProperty.monomorphisms C).IsOrdinalSmall M α)
