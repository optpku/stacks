module

public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Compact Generation

Compact generation requires arbitrary coproducts in the generating index universe
and a family of compact generators. The companion equivalences expose both an
unbundled compact generating family and a family in the compact full
subcategory.
-/

open CategoryTheory
open CategoryTheory.Limits

universe w v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasShift D ℤ]

/-- A family generates if and only if its coproduct is a weak generator. -/
theorem isWeakGenerator_coproduct_iff_isGeneratingFamily {I : Type w} (E : I → D)
    [HasCoproduct E] :
    IsWeakGenerator (∐ E) ↔ IsGeneratingFamily E := sorry

end

section

/-- A category is compactly generated when it has arbitrary coproducts and a family of
compact generators, both indexed in its object universe. This extends Stacks 09SQ from
triangulated categories to preadditive categories with an integer shift. The equivalence
`isWeakGenerator_coproduct_iff_isGeneratingFamily` recovers the coproduct formulation. -/
@[stacks 09SQ]
def IsCompactlyGenerated (D : Type u) [Category.{v} D] [Preadditive D]
    [HasShift D ℤ] : Prop :=
  HasCoproducts.{u} D ∧ ∃ (I : Type u) (E : I → D),
    (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E

/-- Compact generation with a specified universe for coproducts and the generating family.
The index universe `w` is independent of the object and morphism universes.
As in Stacks 09SQ, existence of arbitrary coproducts in that universe is required. -/
def IsCompactlyGeneratedIn (D : Type u) [Category.{v} D] [Preadditive D]
    [HasShift D ℤ] : Prop :=
  HasCoproducts.{w} D ∧ ∃ (I : Type w) (E : I → D),
    (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E

variable (D : Type u) [Category.{v} D] [Preadditive D] [HasShift D ℤ]

/-- Universe-specific compact generation exposes both coproduct existence and the compact
generating family. -/
theorem isCompactlyGeneratedIn_iff_exists_compact_generatingFamily :
    IsCompactlyGeneratedIn.{w} D ↔
      HasCoproducts.{w} D ∧ ∃ (I : Type w) (E : I → D),
        (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E := Iff.rfl

/-- Compact generation is equivalent to arbitrary coproducts together with a compact
generating family. -/
theorem isCompactlyGenerated_iff_exists_compact_generatingFamily :
    IsCompactlyGenerated D ↔
      HasCoproducts.{u} D ∧ ∃ (I : Type u) (E : I → D),
        (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E := Iff.rfl

/-- Compact generation is equivalent to arbitrary coproducts together with a generating
family valued in the compact full subcategory. -/
theorem isCompactlyGenerated_iff_exists_compactSubcategory_generatingFamily :
    IsCompactlyGenerated D ↔
      HasCoproducts.{u} D ∧ ∃ (I : Type u) (E : I → compactObjectSubcategory D),
        IsGeneratingFamily (fun i ↦ (E i).obj) := by
  constructor
  · rintro ⟨hsums, I, E, hcompact, hgen⟩
    exact ⟨hsums, I, fun i ↦ ⟨E i, hcompact i⟩, hgen⟩
  · rintro ⟨hsums, I, E, hgen⟩
    exact ⟨hsums, I, fun i ↦ (E i).obj, fun i ↦ (E i).property, hgen⟩

end

end CategoryTheory
