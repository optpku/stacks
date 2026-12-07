module

public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

universe u v

namespace CategoryTheory.Mono

/-- Deprecated compatibility alias for `CategoryTheory.mono_comp`, preserving the old argument order. -/
@[deprecated CategoryTheory.mono_comp (since := "2026-11-14")]
abbrev comp {C : Type u} [Category.{v} C] {X Y Z : C}
    (first : X ⟶ Y) (second : Y ⟶ Z) [Mono first] [Mono second] :
    Mono (first ≫ second) := CategoryTheory.mono_comp first second

end CategoryTheory.Mono
