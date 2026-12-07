module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.QuasiCompact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coproducts of sheaves over quasi-compact site objects

Sections over a quasi-compact object preserve filtered colimits with monomorphic transition
maps. This is the valid input to the finite-subcoproduct argument in Stacks 0935; sections
need not preserve even finite coproducts of sheaves of sets.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe s w w' v u

namespace CategoryTheory.GrothendieckTopology.QuasiCompactObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {W : C}

/-- The valid filtered-colimit input to Lemma 18.30.3 (1), as in Stacks 0738 (3):
sections over a quasi-compact object preserve filtered colimits with monomorphic transitions. -/
@[stacks 0935 "(1), corrected via 0738 (3)"]
theorem sheafSections_preservesFilteredColimit_of_mono
    (hW : J.QuasiCompactObject W) {I : Type w} [Category.{w'} I] [IsFiltered I]
    (F : I ⥤ Sheaf J (Type (max u v)))
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) :
    PreservesColimit F ((sheafSections J (Type (max u v))).obj (op W)) := sorry

end CategoryTheory.GrothendieckTopology.QuasiCompactObject

namespace CategoryTheory.Coverage.QuasiCompactObject

variable {C : Type u} [Category.{v} C] {K : Coverage C} {W : C}

/-- The corrected filtered-colimit form of Lemma 18.30.3 (1) for a chosen coverage.
Quasi-compactness is required for the generated topology; a coverage alone has no composition
axiom ensuring that quasi-compactness for its chosen covers suffices. -/
@[stacks 0935 "(1), corrected via 0738 (3)"]
theorem sheafSectionsPreservesFilteredColimitOfMono
    (hW : K.toGrothendieck.QuasiCompactObject W)
    {I : Type w} [Category.{w'} I] [IsFiltered I]
    (F : I ⥤ Sheaf K.toGrothendieck (Type s))
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) :
    PreservesColimit F ((sheafSections K.toGrothendieck (Type s)).obj (op W)) := sorry

end CategoryTheory.Coverage.QuasiCompactObject
