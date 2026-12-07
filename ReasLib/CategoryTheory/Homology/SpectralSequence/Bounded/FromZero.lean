module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Boundedness of zero-based spectral sequences

Boundedness is tested on the initial page, which is page zero.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A zero-based cohomological spectral sequence is bounded when its initial page is bounded.
-/
@[stacks 0BDU "boundedness of a zero-based spectral sequence"]
def IsBoundedFromZero (E : CohomologicalSpectralSequence C 0) : Prop :=
  IsBounded E

/-- The zero-based boundedness predicate unfolds to boundedness of the initial page. -/
@[simp, stacks 0BDU "characterization of zero-based boundedness"]
theorem isBoundedFromZero_iff (E : CohomologicalSpectralSequence C 0) :
    IsBoundedFromZero E ↔
      IsBounded E := Iff.rfl

end CategoryTheory.CohomologicalSpectralSequence
