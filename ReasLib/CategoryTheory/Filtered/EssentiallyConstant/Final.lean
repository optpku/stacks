module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Limits.Final
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Transport

/-!
# Essentially constant diagrams and final functors

Presentation-wise essential constancy is invariant under restriction along a final functor.
The dual initial-functor statement is exposed alongside it so filtered and cofiltered
applications use the same API shape.
-/

@[expose] public section

universe uI vI uJ vJ uC vC

namespace CategoryTheory

namespace IsFiltered.IsEssentiallyConstant

/-- Essential constancy of a filtered diagram is invariant under restriction along a final
functor.  Filteredness of the target indexing category follows from finality and is not an
additional input. -/
@[stacks 0A1S "essential constancy under a final functor"]
theorem iff_comp_final {I : Type uI} {J : Type uJ} {C : Type uC}
    [Category.{vI} I] [Category.{vJ} J] [Category.{vC} C]
    [IsFiltered I] (H : I ⥤ J) [H.Final] (M : J ⥤ C) :
    IsFiltered.IsEssentiallyConstant M ↔
      IsFiltered.IsEssentiallyConstant (H ⋙ M) :=
  whiskerFinal_iff H M

end IsFiltered.IsEssentiallyConstant

namespace IsCofiltered.IsEssentiallyConstant

/-- Compatibility alias for `whiskerInitial_iff`. -/
alias iff_comp_initial := whiskerInitial_iff

end IsCofiltered.IsEssentiallyConstant

end CategoryTheory
