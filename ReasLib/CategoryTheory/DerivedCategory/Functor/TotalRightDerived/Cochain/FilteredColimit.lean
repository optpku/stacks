module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.FilteredColimit

/-!
# Filtered colimits of bounded-below cochain diagrams

This leaf gives the filtered-index facade for the finite-window comparison theorem.  The
comparison itself is the canonical `colimitComparison` from the cochain API; all hypotheses
needed by the finite truncation argument remain explicit here.  In particular, exactness of
the two colimit functors, preservation of derived lower bounds by the chosen total derived
functor, and the ordinary right-derived comparison in every nonnegative degree are not hidden
in a structure or replaced by an arbitrary isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe w wA wB uA vA uB vB

namespace CategoryTheory.Functor.RightDerived.Cochain

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
  [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive]
  [Functor.HasRightDerivedFunctor (toDerived F)
    (HomologicalComplex.quasiIso A (up ℤ))]
variable {J : Type*} [Category J]

section CommonLowerBound

variable [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
  [HasColimitsOfShape J B] [HasExactColimitsOfShape J B]
  [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
  [(functor F).CommShift ℤ] [(functor F).IsTriangulated]

/-- Filtered-colimit comparison for a common termwise lower bound.

The finite stupid-truncation induction is carried by
`RightDerived.Cochain.colimitComparison_isIso_of_common_lower_bound`; this theorem only
specializes its exact-colimit hypotheses to a filtered index and exposes the full input data.
The conclusion concerns the canonical map defined by the actual colimit injections.
-/
theorem colimitComparison_isIso_of_common_lower_bound_filtered
    (K : J ⥤ CochainComplex A ℤ) (a p : ℤ)
    (_hfiltered : IsFiltered J) (_hlex : PreservesFiniteLimits F)
    (hK : ∀ j, (K.obj j).IsStrictlyGE a)
    (hF : PreservesDerivedLowerBounds F)
    (hRD : ∀ (q : ℕ) (D : J ⥤ A),
      IsIso (colimit.post D (F.rightDerived q))) :
    IsIso (colimitComparison F K p) := by
  letI : IsFiltered J := _hfiltered
  letI : PreservesFiniteLimits F := _hlex
  exact colimitComparison_isIso_of_common_lower_bound F K a p hK hF hRD

end CommonLowerBound

end CategoryTheory.Functor.RightDerived.Cochain

end
