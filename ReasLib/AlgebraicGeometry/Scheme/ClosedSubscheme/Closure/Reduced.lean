module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import Mathlib.Data.List.TFAE
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Immersion.SchemeTheoreticImage

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeTheoreticClosure

variable {X : Scheme.{u}}

/-- An open subscheme of a reduced scheme is topologically dense exactly when its
canonical scheme-theoretic closure immersion is an isomorphism. -/
theorem dense_iff_eq_self_of_isReduced [IsReduced X] (U : X.Opens) :
    Dense (U : Set X) ↔ CategoryTheory.IsIso (schemeTheoreticClosureι U) := sorry

/-- An open subscheme of a reduced scheme is topologically dense exactly when it is
scheme-theoretically dense. -/
theorem dense_iff_schemeTheoreticallyDense_of_isReduced [IsReduced X] (U : X.Opens) :
    Dense (U : Set X) ↔ schemeTheoreticallyDense U := sorry

/-- For an open subscheme of a reduced scheme, topological density, invertibility of the
canonical closure immersion, and scheme-theoretic density are equivalent. -/
theorem density_tfae_of_isReduced [IsReduced X] (U : X.Opens) :
    List.TFAE [Dense (U : Set X), CategoryTheory.IsIso (schemeTheoreticClosureι U),
      schemeTheoreticallyDense U] := sorry

end AlgebraicGeometry.SchemeTheoreticClosure

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (U : X.Opens)

/-- A scheme containing a reduced open subscheme whose canonical scheme-theoretic
closure immersion is an isomorphism is reduced. -/
theorem isReduced_of_schemeTheoreticClosure_eq_self_of_isReduced
    [IsReduced U.toScheme] (hclosure : CategoryTheory.IsIso (schemeTheoreticClosureι U)) :
    IsReduced X := sorry

/-- For a reduced open subscheme, the canonical closure immersion is an isomorphism
exactly when the open subscheme is scheme-theoretically dense. -/
theorem schemeTheoreticClosure_eq_self_iff_schemeTheoreticallyDense_of_isReduced
    [IsReduced U.toScheme] :
    CategoryTheory.IsIso (schemeTheoreticClosureι U) ↔ schemeTheoreticallyDense U := sorry

end AlgebraicGeometry
