module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.CoherentModule

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.PerfectDerived

/-- The degree-`0` derived object associated to a coherent `𝒪_X`-module on a regular scheme,
as an object of `PerfectDerived X`. Compatibility alias for `coherentFunctor.obj`;
no zero-dimensional support hypothesis is needed. -/
def ofCoherentZeroDimSupport {k : Type u} [Field k] (X : SchemeOverField k)
    [Scheme.Regular X.left] (ℱ : Coh X.left.toRingedSpace) : PerfectDerived X :=
  (coherentFunctor X).obj ℱ

/-- On a regular scheme, the inclusion of `ofCoherentZeroDimSupport X ℱ` recovers the
degree-`0` derived object of the coherent module `ℱ`. -/
theorem ofCoherentZeroDimSupport_obj {k : Type u} [Field k] (X : SchemeOverField k)
    [Scheme.Regular X.left] (ℱ : Coh X.left.toRingedSpace) :
    (inclusion X).obj (ofCoherentZeroDimSupport X ℱ) =
      (DerivedCategory.singleFunctor X.left.Modules (0 : ℤ)).obj ℱ.obj := rfl

end AlgebraicGeometry.SchemeOverField.PerfectDerived

end
