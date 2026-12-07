module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Constructible

/-! Source-facing bridge for constructible pro-étale derived objects. -/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProetaleDerived

universe u v z

/- The canonical owner separates coefficient universe v from module universe max v z.
This source-facing check retains that generality, including Type 0 coefficients. -/

#check @AlgebraicGeometry.Scheme.ProetaleDerived.locallyHasFiniteTorDimension
#check @AlgebraicGeometry.Scheme.ProetaleDerived.locallyHasFiniteTorDimension_iff
#check @AlgebraicGeometry.Scheme.ProetaleDerived.IsConstructible
#check @AlgebraicGeometry.Scheme.ProetaleDerived.isConstructible_iff
#check @AlgebraicGeometry.Scheme.ProetaleDerived.IsConstructible.spec
#check @AlgebraicGeometry.Scheme.ProetaleDerived.instIsConstructible_zero
#check @AlgebraicGeometry.Scheme.ProetaleDerived.constructibleObjectProperty
#check @AlgebraicGeometry.Scheme.ProetaleDerived.constructibleObjectProperty_apply
#check @AlgebraicGeometry.Scheme.ProetaleDerived.ProetaleConstructible
#check @AlgebraicGeometry.Scheme.ProetaleDerived.ProetaleConstructible.mk
#check @AlgebraicGeometry.Scheme.ProetaleDerived.ProetaleConstructible.mem_iff
