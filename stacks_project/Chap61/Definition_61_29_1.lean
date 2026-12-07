module

public import stacks_project.Chap61.Definition_61_29_1_Derived
public import stacks_project.Chap61.Definition_61_29_1_Constructible
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.ProperBaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProetaleDerived
open RingedSite.Hom
open scoped ZeroObject

noncomputable section

universe u v z

/- The canonical owner separates coefficient universe v from module universe max v z.
This source-facing check retains that generality, including Type 0 coefficients. -/

/- Definition 61.29.1 (1): an object `K` of `D(X_proétale, Λ)` is constructible when it is
  derived complete with respect to `I` and its reduction has constructible cohomology sheaves
  and locally finite Tor dimension. -/
@[stacks 09C1] #check @AlgebraicGeometry.Scheme.ProetaleDerived.IsConstructible

/- Definition 61.29.1 (2): `D_cons(X, Λ)` is the full subcategory of constructible objects
  in `D(X_proétale, Λ)`. -/
@[stacks 09C1] #check @AlgebraicGeometry.Scheme.ProetaleDerived.ProetaleConstructible
