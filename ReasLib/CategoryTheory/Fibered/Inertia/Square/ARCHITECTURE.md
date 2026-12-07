# Inertia square architecture

The square layer captures the relative-inertia diagram and its bilimit comparison.  It separates
routes through the square from the universal-property proof so that object computations remain
usable without importing the entire bilimit package.

## Route owner and bilimit owner

```text
Routes/Construction
  -> Routes/ObjectComputations and MorphismComputations
  -> Comparison/Construction and Computations
  -> Bilimit/Construction and Computations
```

`Routes` owns the canonical maps from relative inertia to the target and source corners.  Its two
computation leaves expose the object, automorphism, and underlying-arrow formulas.  `Comparison`
owns the comparison isomorphism between the two routes, including forward and inverse naturality and
the paired `IsHomLift` facts.  `Bilimit` then packages the existing cone and bilimit witness; it is
not a second route construction.

This order reflects reuse.  A proof about a square commutes with a map can import `Routes` or
`Comparison` and avoid the universal-property machinery.  A limit argument imports `Bilimit` and
gets the same route owners by re-export.

## Data/specification boundary

The cone, comparison `Iso`, and bilimit witness are Type-valued owners.  Objectwise and morphismwise
equations are Prop-valued specifications in `Computations`.  Keeping these boundaries explicit
prevents a chosen cone or inverse from becoming the hidden definition of the square and makes
replacement of a proof of bilimiting harmless to downstream code.

## Generalization rule

The square is stated for the neutral based-category inertia construction.  Fixed fibered,
groupoid, or stack statements belong in their own bridge leaves and should consume the route maps
and comparison equations here.  If a new statement mentions only projections and a commuting cell,
it should be added to `Routes` or `Comparison`, not copied into a typed specialization.

The route and comparison data are neutral, and
`BasedCategory.RelativeInertia.Square.cone.isBilimit` is universe-polymorphic inside an ambient
homogeneous bicategory, but it specializes both based categories to the same universe.  It should
therefore not be advertised as an independently sized pseudo-pullback result.  A future generalization must provide
an actual resize/transport construction for the cone and its universal property; a theorem alias
would not close that gap.

## Import routing

Import `Routes/ObjectComputations` for object formulas, `Routes/MorphismComputations` for arrow
formulas, `Comparison` for route comparison, and `Bilimit` only for universal-property arguments.
The top-level `Square.lean` file remains an aggregate for chapter recalls.
