# Cartesian descent-data action architecture

This directory owns transport of descent data by cartesian based functors.  The construction is
independent of a stack condition: stack results consume these functors, but do not define them.

## Explicit, chosen, and fixed-owner layers

`Explicit` accepts source and target cleavages and owns the general object/map computations.
`Chosen` specializes to `Functor.Cleavage.ofIsFibered`; it is an ergonomic boundary, not a second
construction.  A consumer that needs definitional control or compares choices should use the
explicit layer, while ordinary fibred-category code can use the chosen layer.

The `FiberedCategoryOver` leaves bridge the universe-polymorphic cartesian owner to the fixed
bicategory of fibred categories.  They provide action, equivalence criteria, and pull-functor
comparisons without restating the general construction under a stronger owner type.

## Cover specialization

`Cover.functor` merely instantiates the indexing family with the arrows of a bundled
Grothendieck-topology cover.  It lives here rather than under `Stack` because neither endpoint is
assumed to satisfy descent.  The stack layer later asks whether the canonical fiber-to-descent
functor is an equivalence and uses this action for morphisms.

Keeping this boundary low has two downstream consequences: a proof about prestacks or arbitrary
fibred categories can import the cover action directly, and `Stack/Stackification` does not gain
an unrelated cover-descent dependency.  The old `Stack/Morphism` path is retained only as an
import compatibility shim and owns no declarations.

The `026F` attributes associate the universe-polymorphic and fixed-owner cover actions with the
source definition while keeping the actual API in this neutral directory.
