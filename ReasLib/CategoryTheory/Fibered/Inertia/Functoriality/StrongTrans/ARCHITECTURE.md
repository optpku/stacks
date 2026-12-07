# Inertia strong transformations

This directory packages the inertia action into bicategorical strong transformations.  The
packaging layer deliberately has no independent definition of inertia maps.

## Owner order

```text
Inertia.map / Inertia.identitySection
  -> naturalityIso.component and naturalityIso
  -> Pseudofunctor.StrongTrans
  -> Computations readouts
```

`Forget/Construction.lean` owns the identity-arrow comparison for the forgetful map, its
naturality and `IsHomLift` specifications, and the resulting `forget.strongTrans`.  The identity
section file follows the same order.  The `Computations` leaves expose the packaged component,
forward/inverse naturality components, and underlying-arrow formulas; they are bridge lemmas, not
alternate maps or sections.

The object-valued component is kept concrete (`Iso.refl` followed by the existing inertia owner).
Only naturality, verticality, and bicategorical coherence are propositions, so deferred proof work
does not hide a chosen computational datum.  The private `Implementation` namespace contains only
coherence glue required by `Pseudofunctor.StrongTrans`.

## Parameters and reuse

The universe-stability binder is explicit only where the target pseudofunctor genuinely has that
fixed universe.  Category instances remain ambient; no local `letI` recreates the inertia
structure.  Consumers should import `Forget/Construction` for the data owner and the matching
`Computations` leaf for formulas.  The aggregate `Forget.lean` and `IdentitySection.lean` files
preserve the stable import path without introducing aliases.

The relative-to-absolute transformation is kept in the relative directory because its target
changes universe and factors through the pseudo-comma left endpoint.  It reuses
`RelativeInertia.toInertiaIso`; it does not duplicate the comparison construction.

## Review rule

When a new statement mentions a strong transformation, first reduce it to its `app` or
`naturality` field.  If the result is an inertia map/section formula, place the owner in the neutral
inertia functoriality or section module and add only a thin computation bridge here.  Add a new
strong-transformation declaration only when the source and target pseudofunctors are genuinely new.
