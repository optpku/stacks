# Cohen--Macaulay fiber decomposition: proof debt

## API classification

`Algebra.CohenMacaulayFiber.Decomposition` bundles the finite set of occurring
fiber dimensions, the quotient ideals, the canonical product map, and the
separate geometric properties of every quotient factor.  In particular, its
`equiv_apply` field prevents the product equivalence from being unrelated to
the recorded quotient ideals.

## Concrete-data audit

The structure, its projections, `spec`, and `toAlgProduct` contain no direct
`sorry`, and their axiom traces do not contain `sorryAx`.  The Noetherian
instance used by the underlying fiber locus is proved in
`RingHom/Fiber/FiniteType.lean`.  This leaf constructs no inhabitant of the
structure.  The only new deferred result below is proposition-valued
(`Nonempty`), and this leaf does not use `Classical.choice` to expose a concrete
decomposition backed by that unfinished proof.

## Exact proof-unit manifest

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Decomposition` | `Decomposition.nonempty_of_finitePresentation_flat` | Obtain the finite clopen partition by nonempty Cohen--Macaulay fiber-dimension strata, construct the corresponding orthogonal idempotents and quotient-product equivalence, and prove finite presentation, flatness, Cohen--Macaulayness, equidimensionality, and the fiber-dimension formula for every factor. |
