# First-order quotient extensions: proof debt

## API classification

`Ideal.FirstOrder` owns the canonical map `R/I² → R/I`, the induced extension,
its kernel description, universality, and its cotangent comparison.  These
declarations depend only on the ideal `I`; no presentation or source-item data
appears in their types.

## Concrete-data audit

`factor` is `Ideal.Quotient.factorₐ`, `extension` uses its proved surjectivity, and
`cotangentEquiv` is composed from Mathlib's `Ideal.cotangentEquivIdeal`, equality
transport of the kernel ideal, and `Extension.kerCotangentEquiv`.  These three
data declarations do not depend on `sorryAx` and choose no basis or presentation.

## Exact proof-unit manifest

There are no `sorry` proof units in `Quotient.lean`. In particular,
`Ideal.FirstOrder.isUniversal` is proved directly from the universal property
of `Ideal.Quotient.liftₐ`.
