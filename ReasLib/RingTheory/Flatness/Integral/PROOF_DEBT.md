# Integral flatness descent: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.Flat.Integral.of_finitePresentation_mvPolynomial` | 5/5 | The namespace records the integral descent route, while the theorem states the reusable polynomial-module boundary directly.  It uses `RestrictScalars` for the underlying `R`-module, avoiding redundant module and scalar-tower arguments in the public API. | `:= sorry` |

`[Algebra.IsIntegral R S]` is canonical algebra property data and therefore remains an instance;
injectivity is an explicit argument because it belongs to the chosen algebra map.  Finite
presentation is required over `MvPolynomial (Fin n) R`, exactly where spreading out is used; the
statement does not over-strengthen this to a finite/free module assumption or require either ring
to be Noetherian or local.

The target of the flatness hypothesis is the canonical base change
`S tensor[R] RestrictScalars R (MvPolynomial (Fin n) R) M`.  Keeping this expression explicit
makes the scalar boundary visible and avoids publishing an auxiliary comparison equivalence or
installing a local tower instance as part of the interface.

## Exact proof-unit manifest

`Module.Flat.Integral.of_finitePresentation_mvPolynomial` is declared in
`ReasLib/RingTheory/Flatness/Integral.lean` with body exactly `:= sorry`.  Spread the finite
presentation to a finite injective integral subalgebra, apply finite-injective flatness descent,
and transport the result back along the canonical scalar-extension comparison.  The result is a
proposition and introduces no concrete data owner.
