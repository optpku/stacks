# Lemma 15.21.6 API rationale

This file is a tagged recall of integral flatness descent from a polynomial algebra and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.Flat.Integral.of_finitePresentation_mvPolynomial` | States the theorem at the exact boundary used by the proof: integral algebra, finite presentation over the polynomial ring, and flatness there, with the underlying base module represented by canonical restriction of scalars. |

Injectivity remains an explicit map fact. No stronger finite-free or Noetherian hypothesis is
added to the reusable owner.
