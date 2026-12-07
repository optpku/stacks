# Proof debt: Krasner's lemma for complete local domains

This leaf owns the source-faithful perturbation theorem.  The root is existential source data, so
the theorem does not make a noncanonical root choice or install any instance.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsCompleteLocalRing.existsRoot_of_smallPerturbation` | Stable root-lifting API for a one-dimensional complete local domain.  Polynomial perturbations are expressed coefficientwise by `(maximalIdeal A ^ n).map Polynomial.C`, while the output precision uses the canonical `SModEq` relation. | `:= sorry` proposition |

## Proof-unit manifest

1. `IsCompleteLocalRing.existsRoot_of_smallPerturbation` --
   `ReasLib/RingTheory/Completion/Krasner.lean` -- prove openness of nonzero principal ideals from
   one-dimensionality, normalize the perturbation to a henselian lifting problem, and translate the
   lifted root back with the requested maximal-adic congruence.

## Data audit

The declaration is proposition-valued and returns exactly the existential root and precision bound
asserted by the source.  No public root-selection datum or computational map is defined.
