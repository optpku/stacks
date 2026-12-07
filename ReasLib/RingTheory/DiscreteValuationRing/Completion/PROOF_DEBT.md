# Proof debt: finite separable descent from a completed DVR

The theorem records the source existence statement at the DVR-completion boundary.  The witnesses
are not promoted to instances outside the existential package.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.Completion.existsFiniteSeparableBaseChange` | Reusable descent statement for finite separable extensions of the completed fraction field, with the recovery datum expressed by the canonical tensor-product base change. | `:= sorry` proposition |

## Proof-unit manifest

1. `DVR.Completion.existsFiniteSeparableBaseChange` --
   `ReasLib/RingTheory/DiscreteValuationRing/Completion.lean` -- descend a primitive element by
   coefficient approximation and Krasner's lemma, construct its finite separable simple extension,
   and prove the canonical tensor-product map is an algebra equivalence by generation and finrank.

## Data audit

The existential package is the mathematical content of Lemma 15.114.2.  It does not define a
chosen extension or global `Field`, `Algebra`, `FiniteDimensional`, or separability instance.
