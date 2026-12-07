# Proof debt: Abhyankar's lemma for DVR base change

The owner exposes the arithmetic hypotheses separately and concludes the canonical branchwise
formal-smoothness property.  Divisibility is deliberately not hidden in an instance.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.Field.BaseChange.formallySmoothAtOfTameAndDvd` | Reusable Abhyankar statement for a selected normalization branch: separable residue extension, prime-to-residue-characteristic ramification, and index divisibility imply formal smoothness. | `:= sorry` proposition |

## Proof-unit manifest

1. `DVR.Field.BaseChange.formallySmoothAtOfTameAndDvd` --
   `ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Abhyankar.lean` -- insert the tame
   uniformizer-root Kummer layer, apply the finite-base-change formal-smoothness theorem, compare
   tower ramification indices, and finish with the weak-unramified plus residue-separable criterion.

## Data audit

The declaration is proposition-valued and uses the existing reduced tensor product, integral
closures, localizations, and branch map.  It introduces no Kummer generator, branch choice, or
comparison morphism as public data.
