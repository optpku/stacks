# Proof debt: descent of absolute integral closedness

The map/subring theorem is the reusable core.  Fraction-field statements are
separate equivalences so arbitrary `IsFractionRing` models remain supported
without making the canonical `FractionRing` construction the only interface.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsIntegrallyClosedIn.isAbsolutelyIntegrallyClosed` | Descends the splitting property through an arbitrary integrally closed algebra embedding.  The ambient algebra and `IsIntegrallyClosedIn` instances stay explicit to support noncanonical fraction models. | `:= sorry` |
| `IsAbsolutelyIntegrallyClosed.iff_isAlgClosed_of_isFractionRing` | Fraction-ring criterion for an arbitrary field model; this is the source-facing `0DCQ` bridge and avoids choosing an equivalence between fraction fields. | `:= sorry` |
| `IsAbsolutelyIntegrallyClosed.iff_isAlgClosed_fractionRing` | Convenience specialization to Mathlib's canonical `FractionRing A`, with the normal-domain assumptions visible at the declaration head. | `:= sorry` |

No data-valued fraction-field equivalence is introduced.  The two equivalences
are Prop statements and inherit only proof debt.

## Proof-unit manifest

1. `IsIntegrallyClosedIn.isAbsolutelyIntegrallyClosed` --
   `ReasLib/RingTheory/AbsolutelyIntegrallyClosed/IntegrallyClosed.lean`.
2. `IsAbsolutelyIntegrallyClosed.iff_isAlgClosed_of_isFractionRing` -- same file.
3. `IsAbsolutelyIntegrallyClosed.iff_isAlgClosed_fractionRing` -- same file.

The source descent and canonical fraction-ring equivalence had completed
proofs.  The arbitrary fraction-model statement is their reusable
generalization and remains proposition-valued.
