# Lemma 15.15.2 API rationale

This file is a tagged recall of
`ReasLib/RingTheory/Ideal/AssociatedPrime/AutoAssociated/Annihilator.lean`; it has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAutoAssociatedRing.annihilator_ne_bot_of_fg_of_ne_top` | Gives the source-facing class method: every proper finitely generated ideal has nonzero annihilator in an auto-associated ring. |
| `Ideal.annihilator_ne_bot_of_fg_of_ne_top_of_torsionOf_isIdealOfDefinition` | Exposes the weaker witness-level primitive, allowing the annihilator argument whenever a suitable torsion ideal is known without manufacturing the stronger ring class. |

Finite generation and properness remain explicit properties of the selected ideal. The class
method is a thin ergonomic consequence of the more reusable primitive.
