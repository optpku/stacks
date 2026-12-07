# Annihilators in auto-associated rings: API design and proof debt

This leaf owns the reusable and source-facing forms of Lemma 15.15.2 (`05GN`).

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Ideal.annihilator_ne_bot_of_fg_of_ne_top_of_torsionOf_isIdealOfDefinition` | 5/5 | The witness-level theorem accepts exactly an element whose torsion ideal is an ideal of definition. It can be reused without requiring the stronger auto-associated class when a caller already has this witness. | `:= sorry` |
| `IsAutoAssociatedRing.annihilator_ne_bot_of_fg_of_ne_top` | 5/5 | This is the source-facing property `(P)`: auto-association supplies the torsion witness, while finite generation and properness stay explicit properties of the selected ideal. | `:= sorry` |

The witness theorem retains `[IsLocalRing R]` because `IsIdealOfDefinition` is meaningful in that
ambient local setting; the source theorem does not repeat it because `[IsAutoAssociatedRing R]`
already inherits locality. `I.FG` and `I ≠ ⊤` are explicit propositions about the chosen ideal and
must not become instances. Both results use Mathlib's canonical `Ideal.annihilator` and introduce
no data or local instance pins.

## Exact proof-unit manifest

Both deferred declarations are in
`ReasLib/RingTheory/Ideal/AssociatedPrime/AutoAssociated/Annihilator.lean` and have bodies exactly
`:= sorry`.

1. `Ideal.annihilator_ne_bot_of_fg_of_ne_top_of_torsionOf_isIdealOfDefinition` -- compare a least
   power of the proper finitely generated ideal with the torsion ideal and produce a nonzero
   annihilated multiple.
2. `IsAutoAssociatedRing.annihilator_ne_bot_of_fg_of_ne_top` -- obtain the torsion witness from
   auto-association and apply the witness-level theorem.

Both proofs were complete in the original chapter file.  This manifest records their migration
into the witness-level reusable theorem and its auto-associated specialization; it does not mark a
new gap in Lemma 15.15.2.
