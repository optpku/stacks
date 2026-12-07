# Lemma 15.6.9 API

This source leaf is a tagged recall of the shared finite-projective pullback adjunction owner.

## API design reasons

| Recalled owner API | Source role |
|---|---|
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.property` | Gives the componentwise finite-projective condition from the source statement without retaining a second global object-property name. |
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.Category` | Presents the exact full subcategory appearing in the categorical equivalence. |
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.baseChangeFunctor` | Makes the functor in the source conclusion inspectable as explicit shared data. |
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.baseChangeFunctor_isEquivalence` | Is the canonical proposition corresponding to Lemma 15.6.9. |

The former chapter-local aliases and closure theorem had no repository consumer.  Removing them
avoids a second naming family for the same object property and functor, while the four tagged
checks retain source traceability.  The shared owner records the detailed reason for every API and
the concrete-data audit.

No local instance or notation is introduced.  The source directly imports the owner because every
checked object belongs to it, and `StacksCheckRecall` is used solely for tagged source checks.

## Proof-unit manifest

This recall leaf declares no theorem or lemma and therefore adds no `:= sorry` proof unit.  It also
constructs no new concrete data; the three owner data declarations are audited by `#print axioms`.
