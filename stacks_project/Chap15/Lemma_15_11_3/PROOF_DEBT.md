# Lemma 15.11.3 API rationale

The chapter file is a recall block for the canonical owner
`ReasLib/RingTheory/Henselian/InverseLimit.lean`; it contains no independent proof units.

## API design reasons

| Owner declaration | Source role | Design reason |
| --- | --- | --- |
| `CategoryTheory.SequentialInverseSystem.transitionMap_ker_isLocallyNilpotent` | algebraic core of 0CT7 | The theorem is namespaced by the inverse-system object and takes `KernelLocallyNilpotent`, replacing the former root-level theorem with a repeated raw successor condition. |
| `CategoryTheory.SequentialInverseSystem.limitProjection_ker_henselianRing` | main 0CT7 conclusion | The selected stage and the two system properties stay explicit, so the theorem cannot create an ambiguous `HenselianRing` instance for every projection kernel. |

The former root-level names had no repository consumers and duplicated the canonical owner
surface.  They are intentionally not retained as aliases: the tagged `#check` declarations keep
the textbook traceability without adding two further global proof obligations.  No local
notation, local instance, or selected concrete data is introduced by this source block.
