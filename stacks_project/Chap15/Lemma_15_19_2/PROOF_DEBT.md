# Lemma 15.19.2 API rationale

This file is a tagged recall of the flat-locus tensor-tower owner and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.FlatLocus.tensorTower_add` | Preserves the source specialization where the closed subset is a sum of an extended base ideal and a fixed algebra ideal. |
| `Ideal.FlatLocus.tensorTower_of_map_le` | Owns the arbitrary-ideal core with map containment explicit, so reuse is not hard-coded to sums of extended ideals. |

The specialization is concise for the chapter, while the core keeps the weakest closed-subset
hypothesis and the same canonical tensor-product maps.
