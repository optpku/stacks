# Lemma 15.19.3 API rationale

This file is a tagged recall of tensor-base-change flat-locus descent and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.FlatLocus.tensorBaseChange_add_descends` | Adds the fixed algebra ideal only in the source-facing companion, preserving the exact closed-subset shape of 05LS. |
| `Ideal.FlatLocus.tensorBaseChange_descends` | Keeps the general descent theorem independent of that extra ideal, with containment, spectral surjectivity, and local flatness as separate hypotheses. |

The two forms avoid encoding the source specialization as optional data or weakening the reusable
owner with a disjunctive interface.
