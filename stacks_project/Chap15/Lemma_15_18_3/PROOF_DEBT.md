# Lemma 15.18.3 API rationale

This file is a tagged recall of the direct-limit flat-locus owner and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ring.DirectLimit.FlatLocus.exists_stage` | Returns an existential stage at which the finitely presented flat-locus condition descends, because no stage is canonically determined by the directed system. |

Transition maps and the compatible ideal family remain explicit diagram data; finite presentation
and directedness remain canonical instances. The theorem selects no stage globally.
