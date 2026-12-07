# Lemma 15.19.4 API rationale

This file is a tagged recall of direct-limit flat-locus descent and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ring.DirectLimit.FlatLocus.exists_stage_add` | Retains the fixed algebra ideal in the exact source conclusion and returns the descending stage existentially because no stage is canonical. |
| `Ring.DirectLimit.FlatLocus.exists_stage` | Provides the finite-presentation core without the extra ideal, making it reusable for ordinary flat loci. |

Map-level essential finite presentation is the precise algebra assumption; module finite
presentation stays canonical instance structure. Neither theorem selects a stage globally.
