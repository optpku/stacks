# Lemma 15.42.1 API rationale

This file recalls reducedness ascent along a regular map and its reusable ingredients; it has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.isReduced` | Gives the source-facing ring-level conclusion directly from a reduced source and regular map. |
| `RingHom.Regular.isReduced_fiber` | Isolates fiberwise reducedness, the regular-map-specific ingredient. |
| `RingHom.HasReducedFibers.isReduced_of_flat` | Owns the generic flat-map ascent theorem independently of full geometric regularity. |

This split lets other maps with reduced fibers reuse the algebraic ascent argument and prevents the
regular-map facade from duplicating it.
