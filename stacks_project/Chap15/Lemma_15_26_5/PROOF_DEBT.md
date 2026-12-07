# Lemma 15.26.5 API rationale

This file recalls existence of a flattening center and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AffineBlowupChart.StrictTransform.existsCenterFiniteLocallyFreeOfRank` | Keeps the flattening ideal under `Exists` because it is noncanonical, while returning finite generation, zero-locus equality, and every chartwise rank conclusion in one reusable contract. |

The chosen open-locus element and desired rank are explicit inputs. No ideal witness becomes global
computational data.
