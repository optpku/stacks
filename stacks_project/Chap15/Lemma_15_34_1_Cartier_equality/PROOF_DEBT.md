# Lemma 15.34.1 API rationale

This file is a tagged recall of Cartier equality and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Algebra.cartier_equality` | States the transcendence degree as the Euler characteristic of the canonical degree-zero and degree-minus-one cotangent terms, without selecting bases or a transcendence basis. |

Finite-dimensional structures needed to interpret the formula are canonical owner instances and
need not be duplicated as chapter checks.
