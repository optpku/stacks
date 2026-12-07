# Lemma 15.21.7 API rationale

This file is a tagged recall of finite-injective projectivity descent and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.Projective.of_finite_injective_baseChange` | Mirrors the flatness-descent API in the target property namespace, keeping base-changed projectivity and algebra-map injectivity explicit while finite algebra and Noetherian source facts remain instances. |

The parallel naming with `Module.Flat.of_finite_injective_baseChange` makes assumption discovery
predictable and introduces no selected splitting.
