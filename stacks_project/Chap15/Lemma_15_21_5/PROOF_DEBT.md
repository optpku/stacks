# Lemma 15.21.5 API rationale

This file is a tagged recall of finite-injective flatness descent and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.Flat.of_finite_injective_baseChange` | Places the theorem in the descended property namespace and keeps algebra-map injectivity plus base-changed flatness as explicit facts about the chosen extension and module. |

Finiteness and Noetherianity remain canonical instances. The API adds no temporary flatness
instance for the base-changed module.
