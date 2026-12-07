# Lemma 15.21.2 API rationale

This file is a tagged recall of the finite-free root-adjoining construction and its primitives; it
has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Polynomial.Monic.exists_finiteFree_extension_with_monic_linearFactor` | Packages the noncanonical extension ring, root, and complementary factor under `Exists`, while retaining every finite-free and factorization property needed by the source. |
| `Polynomial.Monic.finite_adjoinRoot` | Supplies module finiteness for the canonical `AdjoinRoot` model directly from monicity. |
| `Polynomial.Monic.free_adjoinRoot` | Supplies freeness separately because it is a stronger structural property with different downstream uses. |
| `AdjoinRoot.isRoot_root` | Records the canonical adjoined element's root equation without unfolding quotient representatives. |
| `RingHom.finiteFree_algebraMap` | Bundles finiteness and freeness as the map-level property used to describe the extension in tower arguments. |

The existential theorem is the ergonomic source view; the four primitives expose its canonical
construction route without selecting that model for all callers.
