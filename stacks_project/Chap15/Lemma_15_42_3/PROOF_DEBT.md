# Lemma 15.42.3 API rationale

This file recalls regularity ascent through a typed source-facing view and has no independent proof
units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.isRegularRing` | Displays the algebra structure, regular source, Noetherian target, and explicit regularity proof in the textbook argument order while reusing the general owner theorem. |

The typed lambda is a traceability view, not a wrapper declaration, and selects no localization or
fiber data.
