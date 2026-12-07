# Proof debt: locally nilpotent fiber criteria

This leaf is the three-way consequence API for a locally nilpotent thickening:
module flatness, localized algebra-map flatness, and essential finite
presentation.  The common fiber and base hypotheses stay explicit so each
conclusion can be used independently.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Module.Flat.LocallyNilpotent.of_fiber_flat` | Core module-level implication; it avoids baking a ring-hom conclusion into the reusable flatness theorem. | `:= sorry` |
| `RingHom.Flat.atPrime_of_locally_nilpotent_fiber` | Prime-local ring-map flatness corollary, using the canonical residue-field fiber and the module criterion. | `:= sorry` |
| `RingHom.EssFinitePresentation.atPrime_of_locally_nilpotent_fiber` | Essential-finite-presentation companion for downstream localization arguments; it shares hypotheses but not data with the flatness result. | `:= sorry` |

`RestrictScalars` is written in the public statements because the module has a
specified `S'`-action; omitting it would change the scalar structure rather
than merely shorten notation.

## Proof-unit manifest

1. `Module.Flat.LocallyNilpotent.of_fiber_flat` --
   `ReasLib/RingTheory/Flat/LocallyNilpotent/Fiber.lean`.
2. `RingHom.Flat.atPrime_of_locally_nilpotent_fiber` -- same file.
3. `RingHom.EssFinitePresentation.atPrime_of_locally_nilpotent_fiber` -- same file.
