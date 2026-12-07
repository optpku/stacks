# Proof debt: localizations of absolutely integrally closed rings

The arbitrary localization-model theorem is the core API.  The canonical
`Localization M` instance is a thin convenience instance and does not replace
the model-level statement.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsAbsolutelyIntegrallyClosed.of_isLocalization` | Works for any `IsLocalization M B` model, preserving the target algebra and localization predicate explicitly. | `:= sorry` |
| `IsAbsolutelyIntegrallyClosed.localization` | Canonical Mathlib localization instance; it lets ordinary typeclass-based ring constructions use the model theorem without a manual transport. | `:= sorry` Prop instance |

The submonoid `M` is an explicit input because it determines the localization;
no denominator or root representative is selected as public data.

## Proof-unit manifest

1. `IsAbsolutelyIntegrallyClosed.of_isLocalization` --
   `ReasLib/RingTheory/AbsolutelyIntegrallyClosed/Localization.lean`.
2. `IsAbsolutelyIntegrallyClosed.localization` -- same file.

Both proofs existed in the historical Lemma 15.14.3 implementation; this is
proof-migration debt for the model-level theorem and its canonical instance.
