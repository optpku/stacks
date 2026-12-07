# Proof debt: maps out of ring direct limits

This leaf complements Mathlib's stagewise-injectivity theorem with explicit
joint-cover criteria.  Pointwise compatibility and bundled composition
compatibility are both retained because callers naturally possess either form.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Ring.DirectLimit.Lift.surjective_of_cover` | Primitive pointwise criterion: every target element is hit at some stage, and the compatible lift is therefore surjective. | `:= sorry` |
| `Ring.DirectLimit.Lift.surjective_of_comp` | Bundled `RingHom.comp` companion, avoiding repeated `DFunLike.congr_fun` adapters at categorical call sites. | `:= sorry` |
| `Ring.DirectLimit.Lift.bijective_of_injective` | Combines Mathlib's directed stagewise-injectivity result with joint coverage.  Directedness appears only here because surjectivity alone does not need it. | `:= sorry` |
| `Ring.DirectLimit.Lift.bijective_of_comp` | Bundled compatibility view of the bijectivity criterion, matching the surjectivity pair. | `:= sorry` |

The cover is a genuine pointwise existence hypothesis, not a chosen section;
no stage selector or preimage datum is exported.

## Proof-unit manifest

1. `Ring.DirectLimit.Lift.surjective_of_cover` --
   `ReasLib/RingTheory/DirectLimit/Lift.lean`.
2. `Ring.DirectLimit.Lift.surjective_of_comp` -- same file.
3. `Ring.DirectLimit.Lift.bijective_of_injective` -- same file.
4. `Ring.DirectLimit.Lift.bijective_of_comp` -- same file.
