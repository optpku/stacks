# Finite content ideals: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `IsContentIdeal.fg` | 5/5 | Finite generation follows from one finite expression for `x` in `I * M` plus leastness.  Flatness, Noetherianity, and finite generation of `M` are therefore intentionally absent. | `:= sorry` |

The theorem is a dot-style consequence of an explicit content-ideal proof.  It
returns the canonical proposition `Ideal.FG`; it does not choose a generating
set as public data.

## Exact proof-unit manifest

`IsContentIdeal.fg` is declared in
`ReasLib/Algebra/Module/ContentIdeal/Finite.lean` with body exactly `:= sorry`.
The intended proof extracts finitely many coefficients from `hI.mem`, spans
them, and applies `hI.le` for the reverse containment.

This proof was complete in the historical Lemma 15.24.2 file and is migration
debt for the generalized, flatness-free owner statement.
