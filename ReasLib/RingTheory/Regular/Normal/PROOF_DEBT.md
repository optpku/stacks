# Normality along regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.isNormalRing` | Owns normality ascent at the regular-map abstraction, hiding the decomposition into flatness and geometrically regular fibers. |

Both rings stay Noetherian, matching the flat-fiber normality criterion used by
the source theorem. `IsNormalRing R` is a canonical ring property, while the
regularity proof is explicit map-specific evidence. No domain or injectivity
hypothesis is added separately.

## Exact proof-unit manifest

The declaration `RingHom.Regular.isNormalRing` in
`ReasLib/RingTheory/Regular/Normal.lean` has body exactly `:= sorry`.
