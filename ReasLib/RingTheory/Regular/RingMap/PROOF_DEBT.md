# Regular ring maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular` | Places regularity on an explicit ring homomorphism and packages the two canonical clauses: flatness and geometric regularity of every residue-field fiber. A class is appropriate because these clauses are stable structural facts used by downstream instance search. |
| `RingHom.Regular.iff_flat_and_geometricallyRegular_fiber` | Gives an unbundled entry point for proofs and consumers that already have the two clauses as ordinary propositions. |
| `RingHom.Regular.Fiber.instIsRegularRing` | Registers regularity of each fiber as a canonical consequence of a regular map. |
| `RingHom.Regular.isRegularRing_fiber` | Provides the same consequence with an explicit regularity proof, avoiding a proof-local `letI` at call sites. |

The source and target are only assumed to be commutative rings. No Noetherian
assumption is added to the definition: geometric regularity already owns the
fiber-side finiteness needed by its consequences. The fiber condition is an
instance because it is uniquely determined by the regular-map instance; the
characterization theorem keeps arbitrary proof assembly explicit.

`RingHom.Regular` is Prop-valued concrete data and its definition has no proof
placeholder. All remaining debt in this leaf is Prop-valued.

## Exact proof-unit manifest

The following three declarations in `ReasLib/RingTheory/Regular/RingMap.lean`
have bodies exactly `:= sorry`:

1. `RingHom.Regular.iff_flat_and_geometricallyRegular_fiber`
2. `RingHom.Regular.Fiber.instIsRegularRing`
3. `RingHom.Regular.isRegularRing_fiber`
