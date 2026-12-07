# Finite-family Koszul complexes: API design and proof debt

This leaf specializes the linear-form construction to a finite family while
keeping the named construction primary and notation secondary.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `koszulLinearForm` | Uses the canonical finite-family pairing `Module.piEquiv`; `Finite ι` suffices because no public enumeration is needed. | Explicit transparent data; no `sorryAx`. |
| `koszulLinearForm_basis` | Evaluates on a named basis vector, so this one theorem deliberately asks for `Fintype ι`. | `:= sorry`. |
| `KoszulComplex.family` | Names the family complex as the generic Koszul complex of `koszulLinearForm f`, avoiding a second complex implementation. | Transparent data view. |
| `KoszulComplex.family_X` | Exposes the exterior-power degree object without forcing consumers to unfold both family and generic owners. | `:= sorry`. |
| `KoszulComplex.family_isTermwiseFree` | Packages the reusable termwise freeness property. | `:= sorry`. |
| `KoszulComplex.family_isTermwiseFinite` | Separates finite generation from freeness for consumers needing only the weaker property. | `:= sorry`. |
| `KoszulComplex.powerComplex` | Names the zero-based system whose stage `n` uses powers `n + 1`; this convention matches positive ideal-power towers. | Transparent data view. |
| `K•(f)` and `K•[n](f)` | Scoped notation gives readable formulas without creating global parser or name conflicts; named APIs remain available for imports and search. | Notation views only. |

The index type has an independent universe and uses `Finite`, not `Fintype`,
throughout the data surface.  This avoids exporting an arbitrary enumeration.

## Concrete-data audit

`koszulLinearForm` itself has no `sorryAx`.  `family` and `powerComplex` inherit
only the proposition-valued differential-square debt of the generic
`koszulComplex`; their terms, family coefficients, and powers are explicit.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/Family.lean` have bodies exactly
`:= sorry`:

1. `koszulLinearForm_basis`
2. `KoszulComplex.family_X`
3. `KoszulComplex.family_isTermwiseFree`
4. `KoszulComplex.family_isTermwiseFinite`

`koszulLinearForm`, `KoszulComplex.family`, and
`KoszulComplex.powerComplex` are concrete data views.
