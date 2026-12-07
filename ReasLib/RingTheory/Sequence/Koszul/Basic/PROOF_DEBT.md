# Koszul linear-form complexes: API design and proof debt

This leaf owns the Koszul differential and chain complex attached to an
arbitrary linear form, together with the contraction/wedge identities used by
the homotopy layer.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `contractLeft_mem_exteriorPower` | Isolates the grading fact needed to restrict Clifford contraction to adjacent exterior powers. | `:= sorry`. |
| `CliffordAlgebra.contractLeft_ιMulti_eq_zero` | Gives the pure-generator vanishing criterion without exposing the internal quotient induction. | `:= sorry`. |
| `koszulDifferentialLinearMap` | Restricts the canonical contraction map to degree `n + 1 -> n`; the underlying function is fixed, and only codomain membership is proof-valued. | Explicit data. |
| `koszulDifferential` | Bundles that linear map as a `ModuleCat` morphism for chain-complex construction. | Transparent data view. |
| `koszulDifferentialLinearMap_apply_coe` | Connects the restricted map back to ambient Clifford contraction for calculations. | `:= sorry`. |
| `koszulDifferentialLinearMap_apply_ιMulti_eq_sum` | Exposes the standard alternating deletion formula on pure exterior generators. | `:= sorry`. |
| `koszulDifferential_sq` | Supplies exactly the `d^2 = 0` law required by `ChainComplex.of`. | `:= sorry`. |
| `koszulComplex` | Builds the complex from explicit exterior-power terms and differentials; it is an `abbrev` so these components remain definitionally visible. | Explicit data with the preceding Prop law. |
| `koszulLeftWedge` | Reuses the canonical exterior-power left-wedge map rather than defining a parallel operation. | Transparent data view; no `sorryAx`. |
| `KoszulComplex.X` | Provides a stable simplification theorem for the degree object of the constructed complex. | `:= sorry`. |
| `KoszulComplex.leftWedge` | Bundles left wedge as a morphism between the actual Koszul-complex terms. | Explicit data; no `sorryAx`. |
| `KoszulComplex.leftWedge_hom` | Relates the categorical morphism to its underlying linear map. | `:= sorry`. |
| `koszulLeftWedge_apply_ιMulti` | Gives the generator-level prepend formula used in explicit homotopies. | `:= sorry`. |
| `koszulLeftWedge_apply_coe` | Gives the ambient exterior-algebra multiplication view. | `:= sorry`. |
| `KoszulDifferential.zero_oneEquiv` | Identifies the degree-one differential with the original linear form. | `:= sorry`. |
| `KoszulDifferential.comp_leftWedge_zero` | Records the contraction-wedge identity in degree zero. | `:= sorry`. |
| `KoszulDifferential.comp_leftWedge_add_comp` | Records the positive-degree homotopy identity used to assemble the null-homotopy. | `:= sorry`. |
| `koszulCoprodScalarLinearMap` | Uses the canonical coproduct of `phi` and scalar multiplication to model adjoining one Koszul element. | Transparent data view; no `sorryAx`. |
| `koszulCoprodScalarLinearMap_apply` | Exposes the expected coordinate formula `phi(x) + r * a`. | `:= sorry`. |

The ring and module have independent universes.  No finite-generation,
freeness, or Noetherian assumption belongs in the linear-form construction.
The categorical wrappers are separate from the underlying linear maps because
exterior-algebra computations use the latter while homological APIs use the
former.

## Concrete-data audit

`koszulDifferentialLinearMap` has an explicit contraction function; its
inherited `sorryAx` is confined to the proof that contraction lands in the
specified exterior degree.  `koszulComplex` has explicit terms and
differentials; its additional `sorryAx` is the proposition-valued `d^2 = 0`
field.  `koszulLeftWedge`, `KoszulComplex.leftWedge`, and
`koszulCoprodScalarLinearMap` have no `sorryAx`.  All data declarations and
their defining laws are sampled with `#print axioms`.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/Basic.lean` have bodies exactly
`:= sorry`:

1. `contractLeft_mem_exteriorPower`
2. `CliffordAlgebra.contractLeft_ιMulti_eq_zero`
3. `koszulDifferentialLinearMap_apply_coe`
4. `koszulDifferentialLinearMap_apply_ιMulti_eq_sum`
5. `koszulDifferential_sq`
6. `KoszulComplex.X`
7. `KoszulComplex.leftWedge_hom`
8. `koszulLeftWedge_apply_ιMulti`
9. `koszulLeftWedge_apply_coe`
10. `KoszulDifferential.zero_oneEquiv`
11. `KoszulDifferential.comp_leftWedge_zero`
12. `KoszulDifferential.comp_leftWedge_add_comp`
13. `koszulCoprodScalarLinearMap_apply`

The differential, complex, wedge maps, and coproduct linear form are concrete
data owners and are not theorem-level placeholders.
