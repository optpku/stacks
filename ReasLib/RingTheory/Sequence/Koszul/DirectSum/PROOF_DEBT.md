# Koszul direct sums and tensor products: API design and proof debt

This leaf constructs both directions of the comparison between the Koszul
complex of a coproduct linear form and the tensor product of the two complexes,
then specializes it to concatenated finite families.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.DirectSum.forwardSummand` | Defines the `(p,q)` exterior contribution using canonical projections, alternating maps, and tensor-totalization inclusion. | Explicit alternating-map data. |
| `KoszulComplex.DirectSum.forwardComponent` | Sums all degree splittings and descends through the exterior-power universal property. | Explicit morphism data. |
| `KoszulComplex.DirectSum.reverseAmbient` | Defines the reverse operation as multiplication of the two exterior-algebra images. | Explicit linear-map data; no `sorryAx`. |
| `KoszulComplex.DirectSum.reverseAmbient_mem` | Proves that ambient multiplication lands in exterior degree `p + q`. | `:= sorry`. |
| `KoszulComplex.DirectSum.reverseSummand` | Restricts the explicit ambient multiplication using the preceding membership proof. | Explicit morphism data. |
| `KoszulComplex.DirectSum.reverseSummandTo` | Transports a summand along the explicit equality `p + q = n`, avoiding a second formula. | Explicit equality-transport view. |
| `KoszulComplex.DirectSum.reverseComponent` | Descends all reverse summands through the tensor totalization owner. | Explicit morphism data. |
| `KoszulComplex.DirectSum.forwardComponent_commSq` | Isolates differential compatibility of the forward components. | `:= sorry`. |
| `KoszulComplex.DirectSum.forwardComponent_reverseComponent` | States forward-then-reverse identity degreewise. | `:= sorry`. |
| `KoszulComplex.DirectSum.reverseComponent_forwardComponent` | States reverse-then-forward identity degreewise. | `:= sorry`. |
| `KoszulComplex.DirectSum.componentIso` | Packages the two explicit components with their inverse laws. | Explicit degreewise isomorphism data. |
| `KoszulComplex.DirectSum.isoTensor` | Bundles the component isomorphisms and commutative squares as a complex isomorphism. | Explicit complex isomorphism data. |
| `KoszulComplex.Family.appendLinearEquiv` | Uses canonical sum-index and `Fin (r+s)` equivalences to concatenate coordinates. | Explicit linear equivalence; no `sorryAx`. |
| `KoszulComplex.Family.appendLinearEquiv_apply` | Exposes its pointwise value as `Fin.append`. | `:= sorry`. |
| `KoszulComplex.Family.linearForm_append_comp_symm` | Supplies compatibility for the forward appended-family map. | `:= sorry`. |
| `KoszulComplex.Family.linearForm_append_comp` | Supplies compatibility for the reverse appended-family map. | `:= sorry`. |
| `KoszulComplex.Family.appendCoprodHom` | Defines the forward map through the inverse coordinate equivalence. | Explicit morphism data. |
| `KoszulComplex.Family.appendCoprodInv` | Defines the reverse map through the forward coordinate equivalence. | Explicit morphism data. |
| `KoszulComplex.Family.appendCoprodHom_inv_id` | States forward-then-reverse identity. | `:= sorry`. |
| `KoszulComplex.Family.appendCoprodInv_hom_id` | States reverse-then-forward identity. | `:= sorry`. |
| `KoszulComplex.Family.appendCoprodIso` | Packages the explicit appended-family maps and inverse laws. | Explicit isomorphism data. |
| `KoszulComplex.Family.appendIsoTensor` | Composes the appended-family/coproduct and coproduct/tensor isomorphisms into the source-facing result. | Explicit composite isomorphism data. |

The single-universe module surface follows the monoidal `ModuleCat R` tensor
owner.  Total-degree equalities are explicit arguments to transport helpers,
not hidden instances.  No choice of basis or decomposition is exported.

## Concrete-data audit

`reverseAmbient` and `appendLinearEquiv` are clean data.  Other maps may
inherit `sorryAx` only from exterior-degree membership, compatibility, or
chain-complex law fields.  Every isomorphism is assembled from separately
named forward and reverse maps; none uses a theorem asserting bare
bijectivity to select an inverse.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/DirectSum.lean` have bodies exactly
`:= sorry`:

1. `KoszulComplex.DirectSum.reverseAmbient_mem`
2. `KoszulComplex.DirectSum.forwardComponent_commSq`
3. `KoszulComplex.DirectSum.forwardComponent_reverseComponent`
4. `KoszulComplex.DirectSum.reverseComponent_forwardComponent`
5. `KoszulComplex.Family.appendLinearEquiv_apply`
6. `KoszulComplex.Family.linearForm_append_comp_symm`
7. `KoszulComplex.Family.linearForm_append_comp`
8. `KoszulComplex.Family.appendCoprodHom_inv_id`
9. `KoszulComplex.Family.appendCoprodInv_hom_id`

All other declarations listed above are explicit map or isomorphism data.
