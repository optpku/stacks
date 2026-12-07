# Koszul cofiber comparisons: API design and proof debt

This leaf explicitly identifies adjoining a scalar to a Koszul complex with a
homotopy cofiber and specializes the result to a snoc finite family.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.Cofiber.succSplitHom` | Gives the explicit contraction/projection map from exterior degree `n + 1` to the two cofiber summands. | Explicit morphism data. |
| `KoszulComplex.Cofiber.succSplitInv` | Gives the explicit inverse using inclusion and left wedge with `(0, 1)`. | Explicit morphism data. |
| `KoszulComplex.Cofiber.succSplitInv_hom_id` | States inverse-then-forward identity. | `:= sorry`. |
| `KoszulComplex.Cofiber.succSplitHom_inv_id` | States forward-then-inverse identity. | `:= sorry`. |
| `KoszulComplex.Cofiber.succSplitIso` | Packages the two displayed maps as a degreewise isomorphism; no inverse is chosen from bijectivity. | Explicit isomorphism data. |
| `KoszulComplex.Cofiber.not_rel_zero_next` | Supplies the zero-degree branch relation fact required by Mathlib's cofiber coordinates. | `:= sorry`. |
| `KoszulComplex.Cofiber.rel_succ` | Supplies the positive-degree downward relation. | `:= sorry`. |
| `KoszulComplex.Cofiber.componentIso` | Chooses canonical degree-zero and successor formulas by pattern matching on `n`. | Explicit degreewise isomorphism data. |
| `KoszulComplex.Cofiber.componentIso_commSq` | Isolates compatibility of each degreewise isomorphism with differentials. | `:= sorry`. |
| `KoszulComplex.Cofiber.coprodScalarIso` | Uses `Hom.isoOfComponents` to bundle the explicit component isomorphisms and commutative squares. | Explicit complex isomorphism data. |
| `KoszulComplex.Family.snocLinearEquiv` | Uses the canonical `Fin (r + 1)`/`Option (Fin r)` coordinate equivalence to split the final entry. | Explicit linear equivalence; no `sorryAx`. |
| `KoszulComplex.Family.linearForm_snoc_comp_symm` | Supplies compatibility for the forward snoc map. | `:= sorry`. |
| `KoszulComplex.Family.linearForm_snoc_comp` | Supplies compatibility for the inverse snoc map. | `:= sorry`. |
| `KoszulComplex.Family.snocCoprodHom` | Defines the forward Koszul map through the inverse coordinate equivalence. | Explicit morphism data. |
| `KoszulComplex.Family.snocCoprodInv` | Defines the reverse Koszul map through the forward coordinate equivalence. | Explicit morphism data. |
| `KoszulComplex.Family.snocCoprodHom_inv_id` | States forward-then-reverse identity. | `:= sorry`. |
| `KoszulComplex.Family.snocCoprodInv_hom_id` | States reverse-then-forward identity. | `:= sorry`. |
| `KoszulComplex.Family.snocCoprodIso` | Packages the two explicit snoc maps and inverse laws. | Explicit isomorphism data. |
| `KoszulComplex.Family.truncateLastIsoCofiber` | Composes canonical reindexing, snoc, and coproduct-scalar isomorphisms to give the textbook final-generator view. | Explicit composite isomorphism data. |
| `KoszulComplex.coprodScalarMul_exists_homotopyEquiv` | Lifts the generic scalar-product cofiber theorem to an arbitrary linear-form Koszul complex while keeping the connecting map existential. | `:= sorry`. |
| `KoszulComplex.Family.snocMul_exists_homotopyEquiv` | Provides the finite-family specialization without selecting a connecting map or homotopy equivalence. | `:= sorry`. |

The cofiber construction uses the same universe as `ModuleCat R`, matching the
categorical owner.  The existential product-scalar theorems intentionally do
not expose noncanonical connecting maps as data.

## Concrete-data audit

All forward and reverse maps are displayed explicitly before any isomorphism
is bundled.  `succSplitIso` and `snocCoprodIso` depend on `sorryAx` only through
their Prop inverse laws; `componentIso` and `coprodScalarIso` additionally
inherit relation and commutative-square proof fields.  `snocLinearEquiv` is
clean.  `truncateLastIsoCofiber` is a composition of these named isomorphisms,
not a theorem-selected inverse.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/Homotopy/Cofiber.lean` have bodies exactly
`:= sorry`:

1. `KoszulComplex.Cofiber.succSplitInv_hom_id`
2. `KoszulComplex.Cofiber.succSplitHom_inv_id`
3. `KoszulComplex.Cofiber.not_rel_zero_next`
4. `KoszulComplex.Cofiber.rel_succ`
5. `KoszulComplex.Cofiber.componentIso_commSq`
6. `KoszulComplex.Family.linearForm_snoc_comp_symm`
7. `KoszulComplex.Family.linearForm_snoc_comp`
8. `KoszulComplex.Family.snocCoprodHom_inv_id`
9. `KoszulComplex.Family.snocCoprodInv_hom_id`
10. `KoszulComplex.coprodScalarMul_exists_homotopyEquiv`
11. `KoszulComplex.Family.snocMul_exists_homotopyEquiv`

All remaining declarations listed above are explicit map, equivalence, or
isomorphism data.
