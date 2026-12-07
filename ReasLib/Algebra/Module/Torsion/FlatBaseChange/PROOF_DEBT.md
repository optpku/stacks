# Flat torsion-free base change: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.IsTorsionFree.baseChange_of_flat` | 5/5 | The declaration is a named instance because flat scalar extension canonically determines torsion-freeness of the canonical tensor product.  The namespace and tensor orientation make downstream inference predictable. | `:= sorry` |

Both rings are domains because the result is torsion-freeness over the target domain, not merely
regular-scalar injectivity over an arbitrary ring.  Flatness of `R'` over `R` and torsion-freeness
of `M` are canonical typeclass properties.  The public target is `R' tensor[R] M`, matching
Mathlib's scalar-first base-change convention; no tensor-commutation equivalence or local scalar
instance is exposed.

## Exact proof-unit manifest

`Module.IsTorsionFree.baseChange_of_flat` is declared in
`ReasLib/Algebra/Module/Torsion/FlatBaseChange.lean` with body exactly `:= sorry`.  Embed `M` into
its fraction-field tensor, preserve the injection by flat base change, and transport
torsion-freeness through canonical tensor reassociation.  The result is a proposition-valued
instance and introduces no concrete data.
