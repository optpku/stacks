# Exact-sequence torsion-freeness: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.IsTorsionFree.of_exact_of_injective` | 5/5 | The owner records the minimal left-exact statement: exactness and injectivity suffice, so the source's unused surjectivity hypothesis is not forced on downstream callers. | `:= sorry` |

The theorem works over an arbitrary ring, rather than a commutative domain, because Mathlib's
torsion-free predicate is formulated using regular scalars.  Exactness and injectivity are facts
about the selected maps and therefore stay explicit.  Torsion-freeness of the end modules is
canonical instance data.  The result is a theorem, not an instance, because its derivation depends
on noncanonical maps and proofs supplied by the caller.

## Exact proof-unit manifest

`Module.IsTorsionFree.of_exact_of_injective` is declared in
`ReasLib/Algebra/Module/Torsion/Exact.lean` with body exactly `:= sorry`.  Apply
`isSMulRegular_of_range_eq_ker` for each regular scalar, using injectivity of the first map and
exactness to identify its range with the second kernel.
