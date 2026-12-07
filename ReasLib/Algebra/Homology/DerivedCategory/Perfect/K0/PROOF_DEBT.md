# Proof Debt: K0 of Perfect Derived Modules

This manifest covers the Euler-characteristic and K₀ comparison owners for tags `0AFY` and
`0FCU`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `CategoryTheory.exists_eulerCharacteristicMap` | Define values from bounded finite-projective representatives, use quasi-isomorphism invariance for independence, and prove the shift, triangle, and representative laws from the complex-level Euler formulas. | `:= sorry` existence proposition |
| `CategoryTheory.exists_K0Comparison` | Descend the Euler map through `TriangulatedK0.lift`, construct the degree-zero inverse through projective K₀, and check both inverse laws on generators. | `:= sorry` existence proposition |
| `CategoryTheory.K0Comparison.bijective` | Combine injectivity from the left-inverse law with surjectivity from the right-inverse law. | `:= sorry` proposition |

## Data audit

`IsEulerCharacteristicValue`, `EulerCharacteristicMap`, `PerfectK0`, and `K0Comparison` expose the
mathematical predicates, maps, and inverse laws directly.  The two `Nonempty` theorems faithfully
record source existence and install no global choice.  Given a comparison, `K0Comparison.equiv` is
the deterministic additive equivalence built from its named map, inverse, and laws; it has no
whole-data `sorry`.
