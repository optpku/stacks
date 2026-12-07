# Proof Debt: Flatness and Universally Exact Short Complexes

`Flat.lean` contains only Prop-valued declarations.  Its proof units are kept
together because the flatness propagation results share the same tensor-exact
infrastructure.

| Proof unit | Required mathematical content |
|---|---|
| `CategoryTheory.ShortComplex.ShortExact.universallyExact_of_flat_X₃` | Show that tensoring the first map remains injective when the cokernel term is flat. |
| `CategoryTheory.ShortComplex.ShortExact.flat_X₁` | Combine universal exactness from flatness of `X₃` with flatness descent from the middle term. |
| `CategoryTheory.ShortComplex.ShortExact.flat_X₂` | Apply a tensor exactness diagram chase to flat left and right terms. |
| `CategoryTheory.ShortComplex.ShortExact.tensorLeft_shortExact_of_flat_X₃` | Package tensor-stable injectivity, exactness, and surjectivity as short exactness. |
| `CategoryTheory.ShortComplex.rTensor_f_injective_of_universallyExact` | Specialize universal injectivity of the first map to the chosen tensor factor. |
| `CategoryTheory.ShortComplex.flat_X₁_and_X₃_of_universallyExact` | Use universal injectivity for `X₁` and quotient flatness for `X₃`. |
| `CategoryTheory.ShortComplex.UniversallyExact.flat_X₁` | Project the left-term flatness conclusion. |
| `CategoryTheory.ShortComplex.UniversallyExact.flat_X₃` | Project the right-term flatness conclusion. |

