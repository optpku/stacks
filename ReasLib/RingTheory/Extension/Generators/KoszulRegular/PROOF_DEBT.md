# Koszul-regular presentation kernels: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.Generators.ker_isKoszulRegularIdeal_of_presentation` | Provides the directional transport needed when one presentation is known to be Koszul-regular and a consumer has chosen another presentation. |
| `Algebra.Generators.ker_isKoszulRegularIdeal_iff` | Packages presentation independence symmetrically, so intrinsic predicates can be stated without retaining a preferred presentation. |

The owner is `Algebra.Generators` because both ideals are kernels of finite
polynomial presentations of the same algebra. The two index types may live in
different universes and require only `Finite`; no enumeration, common `Fintype`,
or selected change-of-presentation equivalence enters the public API.

Both declarations are Prop-valued, so this leaf owns no concrete witness data.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Extension/Generators/KoszulRegular.lean` have bodies exactly
`:= sorry`:

1. `Algebra.Generators.ker_isKoszulRegularIdeal_of_presentation`
2. `Algebra.Generators.ker_isKoszulRegularIdeal_iff`
