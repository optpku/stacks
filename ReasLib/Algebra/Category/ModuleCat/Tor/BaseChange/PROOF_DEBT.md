# Proof Debt: Flat base change for Tor

This leaf owns the concrete comparison for tag `08HW`. It separates construction of the
tensor-product ring map and comparison morphism from their algebraic laws and invertibility.

## API design reasons

| Owner API | Design reason |
|---|---|
| `sourceRing`, `targetRing` | Name the actual algebras acting on source and target Tor objects; they are transparent tensor-product abbreviations. |
| `targetBaseRingHom` | Fixes the canonical base map through `R'`, used to give both factor maps one common `R`-algebra target. |
| `leftRingHom`, `rightRingHom` | Encode the two normalized factor maps separately, preserving their asymmetric source orientations. |
| the three factor-map laws | Prove agreement on `R` and mutual commutation, exactly the hypotheses needed by the tensor-product lift. |
| `productMap` | Builds `A tensor_R B -> A' tensor_R' B'` by the universal property. Its local target `Algebra R` instance is derived from `targetBaseRingHom` and remains implementation-local. |
| `productMap_includeLeft`, `productMap_includeRight` | Record the two computation rules of the lift so later scalar-action proofs do not unfold its construction. |
| `leftHom`, `rightHom`, `tail` | Separate scalar extension from bifunctoriality in the two Tor arguments; this makes the route of the comparison inspectable. |
| `initialComparison` | Composes canonical flat Tor base change over `R -> R'` with the two argument maps. Flatness of the ring map is explicit theorem evidence. |
| `rawAdjoint`, `rawAdjointFunction` | Transpose the `R'`-linear comparison before imposing the tensor-product action, keeping the underlying function available for law proofs. |
| `rawAdjoint_map_add`, `rawAdjoint_map_smul` | Supply exactly the fields required to bundle the raw function as a source-ring linear map. Statement-local module instances pin the canonical tensor actions. |
| `adjoint` | Bundles the proven function into a morphism over `A tensor_R B`; no linear map is selected by an existence proof. |
| `comparison` | Transposes `adjoint` along extension/restriction for the explicit `productMap`, yielding the source-facing base-change morphism. |
| `comparison_isIso` | Keeps the two normalized flatness hypotheses explicit, because their `Algebra` structures are determined by `aMap` and `bMap`; it asserts only invertibility. |

The six rings and the maps `aMap`, `bMap` are explicit because they determine the entire diagram.
Local instances occur only where a supplied ring map must define an algebra structure or where a
canonical Tor tensor action must be selected. Nothing is installed globally.

## Proof-unit manifest

The following declarations in `ReasLib/Algebra/Category/ModuleCat/Tor/BaseChange.lean` have body
exactly `:= sorry`:

- `leftRingHom_commutes`, `rightRingHom_commutes`, and
  `leftRingHom_commute_rightRingHom`;
- `productMap_includeLeft` and `productMap_includeRight`;
- `rawAdjoint_map_add` and `rawAdjoint_map_smul`;
- `comparison_isIso`.

All ring maps, module maps, functions, and the final comparison are explicit definitions. Some
inherit `sorryAx` through the proposition-valued law fields above, but no data declaration is a
whole-placeholder `sorry`.
