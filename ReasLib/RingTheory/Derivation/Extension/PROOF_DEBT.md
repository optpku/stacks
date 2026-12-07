# Proof debt: extension of absolute derivations

## API design

| Declaration | API reason |
|---|---|
| `Derivation.Extension.existsUnique_adicCompletion` | States the canonical extension property as `ExistsUnique` instead of selecting a derivation from a deferred existence proof.  The restriction equation uses `compAlgebraMap` and `compDer`, so consumers see the structural map rather than a pointwise implementation. |
| `Derivation.Extension.existsUnique_localization` | Quantifies an arbitrary localization model `A` with `[IsLocalization S A]`, making the theorem reusable without forcing a particular `Localization` carrier.  It likewise avoids a proof-selected extension datum. |
| `Derivation.Extension.exists_pow_smul_of_finiteType_awayIso` | Preserves the source's genuine existential outputs `N` and `D'`.  The away equivalence and regularity of the image of `g` are explicit map-specific inputs used to clear denominators; they are not global instances. |

The source derivation, ideal or submonoid, finite type algebra, element `g`, and away equivalence are
the mathematical inputs and therefore remain explicit.  No continuity structure, quotient-stage
map, Cauchy representative, or selected inverse is exposed publicly.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `Derivation.Extension.existsUnique_adicCompletion` | `ReasLib/RingTheory/Derivation/Extension.lean` | Construct the shifted compatible derivations on the adic quotient tower, descend them to the inverse limit, and prove uniqueness from the dense structural map. |
| `Derivation.Extension.existsUnique_localization` | `ReasLib/RingTheory/Derivation/Extension.lean` | Use the localization derivation formula and prove uniqueness by the localization induction principle. |
| `Derivation.Extension.exists_pow_smul_of_finiteType_awayIso` | `ReasLib/RingTheory/Derivation/Extension.lean` | Choose finitely many algebra generators, clear their away denominators by a common power of `g`, and assemble the extended derivation. |

