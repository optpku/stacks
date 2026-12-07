# Proof debt: depth bounds for linear maps

This leaf derives kernel/range depth statements from a single concrete linear
map.  It avoids requiring callers to build a short exact sequence or install
temporary finiteness instances for the image.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `LinearMap.moduleDepth_range_ge_min` | Quotient-side depth-lemma inequality for the canonical range submodule. | `:= sorry` |
| `LinearMap.moduleDepth_ker_ge_min` | Submodule-side companion for the canonical kernel, kept atomic because it has a different shifted bound. | `:= sorry` |
| `LinearMap.moduleDepth_range_eq_of_surjective` | Identifies the range depth with the codomain depth under explicit surjectivity, avoiding a chosen linear equivalence. | `:= sorry` |
| `LinearMap.moduleDepth_ge_one_of_codomain` | The degree-one Hom-depth consequence is kept separate because it needs only the first depth threshold and is the direct owner for Lemma 15.23.10 (1). | `:= sorry` |
| `LinearMap.moduleDepth_ge_two_of_codomain` | The degree-two companion is an independent reusable threshold used by reflexivity and `S2`; it should not be encoded by a numeral-polymorphic wrapper with harder inference. | `:= sorry` |

Only the first two inequalities require finiteness of the source and kernel;
the surjective range identification is stated under the weaker structural
module assumptions.  The two Hom-depth theorems require a Noetherian local
ring and finite source/codomain because they specialize the finite-module depth
machinery; their threshold hypotheses remain explicit propositions rather than
instances.

## Proof-unit manifest

1. `LinearMap.moduleDepth_range_ge_min` --
   `ReasLib/RingTheory/Depth/LinearMap.lean`.
2. `LinearMap.moduleDepth_ker_ge_min` -- same file.
3. `LinearMap.moduleDepth_range_eq_of_surjective` -- same file.
4. `LinearMap.moduleDepth_ge_one_of_codomain` -- same file.
5. `LinearMap.moduleDepth_ge_two_of_codomain` -- same file.
