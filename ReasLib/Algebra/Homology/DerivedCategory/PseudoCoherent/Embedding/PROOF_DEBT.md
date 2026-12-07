# Proof Debt: Pseudo-Coherent Homology Embedding

This leaf separates explicit cokernel-to-single data from the proposition-valued facts that make
the construction useful. No module, morphism, or isomorphism is selected by `sorry`.

## API design

| API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.homologyToSingle` | Names the canonical homology map induced by a morphism to a single object and hides only the standard single/homology isomorphism. |
| `CategoryTheory.differentialCokernel` | Gives a stable name to the incoming-differential cokernel used by the construction. It is an abbreviation, not new data. |
| `CategoryTheory.to_single_of_differential_cokernel` | Owns the explicit cochain map built from the cokernel projection, so later amplitude arguments can reuse the same map. |
| `CategoryTheory.homologyMap_to_single_of_differential_cokernel_mono` | States the complex-level monomorphism before localization to the derived category. |
| `CategoryTheory.homologyToSingle_Q_map_to_single_of_differential_cokernel_mono` | Transports the preceding fact through the canonical localization functor. |
| `CategoryTheory.mono_homologyToSingle_precompose_iso` | Isolates the invariance under changing a chosen model by an isomorphism. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.exists_finitelyPresented_single_mono` | Exposes only the final existential statement; all chosen model data remain scoped inside `Prop`. |

## Proof strategy

The two cokernel monomorphism results identify homology with cycles modulo boundaries inside the
incoming differential cokernel. The isomorphism transport result follows by functoriality of
homology. For the final theorem, choose a bounded-above finite-free model, use finite presentation
of its differential cokernel, and transport the explicit map along the model isomorphism.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/PseudoCoherent/Embedding.lean`
have body exactly `:= sorry`:

- `CategoryTheory.homologyMap_to_single_of_differential_cokernel_mono`
- `CategoryTheory.homologyToSingle_Q_map_to_single_of_differential_cokernel_mono`
- `CategoryTheory.mono_homologyToSingle_precompose_iso`
- `CategoryTheory.DerivedCategory.IsPseudoCoherent.exists_finitelyPresented_single_mono`

The three data APIs audited at the end of the owner are explicit abbreviations or definitions.
