# Proof Debt: Absolute Pseudo-Coherent Models

The model witnesses below are proposition-valued conclusions.  Their complex and comparison
objects are explicit witnesses; the deferred work is only the mathematical proof that the
canonical representative exists or has the stated pseudo-coherence property.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `PseudoCoherent/Model` | `IsPseudoCoherent.exists_finiteFree_model` | Unpack pseudo-coherence into a bounded-above termwise finite-free representative and package the given comparison morphism as an isomorphism. |
| `PseudoCoherent/Model` | `CochainComplex.IsPseudoCoherent.of_boundedAbove_of_termwise` | Apply the bounded-above termwise pseudo-coherence criterion for cochain complexes. |
| `PseudoCoherent/Embedding` | `homologyMap_to_single_of_differential_cokernel_mono` | Identify the induced degreewise homology map with the canonical inclusion of cycles modulo boundaries into the incoming-differential cokernel. |
| `PseudoCoherent/Embedding` | `homologyToSingle_Q_map_to_single_of_differential_cokernel_mono` | Transport the complex-level monomorphism through the canonical comparison between complex homology and homology after applying `DerivedCategory.Q`. |
| `PseudoCoherent/Embedding` | `mono_homologyToSingle_precompose_iso` | Expand `homologyToSingle` and transport monicity through the homology isomorphism induced by precomposition with the source isomorphism. |
| `PseudoCoherent/Embedding` | `IsPseudoCoherent.exists_finitelyPresented_single_mono` | Choose a bounded-above finite-free model, use its incoming differential cokernel, and transport the canonical homology monomorphism to the original derived object. |
| `PseudoCoherent/IdealPower` | `IsPseudoCoherent.exists_finite_single_nonzero_of_mod_maximalIdeal_nontrivial` | Apply Artin--Rees to the finite-presentation embedding, quotient by a sufficiently high maximal-ideal power, and verify that the induced homology map remains nonzero. |

`PseudoCoherent/Embedding.to_single_of_differential_cokernel` is explicit data. Its index and
zero-composition fields use the canonical proofs `add_zero`, `sub_add_cancel`, and
`cokernel.condition`; no deferred declaration chooses its carrier or degreewise morphism.

## Core predicate API design

| Owner API | Design reason |
|---|---|
| `DerivedCategory.IsMPseudoCoherent` | Keeps the bounded finite-free approximation, comparison map, high-degree isomorphisms, and cutoff epimorphism in one existential proposition, ensuring the witnesses are coherent. |
| `DerivedCategory.IsPseudoCoherent` | Uses a bounded-above finite-free representative and derived isomorphism as the canonical absolute definition. |
| `IsMPseudoCoherent.mono` | Records monotonicity in the cutoff as a reusable theorem rather than exposing witness manipulation. |
| `IsMPseudoCoherent.ofIso` | Provides direct transport across one explicit derived isomorphism. |
| `IsMPseudoCoherent.closedUnderIsomorphisms`, `IsPseudoCoherent.closedUnderIsomorphisms` | Install only proposition-valued object-property closure, which is canonical categorical structure for these predicates. |
| `CochainComplex.IsMPseudoCoherent`, `CochainComplex.IsPseudoCoherent` | Are transparent views through `DerivedCategory.Q`; they introduce no parallel complex-level definition. |
| `ModuleCat.IsMPseudoCoherent`, `ModuleCat.IsPseudoCoherent` | Are transparent degree-zero-single-object views, matching the source module clauses without duplicating owners. |

The four theorem or instance declarations `mono`, `ofIso`, and the two
`closedUnderIsomorphisms` instances have body exactly `:= sorry`. All targets are propositions.
The four source predicates are explicit existential definitions or transparent abbreviations; no
complex, map, or isomorphism is selected as public data.
