# Proof Debt: Finite-Product Integrality

`IsIntegral.pi_iff` is the canonical owner for the finite dependent-product
criterion used by Lemma 10.36.8.  It keeps the textbook's varying rings and
algebras while exposing the shortest reusable namespace-level name.

## API rationale

| Declaration | Decision and reason |
|---|---|
| `IsIntegral.pi_iff` | Promote the genuinely missing finite-family theorem; Mathlib's `IsIntegral.pair_iff` is only binary.  Keep `[Finite ι]` rather than forcing `[Fintype ι]`; the proof may obtain a finite enumeration internally. |
| `IsIntegral.pi_iff_of_constant` | Provide the common-base specialization at the same `IsIntegral` layer, so downstream code does not rebuild evaluation maps or temporary finite/integral instances.  The codomain assumptions are only `[∀ i, Ring (S i)]`; commutativity is not forced beyond what the algebra map needs. |
| `mem_integralClosure_pi_iff_of_constant` | Expose the fixed-base subalgebra-membership view used repeatedly by downstream normalization code; this prevents each consumer from transporting through `mem_integralClosure_iff` by hand.  Unlike primitive `IsIntegral`, Mathlib's canonical `integralClosure` object requires commutative target rings, so the owner keeps `[∀ i, CommRing (S i)]`. |
| `mem_integralClosure_pi_iff` | Keep the elementwise membership view next to the primitive integrality theorem; this is the natural bridge for subalgebra-valued constructions and avoids repeated `mem_integralClosure_iff` transport.  Its target commutativity is imposed by the canonical `integralClosure` owner, not by the proof. |
| `isIntegrallyClosedIn_pi_iff` | Promote the product stability theorem because it has a real Chap10 consumer and belongs to the same product owner rather than a numbered chapter.  Keep `[Finite ι]`: the converse must combine coordinatewise monic equations into one polynomial of a common degree, which is not available for an arbitrary infinite family. |

The owner imports the canonical `IsIntegral` definition plus the explicit
`ReasLib.Algebra.Algebra.Pi` computation layer and has no dependency on
Chap10/Chap15.  The theorem is proposition-valued, so its
`:= sorry` is proof debt and introduces no concrete witness data.

## Proof-unit manifest

| Proof unit | Intended route |
|---|---|
| `IsIntegral.pi_iff` | Use the polynomial product equivalence, evaluate a monic annihilating polynomial componentwise, and pad finitely many component polynomials to a common degree for the converse. |
| `IsIntegral.pi_iff_of_constant` | Derive the fixed-base criterion from the finite product criterion together with the diagonal product algebra's finite integral extension; the proof remains proposition-valued debt. |
| `mem_integralClosure_pi_iff_of_constant` | Rewrite both sides with `mem_integralClosure_iff` and apply `IsIntegral.pi_iff_of_constant`. |
| `mem_integralClosure_pi_iff` | Rewrite both sides with `mem_integralClosure_iff` and apply `IsIntegral.pi_iff`. |
| `isIntegrallyClosedIn_pi_iff` | Prove product algebra-map injectivity coordinatewise; map a product-integral element to each coordinate for one direction, and use the finite family to choose a common degree and combine the component equations for the converse. |

The chapter file `stacks_project/Chap10/Lemma_10_36_8.lean` is intentionally a
recall block rather than a second declaration: its 0CY8 source label is carried
by this owner, and the file only checks the canonical name.  `Lemma_10_36_10`
is also a recall block, and `Lemma_15_116_4` imports this leaf directly, so
their uses do not depend on a stale theorem implementation.  The latter now uses
`mem_integralClosure_pi_iff_of_constant` instead of rebuilding evaluation maps and temporary
finite/integral instances.  The unused private duplicate in
`Remark_15_115_1` was removed; that file does not retain an unnecessary import.
