# Finite-module Grothendieck length proof debt

The existing `ModuleCat.K0.finiteLength` owner is retained.  Its body is deterministic quotient-
lift data; its only deferred input is the Prop-valued relation proof `finiteLength_relations`.

| API | Proof obligation |
| --- | --- |
| `CategoryTheory.ModuleCat.K0.finiteLength_relations` | Use additivity of `Module.length` on short exact sequences and finite length of finitely generated modules over an Artinian ring. |
| `CategoryTheory.ModuleCat.K0.finiteLength_finiteOf` | Apply `ObjectProperty.GrothendieckGroup.lift_of` to a bundled generator. |
| `CategoryTheory.ModuleCat.K0.finiteLength_finiteClass` | Specialize the bundled generator formula to `FGModuleCat.of R M`. |

## API design reasons

- This is `reuse_existing`, not a parallel promotion: `finite`, `finiteOf`, `finiteClass`, and the
  universe-polymorphic `finiteLength` family already live under the correct `ModuleCat.K0` owner.
- The ring assumption remains `[Ring R]`; `[IsArtinianRing R]` is exactly what makes the generator
  length finite.  Locality is needed only by later residue-field and composition-series results.
- The generator functional uses `Module.length.toNat`, the direct specialization of Mathlib's
  canonical `ℕ∞`-valued invariant.  Using `Module.natLength` would force each bundled generator to
  expose object-local Noetherian and Artinian instances even though the Artinian-ring/finite-module
  hypotheses already prove finiteness globally.
- `finiteLength_relations` isolates proof debt from the concrete map.  The map uses the shared
  Grothendieck universal lift rather than exposing the quotient presentation.
- Both bundled and unbundled `_finiteOf`/`_finiteClass` specs are retained because they serve
  different consumers and eliminate repeated local packaging in rank and Hilbert-function code.
- The short leaf name is possible because the namespace owns `K'_0`; no root-level
  `finiteGrothendieckGroup_lengthMap` alias is needed.
