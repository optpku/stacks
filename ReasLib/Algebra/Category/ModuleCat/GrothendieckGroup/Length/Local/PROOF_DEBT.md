# Local Artinian Grothendieck length proof debt

`ModuleCat.K0.Finite.residueFieldClass` and `Finite.ofLength` are concrete data.  The equivalence
`ModuleCat.K0.finiteLengthEquiv` uses that explicit inverse, so it does not hide a new inverse map
inside `AddEquiv.ofBijective`; its `sorryAx` dependency is confined to the named inverse-law
proofs.

Reuse assessment: `new_owner` for the local residue-field generator and inverse laws, followed by
canonical data construction; the Artinian-general map itself is `reuse_existing` from the parent
`Length` leaf.

| API | Proof obligation |
| --- | --- |
| `CategoryTheory.ModuleCat.K0.Finite.ofLength_one` | Reduce `zmultiplesHom` at `1` to its generator. |
| `CategoryTheory.ModuleCat.K0.finiteLength_residueFieldClass` | Compute the length of the simple residue-field class as `1`. |
| `CategoryTheory.ModuleCat.K0.finiteLength_ofLength` | Use additivity of length on integer multiples and the residue-field computation. |
| `CategoryTheory.ModuleCat.K0.Finite.ofLength_finiteLength` | Use a composition series to express every finite-module class as its length times the residue-field class. |
| `CategoryTheory.ModuleCat.K0.finiteLength_bijective` (Lemma 10.55.7, Tag 00JI) | Package the two explicit inverse laws as bijectivity of the source length map. |
| `CategoryTheory.ModuleCat.K0.finiteLengthEquiv_apply` | Unfold the explicit equivalence; its forward map is definitionally `finiteLength`. |
| `CategoryTheory.ModuleCat.K0.finiteLengthEquiv_symm_apply` | Unfold the explicit equivalence; its inverse map is definitionally `Finite.ofLength`. |

## API design reasons

- The map stays in the Artinian-general `Length` owner.  `IsLocalRing R` first appears here because
  locality is used only to identify every simple factor with the unique residue field.
- Bijectivity is a separate proposition from `finiteLengthEquiv`.  This supports consumers that
  need only injectivity or surjectivity while the equivalence exposes the concrete inverse.
- `Finite.residueFieldClass` and `Finite.ofLength` mirror the projective `rankOne`/`free` API:
  the inverse is the integer multiple of a canonical simple generator, so downstream code can
  compose or inspect it without opening a classical choice.
- The namespace already owns `K'_0(R)`, so `finiteLength_bijective` and `finiteLengthEquiv` are
  unambiguous; root names beginning with `finiteGrothendieckGroup_` would repeat that ownership.
- The source and its residue-field generator live in one universe.  A universe-polymorphic local
  equivalence should be added only together with a reusable change-of-universe theorem for these
  Grothendieck groups.
- The two `_apply` theorems are stable glue APIs: downstream proofs can rewrite through either side
  without unfolding the equivalence implementation.
