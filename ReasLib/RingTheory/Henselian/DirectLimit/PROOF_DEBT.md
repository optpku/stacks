# Proof debt: Henselian directed limits

This leaf is the reusable directed-colimit owner for the `04GI` and `0FWT`
closure statements.  The carrier remains Mathlib's concrete `Ring.DirectLimit`;
no chapter-specific quotient or chosen colimit data is introduced.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Ring.DirectLimit.colimitHenselianLocalRing` | Canonical instance for the henselian property of a directed system of local rings.  Keeping the transition maps and `IsLocalHom` hypotheses explicit makes the instance apply to arbitrary directed systems without a global search loop. | `:= sorry` Prop instance |
| `Ring.DirectLimit.colimitStrictHenselianLocalRing` | Parallel strict-henselian closure API.  It is a separate instance because strict henselianity carries the residue-field condition and should not be inferred by a lossy forgetful wrapper. | `:= sorry` Prop instance |
| `Ring.DirectLimit.directedSystem_directLimit_henselianRing` | Canonical theorem for the colimit pair determined by a compatible directed system of henselian ideals.  It is not an instance because the compatibility proof is an explicit mathematical input that typeclass search cannot infer. | `:= sorry` theorem |

The `Nonempty` and `IsDirectedOrder` assumptions are part of the concrete
direct-limit construction, while `local notation R∞` is kept private to the
statement file.  There are no data-valued proof units in this leaf.

## Proof-unit manifest

1. `Ring.DirectLimit.colimitHenselianLocalRing` --
   `ReasLib/RingTheory/Henselian/DirectLimit.lean` -- prove the local-map
   direct-limit henselian criterion.
2. `Ring.DirectLimit.colimitStrictHenselianLocalRing` -- same file -- prove
   the strict-henselian refinement.
3. `Ring.DirectLimit.directedSystem_directLimit_henselianRing` -- same file --
   prove the compatible henselian-pair colimit statement.
