# Graded quotient API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `DirectSum.Decomposition.quotientGrading` | `promote` | Canonical component family for a quotient by a same-scalar submodule; it is reused by every decomposition owner below. |
| `DirectSum.Decomposition.quotientComponentMap` | `promote` | The component map is a general submodule-quotient construction and does not depend on graded algebras. |
| `DirectSum.Decomposition.quotientPredecompose` / `quotientDecompose` | `promote` | The predecomposition and descended map are the fine-grained linear interfaces needed by quotient and associated-graded arguments. |
| `DirectSum.Decomposition.quotientDecomposition` | `promote` | The decomposition owner packages the inverse laws once without installing a proof-dependent global instance. |
| `Submodule.mapGradedSMul` | `promote` | Image gradings under scalar-compatible maps are reusable beyond the chapter quotient. |
| `Submodule.comapGradedSMul` | `promote` | Preimage gradings under scalar-compatible maps are the dual reusable construction for submodules and restriction maps. |

## API design reasons

- `quotientGrading` is a reducible name for the canonical family `(ℳ i).map N.mkQ`; no wrapper
  piece type or hidden quotient representative is introduced.
- Homogeneity is an explicit proposition argument to the descended map.  Registering a global
  instance from an arbitrary proof would create instance diamonds and make proof irrelevance affect
  elaboration.
- The source module is graded by `Submodule R M`, keeping the base scalar ring visible and allowing
  ordinary graded modules whose pieces are not submodules over the larger acting ring.
- `DirectSum` receives `fun i ↦ quotientGrading ℳ N i` only at its type-family boundary.  This is
  the smallest explicit carrier coercion Lean needs; the public grading itself remains a submodule
  family, so membership and graded-action APIs retain their canonical statement shape.

## Deferred obligations

Only inverse-law and homogeneity propositions are statement-stage debt.  Quotient maps and component
carriers are explicit data.
