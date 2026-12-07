# Restricted-scalar graded quotient memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `DirectSum.Decomposition.quotientGradingRestrictScalars` | `promote` | Canonical `R`-family for a quotient owned by an `S`-submodule; it prevents repeated restricted-scalar image definitions. |
| `DirectSum.Decomposition.quotientGradingRestrictScalars_eq_transport` | `promote` | Exposes the quotient-carrier transport needed to compare the `P.restrictScalars R` and `P` presentations. |
| `DirectSum.Decomposition.quotientRestrictScalars` | `promote` | It is the generic carrier-transport bridge from an `S`-submodule quotient to an `R`-graded quotient. |
| `quotientRestrictScalars_mk_mem` / `_decompose_mk` | `promote` | These projection bridges are useful to any restricted-scalar graded quotient, not just Proposition 10.58.7. |

## API design reasons

- `P : Submodule S M` is retained because the quotient ideal/submodule is genuinely defined over the
  larger scalar ring; the grading remains `Submodule R M`.
- The internal `letI` values are classified as proof-local temporary data and definitional-equality
  pins: the decomposition depends on the supplied homogeneity proof and must agree syntactically
  with the transported component family.  They are not exported as global instances.
- The quotient equivalence is concrete and named inside the owner, so downstream statements do not
  repeat `Submodule.Quotient.restrictScalarsEquiv` or rebuild its image-family equality.

## Deferred obligations

The quotient-family equality and component projection theorem are proposition-valued debt; no witness
or quotient carrier is hidden behind `sorry`.
