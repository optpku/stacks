# Relative completed-local algebra proof debt

This leaf records the algebra structure induced by a fixed algebra map
`R →+* S` and a chosen prime `q : Ideal S`.  The prime-local data are explicit
arguments; the two compatibility laws are proposition-valued statement-stage
proof units.  The algebra is intentionally a named datum rather than a global
instance because it depends on `q` and on the chosen relative localization
map.

## API rationale

| Declaration | Reuse | Design reason |
|---|---|---|
| `AdicCompletion.AtPrime.Relative.mapAlgebra` | 5/5 | The completed local ring at `q.under R` acts on the completed local ring at `q` through `AdicCompletion.mapLocalAlgebra`.  Naming the induced `Algebra` makes the scalar action available to later relative-completion constructions without installing a noncanonical global instance. |
| `AdicCompletion.AtPrime.Relative.algebraMap_eq_mapLocal` | 5/5 | This is the computation/specification view of the transported algebra structure.  Consumers can use the canonical completed-local ring map without unfolding the `Algebra` record or its proof fields. |
| `AdicCompletion.AtPrime.Relative.mapAlgebra_isScalarTower` | 5/5 | Relative completion arguments need the original `R`-action to agree with the two-stage completed-local action.  Exposing the tower law separately keeps it as a proposition and avoids rebuilding a local scalar-tower proof at every prime. |

The `q.IsPrime` hypothesis remains an instance because it is the canonical
condition required by `Localization.AtPrime`; the prime itself is an explicit
mathematical input.  No finite type, Noetherian, or henselian assumption is
added to this structural algebra API.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/AtPrime/Relative.lean` | `AdicCompletion.AtPrime.Relative.algebraMap_eq_mapLocal` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/Relative.lean` | `AdicCompletion.AtPrime.Relative.mapAlgebra_isScalarTower` | `:= sorry` | pending |

`mapAlgebra` is explicit derived data; no carrier or map is supplied by
`sorry`.  Any inherited `sorryAx` comes only from proposition-valued laws in
the canonical completion/localization owner.
