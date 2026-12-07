# Proof Debt: Projective Modules

The local-ring freeness theorem is proposition-valued; its API does not choose a basis.

## API rationale

| API | Design reason |
|---|---|
| `Module.Projective.free_of_isLocalRing` | The theorem accepts projectivity as an explicit proof instead of installing a global `Module.Projective → Module.Free` instance.  This prevents expensive or circular typeclass search and lets consumers keep projectivity facts depending on temporary maps local.  The conclusion remains the canonical `Module.Free` class, so a consumer that genuinely needs basis-driven typeclass search can register only that derived fact in its narrow proof scope. |

## Proof units

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| Projective/LocalRing | Module.Projective.free_of_isLocalRing | Apply the local-ring theorem that arbitrary projective modules are free, for example through the countably generated reduction and finite-free-complement criterion. |

The exact statement-stage proof unit is `Module.Projective.free_of_isLocalRing` in
`ReasLib/Algebra/Module/Projective/LocalRing.lean`.
