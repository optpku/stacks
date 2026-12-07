# Proof debt and API rationale: `QuasiRegular.Internal`

## Design decisions

| API | Reason for the chosen layer | Downstream use |
| --- | --- | --- |
| `internalPiece` | Names the source-facing stage quotient without introducing a new data owner.  It is an `abbrev` over `Ideal.AssociatedGraded.stage` and its canonical denominator. | Source bridges that need an explicit stage subtype or quotient representative. |
| `internal` | Packages the family as one direct sum, while leaving `Ideal.AssociatedGraded.gradedModule` as the reusable canonical carrier. | Compatibility with the chapter's internal polynomial-action presentation. |
| `internalPieceEquiv` | Reuses `Ideal.AssociatedGraded.internalPieceEquiv`; no duplicate quotient equivalence or hidden choice is introduced. | Transport of representative formulas to the standard associated-graded piece. |
| `internalAddEquiv` | A single direct-sum equivalence centralizes degreewise casts and prevents repeated local `let`/instance pins in chapter files. | Degree-zero/source comparison and future polynomial-action bridges. |
| `internalPolynomialSmul` | Defines the internal action only by transport from the canonical associated-graded polynomial action.  It does not repeat the finite monomial sum or quotient calculations. | Source computations that need the internal quotient presentation while retaining the canonical action. |
| `internalModule` | Installs the transported action once as a global named instance.  This removes competing chapter-local `SMul`/`Module` owners and makes typeclass inference deterministic. | Any downstream polynomial-linear map into or out of `internal`. |
| `internal_smul_eq` | Names the definitional transport formula at the public boundary instead of exposing `Equiv.smul` implementation details. | Rewriting old source polynomial-action formulas. |
| `internalAddEquiv_map_smul` | Records scalar compatibility once for the additive comparison; the chapter bridge can use it directly. | Linearization and polynomial source calculations. |
| `internalScalarTower` / `internalScalarTowerInstance` | Transports the canonical coefficient-polynomial tower to the internal carrier and registers exactly one global instance. | Quotient-linear and base-change consumers. |
| `internal_smul_eq` | Exposes the inferred scalar action as the explicit transported function without unfolding `AddEquiv.module`. | Rewriting source formulas and replacing old chapter polynomial-action names. |
| `internalLinearEquiv` | Promotes `internalAddEquiv` to the polynomial-linear boundary using exactly `internalModule`; no extra scalar-compatibility hypothesis is asked from callers. | Comparison maps whose codomain is the internal direct sum. |
| `internalLinearEquiv_apply` / `_symm_apply` | Keeps the linear and additive presentations interchangeable at the pointwise API, hiding transfer-instance implementation details. | Representative calculations and transport back to `Ideal.AssociatedGraded.gradedModule`. |

## Proof units

The carrier, action, instance, and equivalence declarations are deterministic data owners.  They
inherit proof fields from the canonical associated-graded and transfer-instance APIs.  The three
pointwise equality companions are deferred Prop-valued proof units; no map, action, or carrier is
hidden behind `sorry`.  If the underlying equivalence is later proved constructively, this API
surface remains unchanged.
