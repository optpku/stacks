# Proof debt: excellent rings and permanence

## API design

| Declaration | API reason |
|---|---|
| `IsQuasiExcellentRing` | Quasi-excellence is canonical ring structure, so it is a `Prop` class extending the existing `IsGRing` and `IsJ2Ring` owners. The second universe records the universe in which the `J-2` test algebras live instead of imposing a same-universe restriction. |
| `IsExcellentRing` | Excellence is likewise canonical structure. Extending quasi-excellence and universal catenarity gives typeclass consumers both components without repackaging a conjunction. |
| `IsQuasiExcellentRing.ofComponents` | The component proofs are explicit inputs because this constructor is also useful when neither component should be installed globally. It avoids temporary instances in callers. |
| `isQuasiExcellentRing_iff` | The unbundled conjunction is the elimination and construction view for proposition-level arguments, while the class remains the canonical downstream interface. |
| `IsExcellentRing.ofComponents` | Quasi-excellence and universal catenarity may be derived locally, so the constructor accepts explicit proofs rather than requiring ambient instances. |
| `isExcellentRing_iff` | The iff exposes exactly the two mathematical components and keeps class projection details out of ordinary proofs. |
| `IsQuasiExcellentRing.of_finiteType` | The source ring cannot be recovered uniquely from the target algebra, so the base `R` is explicit and the result is a theorem rather than a global instance. |
| `IsQuasiExcellentRing.of_essFiniteType` | This is the reusable localization-of-finite-type statement. It remains separate from the finite-type specialization so consumers can state the weakest algebra hypothesis directly. |
| `IsExcellentRing.of_finiteType` | Finite-type excellence is the common specialization and prevents every caller from rebuilding the essentially-finite-type implication. The base remains explicit for the same ambiguity reason. |
| `IsExcellentRing.of_essFiniteType` | The theorem combines the independent essentially-finite-type permanence of quasi-excellence and universal catenarity without hiding the source algebra in instance search. |
| `IsExcellentRing.field` | Every field canonically has all three components and there is no hidden base choice, so a global instance is appropriate. |
| `IsExcellentRing.completeLocal` | Excellence of a Noetherian complete local ring is canonical target-only structure, so an instance lets later results infer it without a local adapter. |
| `IsExcellentRing.dedekindOfFractionRingCharZero` | The fraction-field characteristic is the exact arithmetic input for this canonical Dedekind-domain classification; the conclusion is therefore an instance. |
| `IsQuasiExcellentRing.nagataRing` | The theorem is universe-polymorphic and exposes the Nagata consequence even when the quasi-excellence test universe differs from the ring universe. |
| `IsQuasiExcellentRing.toNagataRing` | Typeclass search cannot infer an otherwise free universe parameter from `NagataRing R`, so the canonical instance is deliberately restricted to `IsQuasiExcellentRing.{u, u} R`; the theorem supplies the general case. |

All deferred bodies prove propositions or build `Prop` instances. The two class declarations themselves
contain no proof placeholder, and no chosen ring, prime, presentation, or inverse is exported as data.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsQuasiExcellentRing.ofComponents` | `ReasLib/RingTheory/Excellent.lean` | Assemble the two inherited class fields from explicit component proofs. |
| `isQuasiExcellentRing_iff` | `ReasLib/RingTheory/Excellent.lean` | Package and unpack the `IsGRing` and `IsJ2Ring` projections. |
| `IsExcellentRing.ofComponents` | `ReasLib/RingTheory/Excellent.lean` | Assemble quasi-excellence and universal catenarity. |
| `isExcellentRing_iff` | `ReasLib/RingTheory/Excellent.lean` | Package and unpack the two excellence components. |
| `IsQuasiExcellentRing.of_finiteType` | `ReasLib/RingTheory/Excellent/EssentialFiniteness.lean` | Combine finite-type permanence of the G-ring and J-2 components. |
| `IsQuasiExcellentRing.of_essFiniteType` | `ReasLib/RingTheory/Excellent/EssentialFiniteness.lean` | Apply the finite-type result after the canonical localization presentation. |
| `IsExcellentRing.of_finiteType` | `ReasLib/RingTheory/Excellent/EssentialFiniteness.lean` | Combine finite-type quasi-excellence with finite-type universal catenarity. |
| `IsExcellentRing.of_essFiniteType` | `ReasLib/RingTheory/Excellent/EssentialFiniteness.lean` | Combine the two essentially-finite-type permanence results. |
| `IsExcellentRing.field` | `ReasLib/RingTheory/Excellent/Field.lean` | Assemble the canonical field instances for G-ring, J-2, and universal catenarity. |
| `IsExcellentRing.completeLocal` | `ReasLib/RingTheory/Excellent/CompleteLocal.lean` | Assemble the complete-local instances for all excellence components. |
| `IsExcellentRing.dedekindOfFractionRingCharZero` | `ReasLib/RingTheory/Excellent/Dedekind.lean` | Assemble the characteristic-zero Dedekind instances for all components. |
| `IsQuasiExcellentRing.nagataRing` | `ReasLib/RingTheory/Excellent/Nagata.lean` | Derive the prime-quotient N-2 condition from G-ring formal fibers and J-2. |
| `IsQuasiExcellentRing.toNagataRing` | `ReasLib/RingTheory/Excellent/Nagata.lean` | Specialize the universe-polymorphic theorem to the uniquely inferable same-universe instance. |
