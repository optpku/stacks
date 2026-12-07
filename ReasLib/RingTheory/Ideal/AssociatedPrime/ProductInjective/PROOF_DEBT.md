# Associated-prime product injectivity

The owner `associatedPrimes.localizationProduct_injective` records the
reusable 0311 proposition that the product of the canonical maps
`LocalizedModule.mkLinearMap p.1.primeCompl M`, indexed by
`associatedPrimes R M`, is injective for a Noetherian ring.  The product map is
written explicitly in the declaration because it is the mathematical datum
being tested; no existential package or public choice is introduced.

The theorem remains `:= sorry` at the STATEMENT stage.  Its intended proof is
the associated-prime detection argument, while Chap10's historical theorem
name remains a source-facing bridge.  The owner is separate from the weakly
associated-prime localization leaf: the exact associated-prime index and the
Noetherian hypothesis are essential here, and silently substituting the weak
index would change the source conclusion.

Proof-unit manifest:

| Declaration | File | Role | Design reason |
| --- | --- | --- | --- |
| `associatedPrimes.localizationProduct_injective` | `ReasLib/RingTheory/Ideal/AssociatedPrime/ProductInjective.lean` | canonical proposition | Gives 15.23.12 and later module-injectivity consumers a short owner-level API without importing a chapter file. |
| `associatedPrimes.injective_of_localized_injective` | same file | bundled-index criterion | Takes exactly the localization hypotheses on the bundled associated-prime subtype, avoiding a redundant primewise disjunction for consumers already indexed by associated primes. |
| `associatedPrimes.injective_of_localized_injective_or_not_mem_associatedPrimes` | same file | primewise view | Accepts a hypothesis over all prime-spectrum points, matching local arguments that decide injectivity or non-membership one prime at a time. |

All three results are proposition-valued and have body exactly `:= sorry`.
The maps and primewise hypotheses are explicit parameters; Noetherianity is a
canonical ring property needed to use associated rather than weakly associated
primes.  Source and target modules use independent universes because the
injectivity argument places no size relation between them.  The two criterion forms are both retained because converting between a
bundled subtype family and a disjunction over all primes repeatedly creates
dependent transport noise in downstream proofs.
