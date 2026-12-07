# Prime-local finite presentation: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `PrimeLocalization.DetectsEquality` | 5/5 | Encodes the exact auxiliary property as existence of a finite family of prime localizations with injective diagonal map.  The family remains under `Exists`, so no noncanonical primes are exported as data. | explicit Prop definition |
| `PrimeLocalization.DetectsEquality.ofIsLocalRing` | 5/5 | Local rings use the canonical maximal-prime localization route; clients should not reconstruct the singleton family. | `:= sorry` |
| `PrimeLocalization.DetectsEquality.ofIsNoetherianRing` | 5/5 | Separates the Noetherian finite-associated-prime route from the property itself. | `:= sorry` |
| `PrimeLocalization.DetectsEquality.ofIsDomain` | 5/5 | Gives the generic-prime specialization without imposing Noetherianity. | `:= sorry` |
| `PrimeLocalization.DetectsEquality.ofIsReducedOfFiniteMinimalPrimes` | 5/5 | Makes finiteness of the actual minimal-prime set an explicit proposition; no `Fintype` or enumeration is required. | `:= sorry` |
| `PrimeLocalization.DetectsEquality.ofFiniteWeaklyAssociatedPrimes` | 5/5 | Exposes the weakest source criterion directly in terms of weakly associated primes. | `:= sorry` |
| `Module.FinitePresentation.ofFlatPrimeLocalizations` | 5/5 | Owns the polynomial-module descent theorem with the canonical finite-variable ring `MvPolynomial (Fin n) R`; detection and each local finite-presentation fact remain explicit inputs. | `:= sorry` |
| `Algebra.FinitePresentation.ofFlatPrimeLocalizations` | 5/5 | Provides the algebra form independently, avoiding repeated reduction to a polynomial presentation in consumers. | `:= sorry` |

`DetectsEquality` is a proposition, not a class: several unrelated hypotheses
can prove it, and instance search should not choose a finite prime family.  The
local instance `Algebra.TensorProduct.rightAlgebra` is a file-local definitional
pin for the iterated tensor product in the module theorem; it is not exported.
Ring, algebra, and module universes are independent wherever the tensor API
allows them.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/FinitePresentation/PrimeLocalization.lean` have body
exactly `:= sorry`:

1. `PrimeLocalization.DetectsEquality.ofIsLocalRing`
2. `PrimeLocalization.DetectsEquality.ofIsNoetherianRing`
3. `PrimeLocalization.DetectsEquality.ofIsDomain`
4. `PrimeLocalization.DetectsEquality.ofIsReducedOfFiniteMinimalPrimes`
5. `PrimeLocalization.DetectsEquality.ofFiniteWeaklyAssociatedPrimes`
6. `Module.FinitePresentation.ofFlatPrimeLocalizations`
7. `Algebra.FinitePresentation.ofFlatPrimeLocalizations`

`PrimeLocalization.DetectsEquality` is an explicit Prop definition and is not
a proof unit.
