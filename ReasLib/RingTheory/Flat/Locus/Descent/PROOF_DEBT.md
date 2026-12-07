# Flat-locus descent: API design and proof debt

This leaf owns the descent half of the tensor-product flat-locus API for tags `05LL` and `05LS`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.Flat.localized_of_tensorBaseChange` | 5/5 | This prime-local statement is the algebraic core: flatness at one tensor prime descends when the corresponding target-base localization is flat over the source. | `:= sorry` |
| `Ideal.FlatLocus.tensorBaseChange_descends` | 5/5 | The global `05LL` theorem separates three independent hypotheses: containment of ideals, surjectivity on the relevant zero loci, and local flatness of the base change.  None is hidden in a stronger morphism class. | `:= sorry` |
| `Ideal.FlatLocus.tensorBaseChange_add_descends` | 5/5 | The `05LS` form adds a fixed algebra ideal to the closed subset while reusing the same descent mechanism; keeping it separate avoids a giant optional-parameter theorem. | `:= sorry` |

The tensor-product right algebra is again a local canonical pin.  `Set.SurjOn` is used rather than
global surjectivity of spectra because only primes in the selected closed subset need lifts.
Prime, ideal, and flatness witnesses remain explicit propositions; they are not instances.

## Exact proof-unit manifest

All three declarations are in `ReasLib/RingTheory/Flat/Locus/Descent.lean` and have bodies exactly
`:= sorry`.  The local theorem uses the tensor-fiber equivalence and flatness descent along a
localized base map.  Each global theorem lifts a relevant prime with
`Algebra.TensorProduct.existsPrimeOver`, applies the local theorem, and rewrites membership in the
corresponding zero loci.
