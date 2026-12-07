# Generic-fiber reflexive comparison: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.Dual.genericLocalization_map_eval_bijective` | 5/5 | Records generic-fiber bijectivity of the canonical double-dual evaluation map as a proposition, without constructing an inverse in public data. | `:= sorry` |
| `Module.genericLocalization_map_torsionQuotient_bijective` | 5/5 | Gives the matching canonical quotient comparison independently; consumers may use either bijection without importing the composite map. | `:= sorry` |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf` | 5/5 | Accepts both bijectivity proofs explicitly because `LinearEquiv.ofBijective` uses them to construct inverse functions.  The `Of` suffix advertises this proof-parametric data boundary. | explicit definition |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf_comp_eval` | 5/5 | Is the defining equation on the canonical evaluation map and is the stable rewrite API for the comparison. | `:= sorry` |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf_unique` | 5/5 | Makes the defining equation a universal property, so downstream code need not unfold the composite of localization equivalences. | `:= sorry` |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf_congr` | 5/5 | Proves proof-independence explicitly, allowing callers to supply whichever bijectivity proofs are locally available. | `:= sorry` |

The two proof parameters are ordinary proposition arguments rather than
instances: they are not canonical search data, and making them explicit keeps
the non-Prop map free of theorem-level `sorryAx`.  The ring and module universes
are independent; Noetherianity is absent because generic-fiber bijectivity only
needs finite modules over a domain.

## Concrete-data audit

`#print axioms Module.Dual.toTorsionQuotientGenericLocalizationOf` reports only
`propext`, `Classical.choice`, and `Quot.sound`.  In particular it does not report
`sorryAx`.  The two `LinearEquiv.ofBijective` inverses are constructed from the
explicit `heval` and `hquot` inputs.  The three specification theorems are Props
and carry the expected statement-stage proof debt.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/Reflexive/GenericFiber.lean` have body exactly
`:= sorry`:

1. `Module.Dual.genericLocalization_map_eval_bijective`
2. `Module.genericLocalization_map_torsionQuotient_bijective`
3. `Module.Dual.toTorsionQuotientGenericLocalizationOf_comp_eval`
4. `Module.Dual.toTorsionQuotientGenericLocalizationOf_unique`
5. `Module.Dual.toTorsionQuotientGenericLocalizationOf_congr`

`Module.Dual.toTorsionQuotientGenericLocalizationOf` is concrete data and is
therefore deliberately absent from the proof-unit list.
