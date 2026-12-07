# Compatible power-series presentations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `exists_powerSeries_presentation_of_localHom_completeLocal` | Packages both equal- and mixed-characteristic presentation branches, their commutative square, compatible parameters, flatness, and regular closed fiber in one source-faithful existence theorem. |

The equal- and mixed-characteristic cases form a disjunction because their
coefficient objects are genuinely different: fields in the first branch and
Cohen rings in the second. Variable types are arbitrary finite types, avoiding
a premature enumeration that is irrelevant to the comparison map.

Each branch keeps the three presentation homomorphisms explicit, then installs
the `Algebra P Q` structure from the chosen vertical map only inside a `let`.
That local orientation is needed to state flatness and the closed fiber without
creating a global algebra-instance diamond. The regular parameter families,
maps, and coefficient rings all remain existential Prop content; the theorem
does not define a preferred presentation.

## Exact proof-unit manifest

The declaration
`exists_powerSeries_presentation_of_localHom_completeLocal` in
`ReasLib/RingTheory/Completion/PowerSeriesPresentation.lean` has body exactly
`:= sorry`.
