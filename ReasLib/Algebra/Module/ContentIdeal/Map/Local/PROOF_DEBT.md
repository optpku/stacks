# Local transport of content ideals: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `IsContentIdeal.map_of_injective_mod_maximalIdeal` | 5/5 | This is the exact local closed-fiber criterion: a map of flat modules preserves content when reduction modulo the canonical maximal ideal is injective. | `:= sorry` |

No `[Module.Finite A M]` assumption is present.  Finite generation of the
content ideal is supplied internally by `hI.fg`, which is enough for the
Nakayama step; imposing finiteness on the whole source module would be an
implementation artifact.  Both module universes are independent.  The
maximal-ideal quotient map and its injectivity are explicit because they depend
on the selected map `f`.

The general owner remains `IsContentIdeal.map_of_universallyInjective`; this
local theorem is retained because upgrading one closed-fiber injection to the
needed idealwise reflection uses the local and flat hypotheses in a substantial
way.

## Exact proof-unit manifest

`IsContentIdeal.map_of_injective_mod_maximalIdeal` is declared in
`ReasLib/Algebra/Module/ContentIdeal/Map/Local.lean` with body exactly
`:= sorry`.

The historical proof factored through a criterion requiring
`Module.Finite A M`; that strengthened the source statement incorrectly.  The
current no-finiteness theorem is therefore genuine new proof debt, not a
verbatim proof migration.
