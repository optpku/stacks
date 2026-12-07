# Proof Debt: Cyclic Filtrations

## API rationale

| API | Design reason |
| --- | --- |
| `Submodule.IsQuotientEquivQuotient` | A cyclic step is a relation between two existing submodules, not a new data package.  The relation records the inclusion and existence of a quotient presentation while keeping the ideal and equivalence proof-local; consumers that only traverse a filtration do not need to choose either witness. |
| `Submodule.isQuotientEquivQuotient_sup_span` | Adjoining one element is the reusable primitive behind finite cyclic filtrations.  It is stated for an arbitrary submodule and element so later induction arguments do not depend on a selected generating list. |
| `Module.CyclicFiltration` | This is an `abbrev` of `RelSeries`, preserving the canonical `head`, `last`, `snoc`, and induction API.  A wrapper structure would duplicate that traversal interface and introduce casts at every stage. |
| `Module.CyclicFiltration.successiveQuotient` | The dependent index `i : Fin s.length` exactly identifies a genuine adjacent pair.  Exposing the quotient as an abbreviation keeps standard `Submodule.Quotient` operations available without another carrier owner. |
| `Module.exists_finite_cyclic_filtration` | Finiteness supplies existence of a filtration from `⊥` to `⊤`; the API deliberately returns an existential instead of selecting a global filtration by classical choice.  Downstream proofs may eliminate the witness locally while the library owns no noncanonical data. |

## Proof units

| Proof unit | Required mathematical content |
| --- | --- |
| `Submodule.isQuotientEquivQuotient_sup_span` | Identify the quotient after adjoining one generator with the cyclic span of its quotient class, then with a quotient by the annihilator ideal. |
| `Module.exists_finite_cyclic_filtration` | Choose a finite generating family and iterate the one-generator step from `⊥` to `⊤`. |

The relation and filtration are Prop-valued predicates/abbreviations; no
concrete witness is hidden behind an existence-valued data definition.

The exact statement-stage proof units are
`Submodule.isQuotientEquivQuotient_sup_span` and
`Module.exists_finite_cyclic_filtration` in
`ReasLib/Algebra/Module/CyclicFiltration.lean`.
