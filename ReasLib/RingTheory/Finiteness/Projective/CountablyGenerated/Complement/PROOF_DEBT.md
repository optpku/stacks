# Finite-free complement summands

| API | Role | Design reason |
| --- | --- | --- |
| `Module.HasFiniteFreeComplementSummandProperty` | canonical module predicate | The property quantifies over an arbitrary complemented finite-free summand and is independent of the Chapter 15 localization argument. It is a Prop, so no witness or local instance is hidden behind the owner. |
| `Module.free_of_countablyGenerated_of_hasFiniteFreeComplementSummandProperty` | freeness criterion | This is the reusable theorem that consumes only countable generation and the property. Keeping the two hypotheses explicit mirrors the source and avoids registering a noncanonical property as an instance. |

The source chapter now serves as a recall block for these owners; the public names stay in the
`Module` namespace so later projective-module arguments can use the same criterion without a
chapter import.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `Module.HasFiniteFreeComplementSummandProperty` | `ReasLib/RingTheory/Finiteness/Projective/CountablyGenerated/Complement.lean` | concrete Prop definition, no proof placeholder |
| `Module.free_of_countablyGenerated_of_hasFiniteFreeComplementSummandProperty` | `ReasLib/RingTheory/Finiteness/Projective/CountablyGenerated/Complement.lean` | `:= sorry` |
| `free_of_countablyGenerated_of_hasFiniteFreeComplementSummandProperty` | `stacks_project/Chap10/Lemma_10_85_2.lean` | canonical recall, no duplicate declaration |
