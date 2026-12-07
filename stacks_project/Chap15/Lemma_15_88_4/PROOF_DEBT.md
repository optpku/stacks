# API Rationale: Lemma 15.88.4

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.cohomologyShortExact` | Canonical sequential-system specialization producing the Milnor cohomology sequence. |
| `CategoryTheory.DerivedLimit.R1` | Named first-derived-limit object forming the left term. |
| `CategoryTheory.IsDerivedLimit.cohomologyShortExact` | Witness-oriented generic theorem underlying the canonical specialization. |
| `CategoryTheory.DerivedLimit.Stage.tower` | Concrete cohomology tower used by both terms. |

`HasDerivedCategory.standard` is pinned locally only to make the chapter's explicit universe/model
type definitionally equal to the standard construction.  It is documented, noncanonical syntax
glue and is deliberately not exported as an instance.
