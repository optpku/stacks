# Regular-local normality proof debt

`IsRegularLocalRing.isNormalRing` is a proposition-valued owner declaration and
therefore uses `:= sorry` during the STATEMENT stage.  No ring, localization,
or representative data is hidden behind the placeholder.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `IsRegularLocalRing.isNormalRing` | 5/5 | The namespace records the actual local hypothesis and distinguishes this stalk-level bridge from the global `IsRegularRing.isNormalRing` theorem. `[CommRing R]` is the only ambient typeclass; locality, Noetherianity, and regularity are already carried by `[IsRegularLocalRing R]`. |

The declaration is a companion to the source-facing scheme theorem in
`stacks_project/Chap28/Lemma_28_9_4.lean`, not a replacement for the global
regular-ring owner.  The consumer uses the canonical local predicate directly,
so no compatibility alias or proof-local instance beyond the source's existing
`letI` is exposed.

The leaf imports `Normal.Ring` only for the target predicate `IsNormalRing`; it
does not import the broader local-normality subtree.  This keeps the local
specialization independent of chapter files and avoids making the global
`IsRegularRing` bridge an accidental dependency of the stalk API.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
| --- | --- | --- | --- |
| `ReasLib/RingTheory/Normal/RegularLocal.lean` | `IsRegularLocalRing.isNormalRing` | `:= sorry` | pending |
