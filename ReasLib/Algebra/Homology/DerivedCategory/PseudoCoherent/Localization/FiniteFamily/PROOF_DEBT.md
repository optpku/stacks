# Finite principal-open pseudo-coherence: API design and proof debt

## API design

The canonical core is the set-indexed API in
`ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Localization`.  This leaf owns the
finite-family presentation used by the source and by callers with explicit generators of the unit
ideal.  It introduces no selected cover, localization, model, or comparison map.

| Owner API | Design reason |
|---|---|
| `IsMPseudoCoherent.of_localizationAway_unitIdeal` | Accepts the finite indexed family used by applications and descends one fixed cutoff from its principal localizations. |
| `IsMPseudoCoherent.iff_localizationAway_unitIdeal` | Combines finite-family descent with scalar-extension preservation into a two-way cover criterion. |
| `IsPseudoCoherent.of_localizationAway_unitIdeal` | Gives the all-cutoff descent theorem without requiring callers to repeat integer quantification. |
| `IsPseudoCoherent.iff_localizationAway_unitIdeal` | Supplies the corresponding two-way pseudo-coherence criterion. |

The family and unit-ideal equality are explicit because they are chosen cover data; `[Finite i]`
is ambient structure enabling the finite descent argument. No `Fintype` enumeration is exposed.

## Exact proof-unit manifest

All four declarations below are proposition-valued and have bodies exactly `:= sorry`.

| Declaration | Required mathematical content |
| --- | --- |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.of_localizationAway_unitIdeal` | Apply the set-indexed descent theorem to `Set.range f` and transport each range element to a chosen preimage index. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.iff_localizationAway_unitIdeal` | Combine finite-family descent with preservation under derived extension of scalars. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.of_localizationAway_unitIdeal` | Apply the set-indexed pseudo-coherent descent theorem to `Set.range f`. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.iff_localizationAway_unitIdeal` | Combine finite-family descent with preservation under derived extension of scalars. |

The existential preimage used while proving descent is proof-local evidence for membership in
`Set.range f`; no public datum depends on that choice.
