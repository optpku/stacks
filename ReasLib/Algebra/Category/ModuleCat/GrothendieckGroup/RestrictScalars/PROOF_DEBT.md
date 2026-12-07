# Restriction-of-scalars Grothendieck debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `K0.restrictScalars` | `promote` | The quotient-level additive map is useful for every finite algebra map, not only Proposition 10.58.7. |
| `K0.finiteClass_restrictScalars` | `promote` | The concrete restricted-scalar class is shared data and centralizes the canonical module/tower/finite pins. |
| `K0.restrictScalars_relations_le_ker` | `promote` | Named relation proof keeps the concrete quotient lift independent of chapter proof scripts. |
| `K0.restrictScalars_apply_of` | `promote` | Generator evaluation is the stable downstream interface; clients should not unfold `QuotientAddGroup.lift`. |
| `finite`, `finiteOf`, `finiteClass` | `reuse_existing` | The generic property-indexed Grothendieck owner already supplies the carrier and generators. |

## API design reasons

- Restriction of scalars is a map between canonical `K'_0` carriers, so the map is defined by the
  explicit generator lift rather than by an existential choice or a wrapper package.
- `finiteClass_restrictScalars` centralizes the canonical `Module A M`, scalar-tower, and finite
  instances.  The pins remain internal because Mathlib deliberately does not register a universal
  `Module A M` instance for every `A → B`; exposing them at each generator would create instance
  diamonds and force callers to repeat non-mathematical data.
- The module carrier has its own universe parameter, so the owner applies to arbitrary finite
  `B`-modules rather than only to carriers living in the same universe as `B`.
- The API is placed under `CategoryTheory.ModuleCat.K0` with short names, matching the existing
  projective/finite owners and avoiding a chapter-specific long root declaration.

## Deferred obligations

Only relation preservation and generator evaluation are proposition-valued proof debt. The additive
map's computational lift remains explicit.
