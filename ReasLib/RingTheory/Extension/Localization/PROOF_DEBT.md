# Target localization of algebra extensions: API design and proof debt

| Declaration | Classification | Design reason |
| --- | --- | --- |
| `Algebra.Extension.TargetLocalization.hom` | `promote` | The extension morphism is canonical data derived from Mathlib's `Extension.localization`; it is useful independently of universal thickenings. |
| `Algebra.Extension.TargetLocalization.ker_eq_map` | `promote` | Kernel transport is the reusable algebraic input for square-zero, cotangent, and exactness consumers. |
| `Algebra.Extension.TargetLocalization.cotangentMap` | `promote` | The induced cotangent map is named data, so consumers need not reconstruct an `Extension.Hom` inline. |
| `Algebra.Extension.TargetLocalization.cotangentMap_isLocalizedModule` | `promote` | The module-localization universal property is the canonical reusable statement behind all localized conormal-module comparisons. |

## Local-instance audit

The public statements contain no local instances.  The proof of
`cotangentMap_isLocalizedModule` uses local algebra, scalar-tower, and
`IsLocalizedModule` instances to align Mathlib's canonical localization of
`P.Ring` with the given target localization `S'`.  These are proof-local
definitional pins, not additional mathematical choices, and none escape into
the API.

## Concrete-data audit

`hom` is built from canonical algebra maps and `IsLocalization.map_comp`.
`cotangentMap` is `Extension.Cotangent.map hom`. Neither declaration depends on
`sorryAx`.

## Exact proof-unit manifest

There are no `sorry` proof units in
`ReasLib/RingTheory/Extension/Localization.lean`.  In particular,
`ker_eq_map` is proved with `IsLocalization.ker_map`, and
`cotangentMap_isLocalizedModule` is proved through the canonical localized
kernel and cotangent quotient presentations.
