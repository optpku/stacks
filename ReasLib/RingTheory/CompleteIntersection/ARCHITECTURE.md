# Complete-Intersection API Architecture

This directory owns reusable complete-intersection mathematics. Chapter files may tag and check
these declarations, but no module here may import `stacks_project.Chap*`.

## Why There Are Several Predicates

"Complete intersection" has several related but nonidentical meanings. They are kept as distinct
owners rather than compressed into one predicate with many ambient assumptions:

| Owner | Mathematical meaning |
|---|---|
| `Ideal.IsGeneratedByRegularSequence` | an ideal-level regular-sequence condition |
| `Algebra.IsCompleteIntersectionOver k S` | an essentially finite type local algebra over a field presented by a regular local algebra |
| `IsCompleteIntersectionCompleteLocalRing R` | a complete Noetherian local ring admitting a regular-local presentation |
| `IsCompleteIntersectionLocalRing R` | a Noetherian local ring whose maximal-ideal completion is a complete intersection |
| `IsLocalCompleteIntersectionRing R` | a Noetherian ring whose prime localizations are complete intersections |
| `RingHom.IsLocalCompleteIntersection f` | a relative ring-map property detected by a finite polynomial presentation with Koszul-regular kernel |

The longer absolute names are deliberate. The words `CompleteLocal`, `Local`, and `Local ... Ring`
identify different carrier levels; shortening all of them to `IsCompleteIntersection` would force
ambiguous namespaces or make important completion/localization steps invisible. Namespace
shortening is used for theorem families, such as `RingHom.CompleteIntersection` and
`RingHom.GoodFactorization`, where the owner is already determined.

## Representation Choices

Properties that should be proof-irrelevant and inferred coherently are classes. Presentations and
factorizations are observable data and therefore structures passed explicitly:

- `RingHom.RegularLocalPresentation A` stores its source ring and surjective presentation map.
  `ofHom`, `spec`, and the regular-sequence-kernel criteria are its construction and consumption
  API.
- `RingHom.GoodFactorization f` stores the intermediate ring and both legs. Its local-hom and
  regular-closed-fiber fields are canonical property instances of an explicit factorization; the
  factorization itself is never inferred. `ofMaps` takes class-shaped conditions as instance
  arguments and keeps surjectivity, flatness, and the factorization equation explicit.
- `Nonempty` is used for existence of a presentation or factorization only where the theorem is
  genuinely existential. Downstream constructions that depend on a particular presentation take
  it as an explicit argument instead of selecting one globally.

This split prevents presentation choices from leaking into the absolute predicates while still
giving proof code access to concrete maps and kernels.

## Layering

```text
Basic
  |-- CompleteLocal
  |     `-- Local
  |           `-- Localization
  |-- OverField
  |     |-- localization/locality/field-extension leaves
  |     `-- Comparison to local-ring predicates
  `-- Local/GoodFactorization
        |-- Local/Completion
        |-- Local/CompletionTor
        `-- local flat/Tor criteria

Local/RingHom
  |-- localization and base-change laws
  |-- completed-local criteria
  `-- relative-global and syntomic bridges
```

`Basic.lean` owns regular-sequence ideals and kernels. Complete-local and local-ring definitions
build upward from this presentation layer. The relative `RingHom.IsLocalCompleteIntersection`
owner is map-first and uses the algebra structure canonically induced by the map, so consumers do
not install an auxiliary `Algebra` instance. Fiber APIs likewise use `RingHom.Fiber` rather than a
locally rebuilt residue-field algebra.

The complete-local, local, and primewise-local classes form a one-way abstraction chain:

```text
regular-local presentation
  -> complete local ring
  -> completion of a local ring
  -> all prime localizations of a ring
```

Theorems crossing that chain are named constructors or `_iff` criteria. They are not redundant
aliases of the class fields; each exposes a useful change of mathematical viewpoint.

## Instance Policy

An instance is installed only when its target is determined by the visible mathematical object.
For example, a complete-intersection local ring canonically supplies its Noetherian and local-ring
structures, and a fixed good factorization supplies local-hom facts for its legs. In contrast:

- `Algebra.IsCompleteIntersectionOver k S -> IsLocalRing S` remains a named theorem because the
  result does not determine the ground field `k`.
- The regular-local constructor for `Algebra.IsCompleteIntersectionOver` remains named because
  essential finite type is also derived from the complete-intersection class; registering the
  converse would create a typeclass cycle.
- A target local-ring structure derived from a presentation or factorization remains a named
  theorem because the result does not determine which presentation supplied it.

This policy avoids local `letI` blocks and global search ambiguity without turning noncanonical
presentation data into typeclass state.

## Stable API Shape

Every foundational predicate should have the smallest useful companion family:

- a constructor from its mathematical criterion;
- a projection or `presentation` theorem;
- a complete `_iff`/`spec` theorem when several conditions define it;
- invariance under the relevant equivalences;
- localization, completion, flat, base-change, and composition leaves only where mathematically
  available.

Source-facing conjunctions are split into direction lemmas when those directions are independently
reusable. The tagged equivalence remains the compact textbook statement. Proof debt may remain in
these Prop-valued theorems, but the presentation/factorization structures and maps themselves must
be concrete and must not depend on `sorryAx` for non-Prop content.

## Import Guidance

Import the narrowest owner used by a downstream file:

| Need | Import |
|---|---|
| regular-sequence ideals/kernels and complete intersections over a field | `ReasLib.RingTheory.CompleteIntersection.Basic` |
| regular-local presentations and complete local rings | `ReasLib.RingTheory.CompleteIntersection.CompleteLocal` |
| complete-intersection local rings and primewise local CI rings | `ReasLib.RingTheory.CompleteIntersection.Local` |
| relative local-complete-intersection ring maps | `ReasLib.RingTheory.CompleteIntersection.Local.RingHom` |
| good factorizations | `ReasLib.RingTheory.CompleteIntersection.Local.GoodFactorization` |
| completion-map criterion | `ReasLib.RingTheory.CompleteIntersection.Local.Completion` |
| flat local source/fiber criterion | `ReasLib.RingTheory.CompleteIntersection.Local.Flat` |
| completed-local or Tor criteria | `ReasLib.RingTheory.CompleteIntersection.Local.AtPrime`, `.CompletionTor`, or `.TorDimension` |
| global/local complete intersections over a field | `ReasLib.RingTheory.CompleteIntersection.OverField` |

Aggregate modules are convenience imports, not declaration owners. Chapter 23 files should
normally be tagged `#check` facades over these leaves.
