# Formal-fiber API

This directory owns reusable formal-fiber infrastructure. Chapter files may recall or specialize
these declarations, but files here must never import `stacks_project.Chap*`.

## Layers

```text
FieldProperty/Basic
  `-- FieldProperty/Laws
        |-- Geometric/Reduced
        |-- Geometric/Normal
        |-- Geometric/Regular
        |-- Serre
        |-- GeometricallySerre
        `-- CohenMacaulay

FieldProperty/Basic
  `-- PRing
        |-- LocalCriterion
        |-- Maximal
        |-- QuasiFinite
        |     `-- EssFiniteType
        |-- Completion
        |-- PairHenselization
        |-- Henselization
        |-- Normal
        `-- GRing bridge (imports only Geometric/Regular)
              |-- GRing/Henselization
              `-- GRing/Maximal

Regular/GRing
  |-- CompleteLocal
  |-- Dedekind
  |-- Field
  `-- EssentialFiniteness
```

- `FieldProperty/Basic.lean` defines only `FieldAlgebraProperty` and has no completion,
  localization, or regular-map dependency. `FieldProperty/Laws.lean` owns five independent
  permanence-law classes. Consumers should request only the laws used by a theorem;
  `FormalFiberLaws` is the convenience bundle for canonical properties. `FieldProperty.lean` is a
  compatibility aggregate.
- `PRing.lean` owns `HoldsOnFormalFibers`, `IsPRing`, and the prime-pair presentation. A fixed
  local ring satisfying `P` on its own formal fibers is not the same statement as that ring being
  a `P`-ring. The former concerns one completion; the latter is stable through every prime
  localization.
- `LocalCriterion.lean`, `Maximal.lean`, and `QuasiFinite.lean` are independent detection and
  transfer leaves. Import the narrowest leaf needed by a consumer.
- `EssFiniteType.lean` assembles the four laws actually needed for essentially finite type
  permanence.
- `PRing/Completion.lean` exposes the formal-fiber theorem for arbitrary adic completions and
  requests only locality and faithfully-flat descent. `PRing/PairHenselization.lean` and
  `PRing/Henselization.lean` expose pair, local, and strict-henselization permanence through the
  intrinsic henselization owners; downstream consumers pass an existing `IsPRing P R` proof and
  do not install temporary instances.
- `Geometric/Reduced.lean`, `Geometric/Normal.lean`, and `Geometric/Regular.lean` are independent
  universe-polymorphic field-algebra leaves. `Geometric.lean` only aggregates them. Together with
  `Serre.lean`, `GeometricallySerre.lean`, and `CohenMacaulay.lean`, their same-universe
  `FormalFiberLaws` instances make all five laws available independently through typeclass
  projection.
- `Normal.lean` exposes ordinary normality as a field-algebra property and gives the normality
  theorem for maximal-ideal completions with normal formal fibers.
- `GRing.lean` bridges the existing `IsGRing` owner to geometric-regular `P`-rings.
- `Regular/GRing/CompleteLocal.lean` and `Regular/GRing/Dedekind.lean` install canonical ring-owned
  instances. `Regular/GRing/EssentialFiniteness.lean` instead exposes explicit cross-universe
  transfer theorems: the algebra base cannot be recovered uniquely from the target ring, so making
  these transfers global instances would introduce ambiguous typeclass search. The old
  `FormalFiber/GRing/{CompleteLocal,Dedekind,EssentialFiniteness}` paths are compatibility imports
  and own no declarations.
- `GRing/Maximal.lean` specializes the generic maximal-local `P`-ring criterion and exposes both
  formal-fiber and G-ring-only formulations, together with their two directions.
- `GRing/Henselization.lean` specializes the generic P-ring permanence theorems. The source ring
  remains an explicit argument because it cannot be recovered uniquely from the henselized target.

The current formal-fiber owners deliberately use one universe for the ambient rings. This matches
the completion and fiber models used here and avoids exposing `ULift` transport as part of the
mathematical API. The underlying `FieldAlgebraProperty` predicate itself supports distinct field
and algebra universes.
