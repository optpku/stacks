# Proof Debt: ModuleCat Flatness

The `ModuleCat/Flat` leaf keeps the algebraic `Module.Flat` predicate as its owner.  The two
categorical transport declarations are proposition-valued bridges and carry no hidden data.

## API rationale

This is an A-grade comparison leaf: later stalk, tensor, and exactness developments can import it
without importing a chapter or choosing a second flatness predicate.  `ModuleCat.isFlat_iff_module_flat`
and `isFlat_of_moduleFlat` remain the categorical/algebraic boundary; the new declarations only
transport the existing algebraic property along a concrete categorical isomorphism.  We audited a
possible weakening of the ambient assumption and deliberately rejected it: `ModuleCat` requires a
ring, while Mathlib's `Module.Flat` requires a commutative semiring, so their common owner really
does need `[CommRing R]`.  A genuinely noncommutative or nonunital extension belongs in a separate
`SemimoduleCat`/flatness owner; weakening only this adapter would make its type false or force a
second, incompatible predicate.

The isomorphism is explicit because it is comparison data selected by the caller, not a coherent
ambient structure that typeclass search can infer.  Consequently neither transport declaration is
an instance.  This avoids making a chosen comparison an ambient search side effect and keeps the
usual call site at `ModuleCat.moduleFlat_iff_of_iso e`, with ring and module structures inferred.
The leaf deliberately does not introduce a parallel `IsFlat` class, a wrapper structure, or a
chapter-numbered alias.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ModuleCat/Flat` | `ModuleCat.moduleFlat_of_iso` | Convert a categorical module isomorphism to its underlying linear equivalence and apply `Module.Flat.of_linearEquiv`. |
| `ModuleCat/Flat` | `ModuleCat.moduleFlat_iff_of_iso` | Apply the previous transport theorem in both directions, using the inverse module isomorphism. |

## Presheaf pullback monoidal boundary

`Presheaf/Pullback/Monoidal.lean` has a clean forward owner for the oplax unit and tensor
comparisons (`unitComparison`, `tensorComparison`) and their adjunction-transpose formulas.  The
representable-flatness results are currently installed as global `IsIso` instances with deferred
proofs.  Since `CategoryTheory.inv`, `asIso`, and `Functor.Monoidal.ofOplaxMonoidal` put those
certificates into non-`Prop` inverse and monoidal fields, this is a real data boundary rather than
proof-only debt.  The instances and the derived `unitIso`/`tensorIso`/`pullbackMonoidal` names are
retained only as a compatibility layer during migration; they must not be treated as proof-
independent owners.

The reusable migration entry points are `unitIsoOf`, `tensorIsoOf`, and `pullbackMonoidalOf`, which
take explicit `IsIso` certificates and therefore do not force a deferred inverse through typeclass
search.  The `Iso` conversion itself is owned by `CategoryTheory.IsIso.toIso` in
`CategoryTheory/Iso/Explicit.lean`; this leaf only specializes its endpoints.  The
next safe pass should replace the compatibility instances by theorem-only invertibility results,
then thread explicit certificates (or a concrete bundled monoidal datum) through the sheaf,
ringed-space, associated-module, and affine-tilde wrappers.  No chapter file should import the
compatibility instances as a source of concrete inverse data.

| Owner module | Proof/data unit | Required migration | Reuse grade |
|---|---|---|---|
| `ModuleCat/Presheaf/Pullback/Monoidal` | `pullbackUnitComparison_isIso` | Prove invertibility of the unit comparison without selecting an inverse from a deferred instance. | C until proved |
| `ModuleCat/Presheaf/Pullback/Monoidal` | `pullbackTensorComparison_isIso` | Prove invertibility of every tensor comparison; the generic `Functor.Monoidal.ofOplaxMonoidal` constructor then derives the coherent `Iso` data from these certificates. | C until proved |
| `ModuleCat/Presheaf/Pullback/Monoidal` | `unitIsoOf`, `unitIsoOf_hom`, `tensorIsoOf`, `tensorIsoOf_hom`, `pullbackMonoidalOf` | Explicit-certificate constructors and their forward-map readouts; keep these as the downstream interface once certificates are supplied. | B/A after proof |
| `ModuleCat/Sheaf/RingedSite/Pullback/Monoidal` and geometric wrappers | `presheafCore`, `Construction.compositeMonoidalOf`, `coreMonoidalOf`, `monoidalOf`, `unitIsoOf`, `unitComparisonOf`, `tensorNatIsoOf`, `tensorNatIsoOf_app`, `tensorIsoOf`; ringed-space `presheafCore`, `pullbackCoreMonoidalOf`, `pullbackMonoidalOf`, and `pullback*Of` comparisons | Thread an explicitly supplied presheaf `CoreMonoidal` datum through sheafification and localization. `Construction.presheafCoreMonoidal`, `presheafMonoidal`, `coreMonoidal`, `monoidal`, `unitIso`, and `tensorIso` remain compatibility wrappers over deferred representably-flat certificates. Ringed-space no-argument names are canonical compatibility projections and inherit that certificate debt. | B at the explicit boundary; C for the deferred compatibility certificates |
