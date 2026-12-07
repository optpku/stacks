# Chap17 API Quality Audit

This file records the remaining library-integration boundary for Chapter 17.  It is not a list
of source statements: the reusable owners live in `ReasLib`, and the chapter files are tagged
`#check` facades.

## Current status

- Every file in `stacks_project/Chap17` has an `@[stacks ...]` entry.
- Every ReasLib file imported directly by Chapter 17 contains a local `#check` audit surface.
- ReasLib does not import `stacks_project.Chap17`; dependency flow remains one way.
- The chapter facades contain no proof-local `letI`, local notation, `asIso`, or
  `NatIso.ofComponents` construction.
- The former long root names have been replaced by namespace APIs such as
  `ClosedSubset.SectionsWithSupport`, `TensorPower`, `PrincipalParts.FirstOrder`, and
  `ModulePushforward.ClosedImmersion`.
- Tensor powers with a non-definitional degree-zero representative use the generic
  `CategoryTheory.MonoidalCategory.tensorPowerWithDegreeZero` owner; the ringed-space facade does
  not publish a caret-based pseudo-superscript notation.

## Canonical instance boundary

### Explicit ring homomorphisms

`PrincipalParts.RingHom.algebra` and `PrincipalParts.RingHom.sourceModule` own the algebra and
restricted-module structures selected by an explicit map `σ : R →+* S`.  They are deliberately
not global instances: the endpoint rings do not determine `σ`.  The remaining local scalar-tower
instances in that adapter are documented definitional pins and should not be deleted or registered
globally.

### Closed immersions

`RingedSpace.Hom.ModulePushforward.ClosedImmersion.fullyFaithful` accepts an explicit closed-
embedding witness, while the generic ringed-topos theorem consumes the corresponding proposition
as a typeclass.  Its one local instance is therefore proof-local transport of explicit input, not
a missing canonical instance or a definitional-equality repair.  The named bridge
`RingedSpace.Hom.ClosedImmersion.of_isClosedEmbedding` already owns that transport; making it a
global instance would require turning an explicit geometric witness into ambient search data and
would create a presentation-dependent instance path.  The bundled specialization uses the global
`RingedSpace.IsClosedImmersion` owner.  Reuse grade: **A** for the ringed-topos owner and **B** for
the thin ringed-space specialization.

### Open subspaces

`openSubspaceRingSheafIso` contains a documented definitional-equality pin between the intrinsic
opens-site presentation and `TopCat.of U`.  It constructs non-Prop isomorphism data explicitly.
Do not replace it with a whole-definition `sorry`, and do not globalize the pin unless mathlib
provides a canonical presentation-independent instance.  The former
`letI := Topology.IsOpenEmbedding.functor_isContinuous U.isOpenEmbedding` in
`Algebra/Category/ModuleCat/Sheaf/OpenSubset.lean` was a separate, redundant local reconstruction:
`ReasLib.Topology.Opens.Inclusion` already registers the exact
`TopCat.Opens.Subspace.inclusion_functor_isContinuous` instance, and removing the local `letI`
passes the owner check.  The continuity witness is therefore canonical typeclass data, not a
defeq pin or a forced downstream parameter.  Reuse grade: **A** for the shared continuity and
generic restriction/adjunction owners, **B** for the concrete open-embedding comparison facade.

### Monoidal structure

Ringed-site module categories obtain their monoidal and symmetric structures from the shared
owner.  Theorems no longer request redundant `[MonoidalCategory X.Modules]` parameters.
Object-level APIs prefer `[Closed L]`; a global `MonoidalClosed` assumption is retained only when
arbitrary internal Homs are genuinely used.

## Explicit comparison API

Reusable comparisons expose their forward map, named inverse, two composition laws, literal
`Iso` or `NatIso`, and component/projection lemmas.  In particular this applies to sheafification,
stalk, pullback, principal-parts, naive-cotangent, projection-formula, and closed-support APIs.
Downstream files should use these named maps rather than reconstructing an inverse with `asIso`.

`CategoryTheory.MonoidalClosed.tensorLeftTensorAdjunction` is the functor-level owner behind the
iterated internal-Hom comparison; mate constructions should reuse the adjunction directly rather
than rebuilding it in a local `let`.

## Stacks tags

The main owners for flatness, flat morphisms, tensor powers, relative derivations, coherent and
locally free modules, closed immersions, support, principal parts, and naive cotangent complexes
carry their source tags.  Internal support objects receive a tag only when they implement a
source-facing mathematical construction; implementation-only bridges are checked and axiom-
audited without inventing a Stacks attribution.

## Remaining audit rule

When extending Chapter 17, first add or improve the generic ReasLib owner, then expose the chapter
entry as a tagged `#check`.  A newly observed local instance is actionable only if its type is
canonically determined by ambient objects.  Explicit maps, chosen presentations, and documented
definitional pins must remain explicit or local.

## Macro design rationale

The detailed owner-level rationale is recorded in
[`ModuleCat/Sheaf/RingedSite/API_DESIGN_MEMORY.md`](../../../Algebra/Category/ModuleCat/Sheaf/RingedSite/API_DESIGN_MEMORY.md).
The geometric layer follows the same architecture for a specific reason: a ringed space is a
presentation of the generic ringed-site theory, not a replacement for it.

- `Module/Differentials.lean`, `Module/NaiveCotangent.lean`, and the differential-operator owners
  carry the algebraic and arbitrary-site meaning.  The `RingedSpace/Module` files only transport
  that meaning through the opens site or add genuinely point/open/stalk-dependent statements.
- The annihilator follows the same boundary: `RingedSite/Annihilator.lean` owns the kernel of the
  canonical scalar-action map and its `factors_iff`/`lift`/`hom_ext` interface.  The ringed-space
  `Annihilator.lean` facade is intentionally thin; `sectionToRing`, stalk ideals, and coherence
  remain here because they use opens, germs, or geometric finiteness hypotheses.  This is an A-grade
  owner rather than a source-only wrapper: a later site presentation can reuse the kernel API
  without importing topology or Chapter 17.
- A ringed-space facade may keep short notation such as `Ω(φ)` or `NL[f]` when it makes the source
  readable, but its declaration should be a specialization of a named generic map.  Duplicating
  the construction would create two competing comparison maps and make later coherence proofs
  depend on accidental definitional equality.
- De Rham `d_sq` is exposed at each natural layer because the source and target objects differ at
  each layer.  These are not aliases for a chapter theorem: they are the square-zero laws of the
  corresponding owners, and the chapter entry only checks the specialization.
- Point and open-subspace comparisons keep their geometric hypotheses explicit.  They are not
  candidates for global instances, whereas the canonical module, additive, and monoidal
  structures are inferred.  This distinction is what keeps downstream statements free of
  repeated `letI`/`let` reconstruction.

For review purposes, a statement has good reuse when it can be imported from this folder's owner
without importing `Chap17`, has no irrelevant proof-object parameter, and exposes a named map plus
its identity/composition or specification/uniqueness laws.  A short source-facing declaration is
not automatically better: a longer generic owner with a stable namespace is preferable when it
supports later chapters and multiple geometric presentations.

## Chap17 17.21-17.27 audit (2026-08)

The 17.21-17.27 facades were rechecked against their ReasLib owners.  The power, algebra-sheaf,
internal-Hom, annihilator, Koszul, invertible-module, determinant, and localization entries all
have a direct owner below `Chap17`, with named comparison/specification maps (or an explicit
choice-free `∃!` specification for the determinant descent) and the relevant identity, uniqueness,
or `IsIso` interface.  No chapter-local `letI`, `let`, or wrapper theorem was needed.  The only
new surface in this pass is the generated reassociation companion of the generic Koszul
square-zero law; it is a composition-facing API lemma, not a chapter wrapper.

One apparent generalization in `GradedSections` was deliberately rejected.  For an arbitrary
module sheaf `L`, the nonnegative powers with concatenation are the tensor algebra and are generally
noncommutative (a free rank-two module gives the standard counterexample).  The symmetric braiding
only compares `L ^ m ⊗ L ^ n` with `L ^ n ⊗ L ^ m`; it does not identify the two concatenation
products.  The `[isInvertibleObject L]` assumption on `mul_comm` and the resulting
`GCommMonoid`/`GCommSemiring`/`GCommRing` instances is therefore a mathematical rank-one
condition, not redundant instance plumbing.  The generic tensor-power owner remains reusable for
arbitrary `L`, while the commutative section-ring API correctly starts at the invertible layer.

Reuse score for this boundary is **A** for the arbitrary-site tensor-power owner, **B** for the
opens-site `GradedSections` construction and its invertible twist facade, and **C** only for the
Chapter 17 source checks.  This reflects mathematical ownership rather than the number of lines
in each file.

## Proof-unit manifest: `GradedSections`

The global-function extension promoted in this pass keeps its non-Prop section and map data
explicit.  The deferred obligations below are all Prop-valued compatibility laws or structure
fields; each row is one proof unit for the statement-stage manifest.

| Declaration | Prop proof unit |
|---|---|
| `GradedSections.scalar` | inherited degree-zero scalar compatibility through `one` |
| `GradedSections.scalar_zero` | zero law |
| `GradedSections.scalar_add` | additive law |
| `GradedSections.scalarHom` | additive-map proof fields, supplied by the preceding laws |
| `GradedSections.scalarHom_apply` | coercion/application computation |
| `GradedSections.scalar_one` | unit law |
| `GradedSections.scalar_mul` | multiplicativity in degree zero |
| `GradedSections.scalar_commutes` | centrality of degree-zero global functions |
| `GradedSections.scalar_smul` | compatibility of the two scalar actions |
| `GradedSections.instGAlgebra` | algebra-structure proof fields, supplied by the preceding laws |
| `GradedSections.algebraMap_apply` | degree-zero algebra-map computation |
| `GradedSections.instIsScalarTowerTwisted` | global-function/graded-action scalar-tower law |
| `GradedSections.instSMulCommClassTwisted` | commuting global and graded scalar actions |

The existing `mul_comm`/`GComm*` obligations are not duplicated by this promotion; they remain
owned by the invertible-module graded-section API and retain the rank-one hypothesis documented
above.

## Associated and counterexample aggregate audit (2026-08)

The aggregate `RingedSpace/Module/Associated.lean` now exposes the source-facing owners in the
same order as the reusable construction: the classified point map and `Associated.functor`/`obj`,
the geometric-sections model and adjunction, the base-change comparison, the quasi-coherent lift,
the tensor-presheaf comparison, and the stalk comparison. The aggregate uses the standalone
`StacksCheckRecall` command extension for source-labelled `@[stacks] #check` entries, while the
actual declaration-level annotations remain on the leaf owners (01BI/01BH/01BJ). Named inverses,
naturality equations, `eqToIso` transports, and component lemmas remain untagged
implementation/proof infrastructure; they are still exposed by `#check` for downstream use.

The explicit map `alpha : R →+* Γ(X, O_X)` is part of the owner API rather than an ambient instance:
the coefficient ring and its map into global sections are not determined by `X`. Keeping `alpha`
explicit makes the same functor reusable for identity scalars, base change, and arbitrary chosen
coefficient rings without local `letI` reconstruction. The aggregate is a discovery surface, not
a second owner, so chapter files continue to import the narrow leaf and use a tagged `#check`.

The source correspondence is worth recording precisely: these associated-module declarations are
the owners for Chap17 17.10 (01BI/01BH/01BJ/01BK), while Chap17 17.14 is owned by
`Module/LocallyFree.lean` and Chap17 17.18 by `Module/FiniteFreeRetract` and its duality leaves.
The reuse score is **A** for `Associated.functor`/`obj`, stalk, adjunction, and base-change owners;
**B** for the geometric tensor-presheaf and finite-projective facades; and **C** only for the
chapter compatibility checks. This separation prevents a source label from forcing a
chapter-specific wrapper into the shared namespace.

## Koszul Reassociation Boundary (2026-08)

`SheafOfModules.RingedSite.Koszul.differential_sq` now carries Mathlib's `reassoc` interface,
exposing `differential_sq_assoc` beside the square-zero law. This is deliberately a law-level
addition: a chain computation normally composes the two consecutive differentials with a third
morphism, and requiring every consumer to rewrite through associativity duplicates proof glue.
The owner remains at the arbitrary commutative ringed-site layer; the ringed-space `complex` and
the finite-global-section `complexOfSections` are only specializations.

The split is intentional. `presheafComplex`/`presheafDifferential` are concrete data, while
`differential_sq`, `complex_X`, and `complex_d` are Prop-valued compatibility laws. Keeping the
data explicit avoids hiding a chain complex behind an existential witness; keeping the laws
fine-grained lets later chapters import only the identity they need. The reuse score is **A** for
the ringed-site Koszul owner and **B** for the topological section-family facade; the Chapter 17
file remains a **C**-grade source check. No new global instance or notation is introduced because
the morphism `phi : F ⟶ 𝒪` is genuine input and is not determined by `F` alone.
