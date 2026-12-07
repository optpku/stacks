# Chap17 API design memory: reusable module-sheaf infrastructure

This note records the design decisions behind the reusable owners used by Chapter 17.  It is
intentionally a rationale document rather than a proof manifest: the Lean files remain the
source of truth for declarations and tags.

## Layer map

The intended dependency direction is:

```text
linear/algebraic owner
  -> presheaf owner (topology-free sections)
    -> arbitrary ringed-site owner
      -> ringed-space specialization
        -> Chap17 tagged #check facade
```

The direction matters for more than file organization.  Differential operators, scalar-change
maps, and universal derivations occur on arbitrary sites and in later chapters.  They therefore
belong below `RingedSpace`; a Chapter 17 import must never be required to use them.  Conversely,
point, open-subspace, and stalk assertions genuinely use the topology of a ringed space and stay
in the specialization layer.  The source file then records the Stacks label without becoming the
owner of the mathematics.

The presheaf layer is kept separate because sectionwise scalar extension and section localization
are meaningful before a sheaf condition is imposed.  The sheaf/ringed-site layer adds restriction,
sheafification, and inverse-image coherence only where those hypotheses are needed.  This keeps
imports narrow and lets a later consumer reuse the section API without importing topology.

## Decisions made in the current Chap17 pass

| Owner | Public surface | Action | Reuse grade | Why this is the right boundary |
|---|---|---|---|---|
| `Algebra/Module/DifferentialOperator/Basic.lean` | `differentialOperatorsOrderLE.bimap` and its identity/composition laws | promote | A | An order-bounded operator is a property of a raw `R`-linear map.  Source precomposition is contravariant and target postcomposition is covariant, so the two-sided action is useful independently of `ModuleCat` and ringed spaces. |
| `Algebra/Category/ModuleCat/DifferentialOperator.lean` | `DifferentialOperators.precompose`, `sourceFunctor`, `moduleBifunctor`, and the bundled laws | promote | B | This is a categorical adapter over the algebraic owner.  It gives Chapter 17 short names and functorial objects without duplicating the order predicate.  The adapter is intentionally not the root definition. |
| `Sheaf/RingedSite/Differentials/BaseChange.lean` | `idSquare`, `map_id`, `map_comp_coherent` | promote | A | A square is the actual input to a relative-differential map.  The identity square is reusable data, and the composition theorem must mention the restriction comparison explicitly; otherwise a definally equal special case hides the coherence needed by other sites.  The older `map_comp` remains as a compatibility theorem. |
| `Sheaf/RingedSite/Differentials/InverseImage.lean` | `comparison`, `comparison_spec`, `eq_comparison`, `comparisonInv`, and `comparison_isIso` | promote | A | The universal property, not an arbitrary chosen morphism, is the mathematical meaning of the inverse-image comparison.  The specification and uniqueness theorem make that meaning available to downstream proofs; the inverse and `IsIso` registration are separate consumers of the same concrete map. |
| `Sheaf/RingedSite/SectionLocalization.lean` and `Presheaf/SectionLocalization.lean` | `hom_ext`, `extensionHom`, and `extensionInv` | promote | A | Localized maps are determined by their composite with the unit.  A named extensionality theorem prevents every consumer from rebuilding the same elementwise argument and makes the two-sided extension API usable at both presheaf and sheaf levels. |
| `AlgebraicGeometry/RingedSite/Module/NaiveCotangent/Functoriality.lean` | `idSquare`, `map_id`, `map_comp` | promote | A | The identity law does not depend on a proof object for commutativity: `idSquare α` is canonical data.  Removing the old forced `sq` argument makes the public statement reflect the mathematics and lets later composition APIs use the same square vocabulary. |
| `Algebra/Category/ModuleCat/Sheaf/RingedSite/Annihilator.lean` | `Annihilator.{action,subobject,sheaf,ι,factors_iff,lift,hom_ext,mapIso}` | promote | A | The annihilator is intrinsically the kernel of the scalar-action map on any commutative ringed site.  The kernel universal property and invariance under module isomorphism are useful before choosing points or opens, so the generic owner exposes the concrete action, factorization, lift, extensionality, and transport API; the ringed-space layer keeps only section/stalk bridges. |
| `Algebra/Category/ModuleCat/Sheaf/Subobject.lean` | `Subobject.{sections,sectionsIso,inclusionApp_injective,sectionsIso_hom_coe}` | promote | A | Section images are topology-independent data attached to any module-sheaf subobject.  The named injectivity fact is a canonical Prop API consumed by `sectionsIso`, avoiding an ambient or local instance guess at each component; `sectionsIso_hom_coe` is the stable object-level readout used by ideal and geometric specializations. |
| `Algebra/Category/ModuleCat/Sheaf/GeneratedSubobject.lean` | `generatedBySections_le_iff` | promote | A | This is the subobject analogue of `Submodule.span_le`: the order criterion is the rewrite form downstream proofs actually consume.  It keeps the smallness assumptions only on the concrete infimum owner and leaves containment itself assumption-free. |
| `AlgebraicGeometry/RingedSpace/Module/DeRham.lean` | `complex_X`, `complex_d`, `d_sq` | keep as facade | B | The complex is topological only at this specialization.  The generic presheaf and ringed-site owners carry the reusable construction; the ringed-space names retain the human-facing notation and expose the exact specialization required by Chapter 17. |

The grade is deliberately about downstream use, not line count:

- **A**: a later development can import the owner directly, with no Chapter 17 dependency, and
  use the operation/specification without unpacking a source-specific wrapper;
- **B**: the declaration is a thin, mathematically meaningful specialization or categorical
  adapter over an A-level owner;
- **C**: the declaration is source prose, a one-off example, or bookkeeping and should remain in
  the chapter facade.

## Data, laws, and universal properties

Concrete maps and objects are defined explicitly.  Naturality, associativity, square-commutativity,
and `IsIso` fields are Prop-valued obligations and may remain proof debt in the statement stage.
This split is why `comparison` and `comparisonInv` are named data, while
`comparison_spec`, `eq_comparison`, and the two inverse laws are separate theorems.  It prevents a
public `Classical.choice` or an opaque `Nonempty` package from becoming the only way to consume a
comparison.

When a construction has a universal property, expose the three-part interface:

1. the canonical producer (`comparison`, `map`, or `extensionHom`);
2. a specification theorem describing the producer;
3. an equality/uniqueness theorem for every competing term satisfying that specification.

This is more reusable than a single existence statement and gives later proofs a stable rewrite
point.  It also makes a poor API visible: if the uniqueness statement needs repeated casts or
local scalar instances, the owner is still at the wrong layer.

## Parameters and instances

Canonical ambient structures (module actions, additive structure, fixed-ring monoidal structure,
and the standard sheaf instances) are inferred.  A map-indexed scalar action is different: the
endpoints do not determine the ring map, so the map remains an explicit parameter and its scalar
adapter is kept at the algebraic boundary.  This is the reason the principal-parts and restricted
differential-operator APIs do not install global map-dependent instances.

The independent module universe is intentional.  It prevents an accidental equality between the
universe of ring-valued sheaves and the universe of module-valued sheaves, and it lets the same
owner serve small and large downstream categories.  A local `letI` is justified only when it pins
a genuine definitional presentation (for example a restricted-scalar carrier); reconstructing an
already inferable canonical instance is an owner-design bug.

There is one deliberate universe boundary in the current internal-Hom owner: its canonical
`MonoidalClosed` instance normalizes the coefficient universe to `max u v`.  The annihilator uses
that owner rather than adding a second, partially generalized instance.  Supporting a genuinely
independent coefficient universe would therefore require a coordinated `InternalHom` refactor;
changing only the kernel facade makes typeclass search fail and gives downstream users a less
reusable API.  The limitation is recorded here so a future generalization changes the owner and
all its comparisons together.

The same rule applies to notation and names.  Stable notation is opened from the mathematical
owner, while chapter files only open scopes and check the owner.  Long names are shortened by
namespace (`RelativeDifferentials.map_comp_coherent`, not a chapter-numbered declaration), and
new names should normally have at most two or three conceptual namespace segments visible at a
call site.

## Source-facing contract

After promotion, a Chap17 file should contain the source label, a direct import of the owner, and a
tagged `#check` of the owner declaration.  It should not recreate the object, install a local
instance, or prove a wrapper theorem solely to preserve the textbook name.  A specialization is
kept only when it adds real topological or presentation semantics.  This makes the amount of
reuse auditable: the closer the file is to check-only, the more directly the statement reuses the
shared library.

For future changes, review a candidate declaration in this order:

1. search for an existing Mathlib/ReasLib notion and verify its type with a small `#check`;
2. identify the lowest mathematical owner independent of the chapter;
3. separate concrete data from Prop-valued laws;
4. remove forced proof parameters and redundant instance arguments;
5. add the producer/specification/uniqueness or identity/composition API that downstream use
   actually needs;
6. keep the chapter entry as a thin tagged facade and run serial lightweight checks.

The owner is considered complete only when a downstream file can import the leaf directly and use
its named maps, laws, and instances without reverse-importing a chapter or rebuilding local
infrastructure.

## Leaf imports and Prop bridges

The generic annihilator is deliberately a leaf import rather than another declaration in the
`Sheaf.RingedSite` aggregation file.  Its concrete action map needs the ringed-site tensor-unit
comparison, while the aggregation file is itself a low-level provider for that comparison.  Keeping
the dependency at the leaf avoids an import cycle and makes the true cost of the kernel API visible
to downstream consumers.  A caller that needs only module categories or restriction of scalars
should not pay for internal-Hom and kernel infrastructure.

`Subobject.inclusionApp_injective` is a named proposition rather than a synthesized `Mono` instance
at every component.  The inclusion is canonical, but its component presentation depends on the
chosen sheaf-of-modules model; manufacturing a local instance in `sectionsIso` would make that
presentation an ambient search side effect.  Naming the fact gives later section, stalk, and ideal
owners a stable rewrite/argument and leaves instance search responsible only for genuinely
canonical structures.

## Proof-unit manifest for this pass

The following entries are the remaining statement-stage obligations.  The definitions in the
first column are concrete data owners; their inherited `sorryAx` (where present) comes only from
Prop-valued comparison fields in the canonical tensor-unit/internal-Hom owners.  They are not
replacements for the law units in the second column.

| Owner | Concrete data | Prop-valued proof units |
|---|---|---|
| `Sheaf.RingedSite.Annihilator` | `action`, `subobject`, `sheaf`, `ι`, `lift`, `mapIso` | `ι_comp_action`, `factors_iff`, `lift_ι`, `hom_ext`, `subobject_eq_of_iso`, `mapIso_hom_ι`, `mapIso_inv_ι`, `mapIso_refl`, `mapIso_trans` |
| `Sheaf.Subobject` | `sections`, `sectionsIso` | `inclusionApp_injective`, `sectionsIso_hom_apply`, `sectionsIso_hom_coe` |
| `Sheaf.GeneratedSubobject` | `generatedBySections` | `generatedBySections_le_iff` |
| `RingedSpace.Module.Annihilator` | transparent facade abbreviations | `ι_comp_action`, `factors_iff`, `lift_ι`, `hom_ext`, `mapIso_hom_ι`, `mapIso_inv_ι`, `mapIso_refl`, `mapIso_trans`, `sectionToRing_smul_eq_zero` |

`IsFinitePresentation.of_iso` and `IsFinitePresentation.iff_of_iso` are the corresponding
property-transport units for finite-presentation comparisons.  They intentionally do not expose
the chosen `QuasicoherentData`; the global and `over`-site weak-sheafification assumptions in
their signatures come from Mathlib's `Presentation.ofIsIso` representation.  Reuse grade: **A**
for the generic sheaf owner, **B** for ringed-space specializations, and **C** for the chapter
recall.  No competing closed-under-isomorphism instance is added.

The chapter files contain only tagged checks of these owners, so no chapter-local proof unit is
created by the integration.  When a law is proved, update this table and retain the direct
`#print axioms` audit until the inherited comparison debt has also been discharged.
