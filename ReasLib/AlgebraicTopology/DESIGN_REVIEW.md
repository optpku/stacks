# Chap14 Shared Library - Design Quality Evaluation

## Review Standard

A source statement is not well integrated merely because it mentions an existing declaration.
Review each entry against the following levels, in order.

| Level | Criterion | Expected source facade |
|---|---|---|
| 0 | The source mathematics is missing, weakened, or represented only by an unrelated recall. | Reject and restore the exact objects, hypotheses, directions, and clauses. |
| 1 | The source is restated as a chapter-local declaration or wrapper. | Move the mathematical owner to ReasLib and retain only a tagged bridge. |
| 2 | A shared declaration exists, but it is over-specialized, monolithic, or exposes implementation choices. | Generalize the owner and split out computation, naturality, and extensionality lemmas. |
| 3 | The statement uses a canonical ReasLib/Mathlib owner with explicit source-facing specialization. | Accept, while checking symmetric API, inferred instances, and import locality. |
| 4 | The owner is useful independently of Chap14, has minimal hypotheses, concrete data, fine-grained specs, and direct leaf imports. | Preferred endpoint. |

The score is capped at level 1 when ReasLib imports a chapter file, at level 2 when downstream use
requires unfolding a data construction, and at level 2 when a canonical typeclass fact must be
reinstalled locally.

## Current Architecture

The earlier critical issues have been resolved:

- The duplicate transported cotensor was removed. The owner is
  `CosimplicialObject.Cotensor`, with the exact fixed-object assumption `HasCotensor U V`.
- The endpoint simplex datum is owned only by `SSet.deltaOne.endpoint`; cosimplicial homotopy
  structures use it directly rather than maintaining a source-specific alias. They retain separate
  zero- and one-endpoint laws because those laws identify the same family with different maps `a`
  and `b`; replacing them by a dependent conditional field would make the public API less usable.
- Product-free cosimplicial homotopy is separated as `DeltaOneHomotopy`; comparison with the
  cotensor presentation requires a cotensor only at the comparison boundary.
- The canonical arbitrary-category cosimplicial relation is owned by
  `CosimplicialObject.homotopyRel`. `CosimplicialObject.Homotopy` remains the finite-product/cotensor source
  presentation. This keeps `HomotopyEquiv` and quotient consumers assumption-minimal without
  breaking 019W callers.
- Simplicial cylinder homotopies are owned by `SimplicialObject.copower.deltaOne.Homotopy` and
  are equivalent to Mathlib's combinatorial `SimplicialObject.Homotopy`.
- Simplicial and cosimplicial homotopy APIs distinguish concrete homotopy data, one directed
  step, and the generated equivalence relation. Structured homotopy equivalences can be
  transported by a functor or evaluated objectwise without exposing evaluation-composition
  implementation terms.
- Matching families and one-step extensions are owned by
  `SimplicialObject.Truncated.matching`. The primary source-facing object is the explicit
  `matching.FaceFamily`; matching cones are an equivalent categorical presentation, not a
  tautological alias for them.
- Explicit `Functor.RepresentableBy` data owns maps between representing objects. Chosen
  `IsRepresentable` instances are convenience specializations and are not required by the core
  internal-Hom comparison API.
- Maps between two individual pointwise left-Kan-extension colimits are owned by
  `Functor.LeftKanExtension.colimitMap`; the stronger chosen-LKE comparison is a bridge, not the
  primitive construction.
- Positive iterates of an endofunctor point reuse `Endofunctor.iterate.unfold` as their concrete
  data owner. `IteratedEndofunctor.point` contributes only the bundled natural transformation and
  zero, successor, naturality, and application formulas; it does not maintain a second recursive
  implementation of the same map.
- For fully faithful indexing functors, `Functor.LeftKanExtension.unitIso` and
  `Functor.RightKanExtension.counitIso` package the chosen singular pointwise extension maps as
  isomorphisms. Their inverse data comes from Mathlib's pointwise universal property and is clean
  of `sorryAx`; downstream objects do not install a local `IsIso` instance. At the truncation
  adjunction boundary, `skAdj.unitInvApp` and `skAdj.unitInv` expose this inverse component-first,
  with named naturality and both inverse laws. `skAdj.unitIso` takes its forward map directly from
  `inclusion.op.lanAdjunction`, so it needs no coskeleton; the right Kan extension first enters the
  actual skeleton-to-coskeleton comparison.
- Degreewise skeleton and coskeleton coordinates are symmetric thin specializations under
  `SimplicialObject.Truncated.skeleton.degree` and
  `SimplicialObject.Truncated.coskeleton.degree`. Their local
  comparison maps require only endpoint (co)limits; chosen pointwise Kan extensions enter only
  where the resulting degree is identified with the actual skeleton or coskeleton.
- Kan extensions between two truncation levels transfer through the named indexing-category
  equivalences `incl.costructuredArrowEquiv` and `incl.structuredArrowEquiv`. The transfer
  instances require only the corresponding fixed-functor pointwise Kan extension along the full
  inclusion, rather than category-wide finite (co)limits. Their plural companions register this
  transfer once for the whole functor family; downstream right/left Kan-extension functors then
  infer ordinary existence from pointwise existence without an extra `Between` binder.
- The raw reflected lower-face Dold--Kan convention is owned by `DoldKan.N.lowerFace`, an
  equivalence obtained by reflection before Mathlib normalization. The Stacks chain convention is
  a distinct owner, `normalizedMooreComplex.lowerFace` in `LowerFace/Signed.lean`, whose
  differential is `(-1)^n d_n`; `LowerFace/Decomposition.lean` adds the source normalized--degenerate
  split and its fine-grained coordinate API. Raw and signed owners are compared by a named gauge
  isomorphism rather than by identifying their differentials definitionally.
- Chosen `SimplicialObject.Splitting` data is separate from `Splitting.IsMonic` and the
existence-only `SimplicialObject.IsSplit` property. For simplicial sets, `inclusion_range` and
  `subobject_eq` express uniqueness at the mathematically correct degreewise-subobject level.
- Canonical coskeleton, finiteness, and pointwise-limit instances live in shared owner modules;
  Chap14 contains no actual `local instance`, `private instance`, `letI`, or `haveI` declarations.
- Every map in an abelian skeleton sequence has the canonical
  `Skeleton.sequence.map_mono` instance, derived conceptually from the generic
  `Functor.OfSequence.map_mem` closure theorem; downstream code no longer reinstalls transition
  monomorphisms as local facts.
- Skeleton/generated comparison is physically layered. `Skeleton.counit.subobjectIso` needs only
  a monomorphic counit, `Skeleton.generated.comparison` consumes an explicit subobject equality,
  `Skeleton.Generated.Abelian` proves the canonical image equality, and `GeneratedIso` installs
  only the Abelian `counit.mono` instance. Generic comparison users therefore do not import an
  Abelian functor category.
- The concentrated skeleton-to-coskeleton comparison exposes both
  `concentrated.comparison.degree.mono` and the functor-category instance
  `concentrated.comparison.mono`. The summand/projection maps, degreewise biproduct coordinates,
  and their structure-map formulas require only the singular pointwise extension of
  `concentrated B k`; the natural coefficient-functor and matrix layers now expose the exact
  constant-family `HasBiproduct` Pi-instances they consume, while finite coproduct/product
  hypotheses remain an automatic specialization through the epic/monic index instances. Both
  coefficient models target `Limits.biproduct.diagonal`, and their forward/inverse coordinate
  formulas are symmetric. This removes two duplicated functors and their coordinate natural
  transformations without introducing a wrapper class, local instance, or source-specific alias.
- Constant families now have a symmetric three-owner API at their actual universal-property
  level: `Limits.Sigma.diagonal`, `Limits.Pi.diagonal`, and `Limits.biproduct.diagonal`. Each asks
  only for the corresponding objectwise Pi-instance and owns its componentwise map plus natural
  coordinate transformations. In particular, the Eilenberg--MacLane summand decomposition keeps
  its canonical coproduct model and targets `Limits.Sigma.diagonal` directly; it does not acquire
  preadditivity, a source-specific biproduct instance, or a duplicate coefficient functor merely
  to share notation with the concentrated-object comparison.
- Positive coskeletons commute with any functor preserving finite connected limits through
  `Truncated.coskeleton.comp`; the slice-forgetful comparison is now only a specialization, not
  the owner of the preservation theorem.
- Maps into an `n`-coskeletal target are classified by maps between `n`-truncations through
  `IsCoskeletal.truncation.homEquiv`. Thin nerves, standard simplices, and Cech nerves install
  canonical coskeletality facts and reuse this single mapping API.
- Coskeletality monotonicity is objectwise: `IsCoskeletal.ofLE` asks only for the singular
  pointwise coskeleton of `((truncation n).obj X)`. It does not require pointwise coskeletons for
  every truncated object at either endpoint. The generic proof boundary is the symmetric
  `RightExtension.precomp₂` pasting/cancellation API; ordinary family assumptions reappear only
  when a statement explicitly names `coskAdj n` or `coskAdj m`.
- A single-simplex extension has two deliberately distinct views. `singleSimplex.Degreewise`
  records the exact low-degree equality, one-new-simplex, and high-degree degeneracy hypotheses
  of 018R; its named bridges derive a nondegenerate `Subcomplex.N`, the boundary condition, the
  join equality, and finally `singleSimplex.Attachment`. The latter remains the canonical owner
  for maps and pushouts. Thus the source theorem no longer assumes the join equality it is meant
  to derive. `singleSimplex.Filtration` stores an explicit `Attachment` at every adjacent pair;
  `singleton`, `cons`, and the stage-monotonicity API make that data directly usable, while
  `toRelSeries` deliberately forgets witnesses only when a proposition-valued relation is wanted.
  Missing-simplex restriction and `N.adjoinEmbedding` live below the attachment layer. Minimal
  dimension, strict `Nat.card` decrease, and filtration existence live separately in
  `Filtration/Finite`, so ordinary filtration users do not import finite-cardinality machinery or
  rebuild `Fintype.ofFinite` locally. The chapter facade retains the source nonemptiness
  assumptions explicitly.
- The finite indexing instances are backed by public data owners
  `SimplexCategory.Truncated.objEquiv`, `matchingIndex.objEquiv`, and
  `inclusion.costructuredArrow.objEquiv`; enumeration is no longer hidden in proof-local `let`s.
- Dold--Kan reflection and trivial-fibration criteria consume the canonical `N.isEquivalence`,
  `Mono`/`Epi`/`IsIso`, and functor-category instances. The minimal equivalence instance lives in
  `DoldKan/Equivalence`; the dependent `DoldKan/Exact` leaf owns `N.exactFunctor` and the
  standard `.property` projection is the sole unbundled exactness API. Thus equivalence-only
  consumers do not acquire exact-functor imports, and exactness users do not acquire a redundant
  project-specific alias. Explicit componentwise hypotheses remain thin source bridges, not the
  root API.
- The normalized-Moore/alternating-face quasi-isomorphism criteria have one canonical lower-camel
  owner, `AlgebraicTopology.normalizedMooreComplex`. The former uppercase
  `CategoryTheory.SimplicialObject.NormalizedMooreComplex` entry points added no content beyond a
  second namespace spelling and, for the map criterion, the reverse `Iff` orientation. They were
  removed; callers can use the canonical theorem or its `Iff.symm` without a second alias layer.
- Exactness of the alternating-face construction is owned by the bundled
  `AlgebraicTopology.alternatingFaceMapComplex.exactFunctor`; its standard `.property` projection
  is the unbundled exactness API, so downstream composition can retain the exact-functor
  structure without a duplicate project-specific theorem.
- The dual cosimplicial layer follows the same shape:
  `alternatingCofaceMapComplex.exactFunctor` is available under preadditivity and finite
  (co)limits, while `normalizedCochainComplex.exactFunctor` is the quotient-defined Abelian
  specialization. Their standard `.property` projections expose unbundled exactness; the bundled
  exact functors remain the only project-owned data.
- Quotient-defined normalized cochains and transported normalized Moore cochains have distinct
  owners. `Normalized/Quotient` owns the source-facing cokernel data and its universal-property
  API (`normalizedCochainComplex.{desc,π_desc,hom_ext,complement,ι,π}`), including the split
  retract that is available before any Dold--Kan equivalence is imported. `Normalized/Moore` owns
  the transported Moore retract, and `Normalized/MooreComparison` is the only bridge between
  those two normalized models. No public `core` implementation namespace or textbook-local
  `s/D/Q` notation is retained.
- The two cosimplicial decomposition leaves separate data assumptions from homological
  consequences. `Decomposition/Normalized` exposes the source-facing biproduct comparison under
  preadditive finite-structure, image, and cokernel assumptions; its `π.quasiIso` instance alone
  requires `[Abelian A]`. `Decomposition/Canonical` adds the actual `HasStrongEpiImages` boundary
  for the image summand (and explicit source-side image assumptions for its canonical section),
  while keeping its `π.quasiIso` instance Abelian-only. This prevents downstream map and projector
  reuse from importing or reconstructing an ambient Abelian instance merely to access data.
- Underlying homotopy equivalences induce quasi-isomorphisms through both the alternating-face and
  normalized-Moore functors. `UnderlyingHomotopyEquivalence/Functor` transports this fact through
  any additive, homology-preserving, isomorphism-reflecting detector; `ModuleCat` is only its
  canonical specialization. The augmented alternating-face layer then turns the simplicial
  augmentation property into the quasi-isomorphism of `ε`, with extra degeneracy and module
  criteria as thin companions. Its `quasiIso_ε_functorCategory` interface performs the same
  closure for an arbitrary functorial family, so parameterized resolutions do not rebuild
  pointwise natural-transformation properties. Direct quasi-isomorphism, homotopy-equivalence,
  and detector inverse-image hypotheses all have symmetric objectwise and functor-category
  entries. The normalized-Moore branch remains a symmetric canonical companion rather than
  resolution-specific proof code.
- Dold--Kan degeneracy consequences are split at their actual mathematical boundaries:
  `QInfty.homotopyToZero` is preadditive, the canonical degenerate object is the chain-level image
  `QInfty.image` in the standalone `QInftyImage` leaf, and
  `QInftyImage/Evaluation` owns `QInfty.evalImageIso` and the symmetric `degreeIso` coordinate API
  without importing the source presentation.  `degreeSubobject_eq` and
  `QInfty.imageComparison.evalIso` then bridge the canonical degree and chain models to the
  finite-supremum degenerate presentation.  The comparison maps remain available under the weak
  preadditive image assumptions; `HasImageMaps` is introduced only for naturality,
  `HasStrongEpiImages` only for invertibility, and Abelian structure only for the named
  `evalIso.eq_degreeIso` coherence with degreewise evaluation.
  `QInfty.decomposition` and its natural `natIso` use that image as the actual second summand;
  the explicit degreewise presentation is owned by
  `DoldKan.degenerateComplex.decomposition`, so the generic bare `decomposition` namespace is
  not reused for a second model.  Since functor-category binary biproducts are only pointwise up
  to the canonical comparison, the shared `CategoryTheory.Limits.evalBiprodIso` owner is used by
  both decomposition leaves; objectwise APIs therefore do not expose fragile definitional casts.
  `degenerateComplex.contraction` remains the weak-assumption
  source facade, while `DegenerateAcyclic` alone assumes Abelian structure for homology and
  quasi-isomorphism statements.
- The cosimplicial degenerate summand now has the same two-layer shape.  The independent
  `CosimplicialObject.DoldKan.degenerate` owner in `DoldKan/QImage` transports `QInfty.image`
  through `rightOp` and `unopFunctor`, with short `functor`/`obj`/`ι`/`ρ` names.  Its objectwise
  image transport and projector need only chain-level `HasImages`; functorial maps and natural
  transformations add `HasImageMaps`, and the retract laws and split instances are isolated in
  `Split` at the strong-epi boundary.  Its `degenerate.normalized` child owns the objectwise
  cokernel quotient and universal-property API under only chain-image and cochain-cokernel
  assumptions; only its functorial naturality layer adds image maps.
  `degenerateCochainComplex` remains only as the source-facing degreewise-span facade; it is not
  the canonical image owner. The bridge `DoldKan.degenerate.comparison` exposes its objectwise
  `hom`/`inv`, bundled `iso`/`natIso` components, and all four symmetric inclusion/projection
  coordinates; quotient comparisons can therefore consume the bridge without unfolding either
  degenerate presentation.
- The source-facing quotient and the canonical image quotient are connected by the independent
  `QImage/NormalizedComparison` leaf, not by the historical normalized facade. Its
  `DoldKan.degenerate.normalized.comparison.{hom,inv,iso,natIso}` declarations are explicit
  cokernel descents, with named vanishing conditions and inverse laws; `natIso.naturality` keeps
  proof debt outside the bundled data. Symmetric `hom_app`/`inv_app` formulas expose both
  directions of the natural comparison. The canonical section
  `DoldKan.degenerate.normalized.ι`, its quotient identity, split instances, and
  `map_eq_factorization` form the downstream bridge. Generic Abelian consumers infer the required
  chain-image and cochain-cokernel instances instead of rebuilding them with local `letI` blocks.
  The historical `Normalized/Comparison` file is now a compatibility facade combining this
  source/image bridge with the independent Moore comparison; it owns no declarations. The
  canonical decomposition additionally exposes symmetric cross-term/projector formulas and
  `DoldKan.degenerate.normalized.π.quasiIso`, while `DoldKan.degenerate.normalized.equivalence`
  and `.exactFunctor` are the direct downstream owners.
- Filtered-colimit closure of a right lifting property is factored into fixed-diagram,
  shape-wide, and filtered layers under `MorphismProperty.rlp`. Finite simplicial-set arrows own
  their cross-universe compactness instance, so the boundary-inclusion specialization contains no
  private compactness argument.
- Every Chap14 main file contains an `@[stacks ...]` tag. Every ReasLib leaf imported directly by
  Chap14 that defines data contains direct `#check` declarations and representative
  `#print axioms` audits for its concrete owners.
- ReasLib has no dependency on `stacks_project/Chap14`.

## API Shape Audit

### Data owners

Concrete maps, functors, natural transformations, equivalences, and comparison objects are named
as data. Deferred obligations occur only in proposition-valued laws. Public users should not need
to inspect `Classical.choice` witnesses.

The direct-import data audit is declaration-based rather than file-based: functors, maps, natural
transformations, equivalences, and explicit finite enumerations each have a representative
`#print axioms`. A reported `sorryAx` is acceptable only through proposition-valued law fields; it
must not supply a carrier, map, index, operation, or other non-`Prop` payload.

The interval enumeration now composes Mathlib's canonical
`SimplexCategory.toMk₁Equiv` and `SSet.stdSimplex.objEquiv`; it does not introduce a second
`Equiv.ofBijective` choice. Its forward and inverse computations are public simp lemmas.

The cylinder bridge exposes both directions as data:

- `Homotopy.toCombinatorial`
- `Homotopy.ofCombinatorial`
- `Homotopy.equiv`

The reconstruction family has separate zero-endpoint, one-endpoint, and interior-component
formulas. This keeps downstream proofs independent of the dependent pattern match used to build
the family.

### Matching families and extensions

`matching.FaceFamily U T` is the fine-grained owner for the compatible family
`T ⟶ U_n` indexed by the `n + 2` top faces. Its API exposes compatibility, extensionality,
precomposition in `T`, maps in `U`, and the resulting presheaf. The zero- and successor-degree
constructors keep the source formulas usable without exposing the dependent implementation.

The structured-arrow diagram remains the canonical categorical owner for the matching limit.
`FaceFamily.ofCone` and `FaceFamily.toCone` give both directions, while `coneEquiv` and `coneIso`
package their equivalence. The selected missing face and factorization are explicit data with
named specification theorems, so downstream code never inspects a raw choice. Representing a
face-family presheaf then yields a limit cone through `FaceFamily.limitCone R`; the representation
already determines `U` and `T`, so callers do not repeat those owner parameters.

For `SSet.Truncated`, `FaceFamily.Tuple` specializes the same abstraction to literal compatible
tuples. Its `homEquiv`, `π`, and `σ` API records the coordinate formulas from the source while the
generic categorical layer remains available to every category. The successor-coskeleton
comparison is not merely an object isomorphism: `succ.top.tupleIso.face_hom` and `.degeneracy_hom` identify
the actual face and degeneracy maps after the canonical old-degree transport.

`matching.Extension R` records the extended truncated object, comparison isomorphisms, the
represented restriction property, and the universal face/degeneracy laws. Its public API separates
the actual maps from their properties:

- `matching.object.σ` is the category-generic canonical degeneracy into the matching object, and
  `.σ.face` gives all of its face coordinates;
- `Extension.face` and `Extension.degeneracy` are data;
- `Extension.face.eq_π` and `Extension.degeneracy.eq_σ` identify them with the represented
  universal maps;
- `Extension.uniqueIso.{hom_trunc,inv_trunc,hom_top,inv_top}` gives symmetric simplification
  coordinates for comparing any two realizations;
- `FaceFamily.σ.homEquiv` and its coordinate lemmas expose the represented degeneracy family;
- `Extension.ofPointwiseCoskeleton` is the canonical deterministic extension producer when the
  relevant pointwise right Kan extension is available, and `Extension.changeRepresentation`
  transports it to any chosen representing object;
- the concrete carrier and morphism data therefore come from the pointwise coskeleton owner rather
  than from equality transports hidden inside a representation-only choice;
- `Extension.nonempty` remains the proposition-level existence interface.

The chosen singular successor right Kan extension is itself exposed as `trunc.cosk.succ.extension`.
It requires only `Between.HasPointwiseCoskeleton U (n + 1) (Nat.le_succ n)`: the successor-index
limit is transported back to the canonical matching diagram, while the fully faithful counit iso
supplies the old-degree comparison. Thus the concrete extension does not require a category-wide
`Between.HasCoskeletons` assumption.

This owner is level 4 in placement and mathematical generality. Its remaining proof debt is the
functoriality, compatibility, and comparison laws, not missing carrier or morphism data. In
particular, the canonical owner is not defined by choosing from `Extension.nonempty`.

### Explicit representability

`Functor.RepresentableBy.map` constructs the unique map induced by a natural transformation from
two explicit representing equivalences. It has Hom-equivalence, identity, and composition laws.
The internal-Hom layer consequently offers `precompOf` and `pushout.comparisonOf` without ambient
choice instances; `precomp` and `pushout.comparison` are only chosen-instance conveniences. This
keeps the reusable mathematical data independent of global `Fact` or local instance rebuilding.
The explicit calls are `precompOf a RU RV` and `pushout.comparisonOf a b RU RV RW RP`: the common
target `T` is inferred from the representation witnesses instead of being passed redundantly.

### Degree-zero classifiers

`Arrow.cechNerve.CompatibleZeroSimplex f V` owns the compatible degree-zero datum used to classify
maps into a Cech nerve. Reconstruction, the forward classifier, its inverse, and all computation
laws share this type, so downstream statements neither repeat the subtype formula nor depend on a
private witness encoding.

`CompatibleZeroSimplex.toAugmentation` exposes the augmentation datum obtained by composition
with `f`. The reconstruction component owns both its base and vertex projection formulas. For an
augmentation `epsilon`, `Augmentation.Cech.zeroSimplex epsilon` is the compatible identity
zero-simplex and `Augmentation.Cech.hom epsilon` is literally its generic reconstruction. Thus
018J composes the reusable 018H and 018I interfaces; it no longer carries a second raw
wide-pullback map, naturality proof, or transparency override.

### Cech availability

`Arrow.HasCechNerve f` and `Arrow.HasCechConerve f` are reducible, arrowwise availability
predicates whose definitions exactly match the instance arguments of Mathlib's Cech
constructions. They deliberately are not wrapper classes: category-wide finite (co)limit
instances can discharge them by reduction, without adding a second typeclass path.

The namespaces `HasCechNerve` and `HasCechConerve` own canonical per-degree `op` instances. A
conerve hypothesis for `f` therefore supplies the concrete wide pullbacks needed by the nerve of
`f.op`, and conversely for a nerve hypothesis. The instances are degreewise because Mathlib asks
for each wide (co)limit separately; returning only the reducible universally quantified predicate
would not make typeclass search project a requested degree. The bundled `opFunctor_iff` and
`unopFunctor_iff` theorems expose both logical directions for rewriting, but are deliberately not
instances: registering both sides of an involutive bridge would create competing typeclass paths
and possible search cycles. Cech leaves and chapter facades use these owners instead of repeating
the full `Fin (n + 1)` wide-(co)limit signatures or reinstalling local opposite instances.

Pullbacks alone construct every finite wide pullback used by a Cech nerve. The empty-index case
does not require a terminal object: its wide-pullback diagram still contains the common codomain.
The shared instance `Limits.HasPullbacks.widePullbackShape` records the result at the full
shape-limit level, with dual `Limits.HasPushouts.widePushoutShape`. It is not aggregated into a
global `HasFiniteWidePullbacks` instance, because Mathlib already infers pullbacks in the reverse
direction and the two aggregate instances would form a typeclass cycle. Consequently
`HasCechNerve.ofPullbacks` and
`HasCechConerve.ofPushouts` let source facades state the textbook pullback or pushout hypotheses
while the arrowwise predicates remain the minimal fixed-arrow API.

`Arrow.cechNerve` and `Arrow.cechConerve` have dual coordinate owners above this availability
layer. The nerve owner exposes `π`, `base`, simplex reindexing, `lift`, its computation laws, and
extensionality; the conerve owner exposes `ι`, `head`, simplex reindexing, `desc`, its computation
laws, and extensionality. The three data declarations on each side are clean of `sorryAx`.
Naturality in the arrow variable lives under `Arrow.mapCechNerve` and
`Arrow.mapCechConerve`, matching Mathlib's owner. Augmentation, coskeletality, split maps, and the
opposite comparison now consume these coordinates directly, so their public statements do not
repeat `WidePullback` or `WidePushout` implementation parameters.

### Class-shaped criteria

Canonical coskeletal trivial-fibration criteria take `Epi`, `IsCoskeletal`, and a `Fin n`-indexed
family of degreewise `IsIso` instances. Indexing by `Fin n` makes the requested component visible
to typeclass search; a binder of the form `[∀ i, i < n → IsIso ...]` is not inferable because the
proof of `i < n` has no forward dependency. The `.explicit` companions preserve the
implication-shaped textbook hypotheses without forcing downstream library code to reinstall
canonical facts locally.

The boundary-RLP decomposition itself stays in `SimplicialSet/TrivialKanFibration`. Coskeletal
criteria, the augmented-Cech-nerve specialization, and filtered-colimit stability live in
separate leaves, so consumers of the base notion do not acquire coskeleton, Cech, presentability,
or filtered-colimit dependencies. Product closure remains solely in the generic
`MorphismProperty.IsStableUnderProductsOfShape.piMap` owner, applied directly through Mathlib's
product-stability instance for right lifting properties. Likewise, `SimplicialSet/KanFibration`
installs only the canonical base-change bridge; its product and inverse-sequence instances share
the focused `KanFibration/Limits` leaf.

Kan criteria are property inclusions at their root owners. `SimplicialObject.Underlying` owns the
degreewise `surjections` detector and the inverse-image `fibrations` and `trivialKanFibrations`
properties for every functor to types, so all four group categories avoid duplicating this
categorical layer. Each detector has a membership specification and a composition formula;
`surjections.eq_epimorphisms` identifies the first with functor-category epimorphisms under the
standard faithful, preserves-epi, and pushout assumptions. `Grp` and `AddGrp` are the
multiplicative/additive cores, while the commutative variants retain only their own canonical
typeclass facts. Each category has the coherent global Kan-complex and epimorphism-fibration
instances, while degreewise surjectivity is only a source-facing bridge. Boundary lifting satisfies
`I.rlp ≤ homotopyEquivalences`; simplicial-group epimorphisms lie in the corresponding
`Underlying.fibrations (forget C)`; and the intersections of epimorphisms with normalized-Moore or
alternating-face quasi-isomorphisms lie directly in
`Underlying.trivialKanFibrations (forget AddCommGrpCat)`. Pointwise theorems
remain only where they improve source-facing or typeclass use. In particular, the underlying
homotopy-equivalence comparison exposes the symmetric
`AddCommGrp.underlying.homotopyEquivalences.{alternatingFace,normalizedMoore}.le_quasiIso`
inclusions and applies them directly at an arrow; it does not create shadow
`AlternatingFaceMapComplex` or `NormalizedMooreComplex` namespaces for one-line wrappers. This
allows later code to compose, pull back, or compare whole morphism properties without rebuilding
a theorem for each arrow.

`HasLiftingProperty.liftStruct` and `HasLiftingProperty.lift` consume an explicit witness and
expose its diagonal without installing a local `CommSq.HasLift` instance. The symmetric
`HasLiftingProperty.{splitEpi,splitMono}` layer specializes initial and terminal lifting squares
to structured splittings whose chosen maps are free of proof placeholders. A trivial Kan
fibration then owns `I.rlp.splitEpi` and its section before any homotopy-equivalence proposition is
formed.

### Pointwise finite limits

The generic owner is the fixed-diagram
`Limits.FunctorCategory.evaluation.{limitIso,colimitIso}` comparison, with symmetric projection or
inclusion formulas and both `map` and `inv_map` naturality. Its assumptions are exactly Mathlib's
`∀ k, HasLimit (F.flip.obj k)` or colimit Pi-instances. ReasLib deliberately does not wrap these in
a `HasPointwiseLimit` class or register a second `HasLimit F` instance: both would add an instance
diamond without mathematical content. `HasPointwiseProduct`, `HasPointwiseCoproduct`,
`HasPointwisePullback`, and `HasPointwisePushout` remain useful shape-specific owners, while their
evaluation isomorphisms are adapters from the generic comparison through the corresponding
diagram isomorphism. Finite indexed products are connected to this layer by named instance bridges
rather than repeated local instances in chapter facades.
The objectwise `HasLimit`/`HasColimit` instances feed Mathlib's functor-category instance chain
directly; there are no parallel named aliases for the resulting binary product, pullback, or
pushout propositions. Only the opaque `CosimplicialObject` wrapper keeps a documented bridge:
`CosimplicialObject.evaluation` owns pointwise evaluation together with zero-morphism and
additivity preservation, the wrapper owns its canonical pointwise preadditive structure, and
`CosimplicialObject.exact_iff_forall_app` supplies the exactness detector that cannot elaborate
through the wrapper definition on its own. These are boundary adapters, not duplicate notions.

Functor-category-valued augmented cosimplicial objects use the separate generic owner
`CosimplicialObject.Augmented.pointwiseFunctor` in `CosimplicialObject/Augmented/Composition`.
The same leaf owns `whiskeringLeft`, `whiskeringRight`, `precompose`, and `postcompose`, including
point and degreewise component formulas. Monad and adjunction resolutions consume those owners
but do not define them; downstream composition arguments can therefore avoid resolution imports.

Cosimplicial contractions have two deliberately separate generic owners.
`CosimplicialObject.Augmented.ExtraCodegeneracy` contracts the zeroth coface and uses successor
indices, whereas `LastExtraCodegeneracy` contracts the final coface and uses
`Fin.last`/`Fin.castSucc`. Each algebraic leaf exposes concrete `map`, `app`, and `ofIso`
transport, compatibility of those operations with the canonical retraction, and `SplitMono`;
the descendant homotopy leaves alone import product-free homotopy relations. This prevents an
endpoint reversal from being hidden behind an alias and lets non-adjunction contractions reuse
the same relation and splitting API.

Fixed indexed-product and indexed-coproduct owners restrict along a functor through the
low-priority instances `Functor.HasIndexedProd.comp`, `Functor.HasIndexedProd.Op.comp`, and
`Functor.HasIndexedCoprod.comp`; the coproduct owner itself is formulated for arbitrary diagrams
on a common indexing category rather than presheaves alone. Domain-specific truncation owners remain only when Mathlib's
`whiskeringLeft.obj` presentation or a rebuilt constant functor is not definitionally the raw
composition expected by typeclass search; they are documented façade bridges, not competing
degreewise owners.

Indexed-coproduct Fubini is owned category-generically by
`Functor.indexedCoprod.tensorIso`. Typeclass search has one low-priority fixed-goal route,
`Functor.HasIndexedCoprod.tensor`; uniform and mixed constant-copower results are explicit
constructors. This avoids competing paths from uniform copowers to the same fixed tensor goal.
The simplicial associativity leaf therefore contains only `HasConstCopowers.tensor` and a typed
specialization check, rather than a second implementation of the Fubini maps.

The degreewise internal-Hom restriction asks only for `HasCopowers U C` and
`HasConstCopowers Δ[n] C`. Its tensor copower is supplied explicitly by the mixed constructor at
the boundary where it is needed. Downstream statements neither carry the derivable
`HasCopowers (U ⊗ Δ[n]) C` parameter nor install a local instance.

The universal property of an indexed product is owned by
`Functor.indexedProd.HomFamily`: compatible families vary independently in source, target, and
index, and `homEquiv`/`representableBy` expose their representation by `indexedProd`. The
Coyoneda module contributes only the representable-specific identity evaluation
`coyoneda.HomFamily.evalEquiv`; its public `coyoneda.homEquiv` is the composite of these two
layers rather than a second implementation of family assembly. The natural-in-source owner is
`coyoneda.representableBy`; its universe lift is forced only by the Hom universe of the functor
category. For truncated simplicial objects, `SimplicialObject.Truncated.coyoneda.representableBy`
transports that owner along the restriction comparison and removes the lift, while the shorter
`homEquiv` remains the source-facing projection.

The degree-zero case has a still weaker fixed-object layer:
`SimplicialObject.ZeroCoskeleton.representableBy X` requires positive powers only for `X`.
The functor and adjunction are added separately under the genuinely stronger assumption that
every object has positive powers; object-level consumers do not pay for that uniform structure.

### Pointwise Kan-extension maps

Mathlib's explicit pointwise Kan extensions already give global functors when all relevant
(co)limits exist. `Functor.LeftKanExtension.colimitMap` and
`Functor.RightKanExtension.limitMap` are deliberately narrower: each requires only the two
endpoint (co)limits and specializes the generic `colimitComparison` or `limitComparison` owner
to the appropriate comma indexing functor. Their injection/projection formulas therefore reuse
the shared change-of-index API. The `objIsoColimit.map` and `objIsoLimit.map` bridges identify
these local maps with the structure maps of chosen pointwise Kan extensions; the right-hand
`objIsoLimit` coordinates do not require a global `∀ G` right-Kan-extension hypothesis. When that
global hypothesis is already part of the ambient construction, as for simplicial coskeleta,
`Functor.ranObjObjIsoLimit_map` and `ranObjObjIsoLimit_map_π` instead close Mathlib's canonical
`ranObjObjIsoLimit` family. A consumer uses one coordinate owner throughout a formula rather than
mixing the local and global presentations.

For a fully faithful indexing functor, `Functor.LeftKanExtension.AtImage` and
`Functor.RightKanExtension.AtImage` own the exact values at objects already in the image. Their
isomorphisms require no ambient family of (co)limits, expose every comma leg through
`ι_iso_inv`/`iso_inv_π`, and install the canonical pointwise unit/counit isomorphism instances.

The truncation-specific coordinate leaves apply this generic API without duplicating its
construction. `skeleton.degree` owns `Index`, `diagram`, `isoColimit`, `colimitMap`, and the
injection and structure-map formulas for one `U` under `[U.HasPointwiseSkeleton]`;
`coskeleton.degree` owns the strictly dual limit data under `[U.HasPointwiseCoskeleton]`.
Their `inRange.iso` coordinates are assumption-free, while `inRange.iso.unit` and
`inRange.iso.counit` compare those coordinates with the objectwise unit or counit of one chosen
pointwise extension. These bridges retain only the singular hypothesis on `U`; they do not
promote an in-range computation to a category-wide `∀ F` Kan-extension requirement.
The plural instances are therefore absent from the objectwise coordinate surface. Between-level
skeletons and coskeletons are supplied by the `incl.pointwise.left.kanExtension` and
`incl.pointwise.right.kanExtension` instances after change of indexing category. Consequently a
consumer imports one domain leaf and does not rebuild a comma-category equivalence or install a
local finite-(co)limit instance.

Preservation of a limit by chosen right Kan extensions has a distinct objectwise root.
`Functor.RightKanExtension.Limits` asks only for the extensions at the objects of one diagram and
at its limit, builds the universal lift explicitly, and exposes both a shape-generic comparison
and product/pullback specializations. It does not manufacture a global `ran` functor or a
right-adjoint instance. The simplicial specialization
`Truncated.coskeleton.{limit,prod,pullback}` delegates to that owner under singular hypotheses
such as `U.HasCoskeleton`; the plural `HasCoskeletons C n` remains available only for consumers
that genuinely need the uniform functor `Truncated.cosk n`.

Preservation under a coefficient functor is a separate layer again.
`Truncated.coskeleton.comp.isoApp` compares one chosen coskeleton with the coskeleton after
composition, and exposes both counit directions. Under positive truncation and preservation of
finite connected limits, `Truncated.coskeleton.comp.iso` assembles these comparisons naturally.
`Over.forget.coskeleton.iso` is a thin specialization, so neither its name nor its assumptions
make the slice category the artificial root owner.

At the target end, `IsCoskeletal.truncation.homEquiv` needs only the coskeletality of one object;
it does not require chosen coskeletons throughout the category. Its apply, bijectivity, and
extensionality companions are shared by standard simplices and Cech nerves. This separates the
property-level mapping principle from any particular pointwise right-Kan-extension construction.

The same endpoint discipline applies to monotonicity. `IsCoskeletal.ofLE` requires only a
pointwise right Kan extension of the displayed `n`-truncation. The generic
`RightExtension.precomp₂` layer supplies pasting and cancellation without manufacturing an
`IsUniversal` witness, whose type carries chosen morphism data. Higher `coskAdj` unit statements
therefore ask only for ordinary chosen coskeleton families at the levels whose adjunctions occur.

This separation is source-relevant. The product comparison of 018C quantifies only the
coskeletons and products that appear, so its facade uses the objectwise layer. The tagged 018D
facade retains the source assumption that `C` has pullbacks, while an untagged companion records
the stronger reusable theorem requiring only the particular source and target pullbacks. Neither
interface installs a chapter-local instance.

For the full truncated-simplex inclusion, pointwise right Kan extensions use finite limits. On
the left, finite coproducts alone are not enough: the costructured-arrow categories are finite and
connected because each has a canonical initial object. The weaker reusable route therefore asks
for finite connected colimits, while the conservative base instance asks for finite colimits.
These are separate instance leaves and are never reconstructed with a chapter-local `letI`.

The coskeleton/internal-hom comparison is layered below the source's first-out-of-range degree.
`copower.truncation.rightKanHomEquiv` accepts any explicit right Kan presentation and requires
only the two copowers at the displayed test object. `copower.coskeleton.homEquiv` specializes it
using a singular `((truncation n).obj V).HasCoskeleton` instance. Uniform constant copowers first
appear when `internalHom.coskeleton.constRestrictionIso` assembles these components into an
isomorphism of presheaves. Finally, `internalHom.coskeleton.degree` specializes the arbitrary
simplicial-set index to `Δ[q]` for any `q`; the 018V facade alone sets `q = n + 1`.

Thus the only skeleton in the construction is the simplicial-set index `sk n Δ[q]`, never a
coefficient-valued skeleton. Finite limits and binary coproducts are confined to the finiteness
integration leaf. In particular, a convenience instance derived from finite nonempty indexing
data cannot silently weaken the core API: `HasCopowers.ofFiniteNonempty` and its indexed-family
instance bind `HasBinaryCoproducts` directly in their declarations.

### Splittings and normalized-face conventions

Mathlib's `SimplicialObject.Splitting X` is chosen decomposition data and intentionally does not
assert that each `s.ι n` is monic. ReasLib therefore adds the orthogonal class
`Splitting.IsMonic s`, from which `s.subobject n` and all required `Mono` instances are inferred.
The proposition `SimplicialObject.IsSplit X := ∃ s, s.IsMonic` is the source-facing existence
notion; the truncated layer mirrors the same hierarchy. This avoids both a wrapper around chosen
data and the false claim that splitting structures, including their carriers and proof fields,
are literally unique.

For a simplicial set, every chosen splitting is automatically monic. The root uniqueness result
is `Splitting.inclusion_range`: its image in degree `n` is exactly `U.nonDegenerate n`. The computational
`inclusion_mem_nonDegenerate` and `subobject_eq` expose the reusable proposition-valued membership and
subobject facts. The concrete equivalence
`SSet.splitting.nonDegenerateEquiv U n : U.splitting.N n ≃ U.nonDegenerate n` now packages the
degreewise carrier identification without exposing an equality transport at each use site. Its
specification lemmas remain proposition-valued, while `Mathlib`'s `U.splitting` remains the
canonical chosen witness and `SSet.isSplit` records existence without forcing that witness into
every statement.

Stacks uses the lower-face normalized subobject `⋂_{i < n} ker d_i`; Mathlib's standard `N`
uses the reflected upper-face convention. `DoldKan.N.lowerFace` owns the raw reflected
equivalence and exact-functor structures, with `.obj_X`, `.map_f`, and `.obj_d` connecting it to
`normalizedMoore.lowerFace.{subobject,map,lastFace}`. The source-signed chain owner is
`normalizedMooreComplex.lowerFace`, which rescales the last face by `(-1)^n`. Its decomposition
uses the lower complementary projector `1 - pₗιₗ`, factored through the degreewise degenerate
subcomplex; it deliberately does not reuse the d₀-oriented `Q∞` projection. The resulting owner
exposes canonical inclusion/projection, orthogonality, split, and quasi-isomorphism APIs.
Reflection and skeleton-vanishing APIs remain symmetric, but
0194/0198/019A/019B/019C source tags attach to the signed owner.

### Degreewise-split short-complex maps

`ShortComplex.DegreewiseSplitting` owns explicit chosen splittings, separately from the
existence-only `IsDegreewiseSplit` property. Its `Hom` subtype owns morphisms preserving two
chosen splittings and is closed under identity and composition. For chain complexes, compatible
maps on the outer terms are expressed by the canonical mathlib `CommSq` interface through
`DegreewiseSplitting.BoundaryCommSq` and bundled as `BoundaryHom`. The maps
`BoundaryHom.{ofHom,toHom}` and `DegreewiseSplitting.homEquiv` classify splitting-compatible
morphisms by this boundary data. The same owner constructs `middleApp`, the bundled middle chain
map, and the short-complex `hom`, then exposes coordinate, boundary-naturality, and unique
extension APIs. These declarations apply to any pair of degreewise split short complexes.

The cylinder leaf now owns only its genuinely special data: the canonical short complex,
splitting, and `boundary_eq`. `ShortExact.splittingOfSection` converts the source's short exact
sequence with chosen sections into explicit splitting data, and the chapter facade applies the
generic `DegreewiseSplitting.hom`, `homEquiv`, and uniqueness theorems directly. No
cylinder-specific copy of the universal property or section-specific wrapper remains.

### Homotopies and simplicial resolutions

The homotopy layers have distinct mathematical roles. `Homotopy` and `DeltaOneHomotopy` own
concrete families; `DirectedHomotopy` owns existence of one such family; `Homotopic` and
`DeltaOneHomotopic` are the generated equivalence relations used by localization-style APIs.
Equality, precomposition, postcomposition, and functorial transport are exposed at each relevant
layer rather than reconstructed in downstream proofs.

The latest symmetry pass keeps construction boundaries computationally usable.  The simplicial
homotopy leaf tags Mathlib's generated component projections directly and adds the normalized
`Homotopy.precompPostcomp` interface; the cotensor-valued and product-free cosimplicial leaves use
the same right-associated composition shape.  Opposite bridges expose both directions of their
relation and bundled-equivalence maps, while standard-simplex contractions, trivial Kan
fibrations, and split Cech contractions expose explicit `hom`/`inv` projections.  The Cech nerve
and conerve layers retain only the structure-native component field (`h`) and their domain-level
formula (`hom`), rather than parallel compatibility aliases.

The two opposite-homotopy constructors are intentionally layered rather than duplicated:
`DeltaOneHomotopy.opposite.ofSimplicial` is the fixed-endpoint source bridge for morphisms of the
form `NatTrans.op a`, whereas `SimplicialObject.Homotopy.unop` accepts an arbitrary simplicial
homotopy in an opposite category and returns its unopposite component family. The former keeps
the Stacks-facing equivalence compact; the latter is the representation-generic owner for later
contravariant consumers.

Structured invertibility is centralized one level higher. Both simplicial and product-free
cosimplicial `HomotopyEquiv` are thin abbreviations of `HomRel.Equiv` for their respective
relations. Consequently `hom`, `inv`, `hom_inv_id`, `inv_hom_id`, `map`, `refl`, `symm`, `trans`,
and `ofIso` have one canonical owner. `HomRel.Equiv.nonempty_iff_exists` also owns the generic
object-level passage between structured equivalence data and existence of a morphism satisfying
`HomRel.equivalences`; Definition 14.26.6 is now a direct specialization rather than an
information-poor `Nonempty` recall. The domain leaves retain only source-facing witness
criteria and genuinely domain-specific transport. The homotopy-category bridge similarly uses
`HomRel.Equiv.toIso` and `ofQuotientIso` directly; its component and round-trip laws are grouped
under `isoOfEquiv` and `equivOfIso`, so no conversion structures or flat round-trip aliases remain.

The 14.28.6 transport is data-first. `DeltaOneHomotopy.alternatingCoface` constructs a concrete
chain homotopy and exposes its component and support formulas. Its two normalized companions,
`DeltaOneHomotopy.normalizedCochain` and `DeltaOneHomotopy.degenerate.normalized`, pass through
the corresponding `ι`/`π` retracts; `normalizedCochainComplex.map_eq_factorization` and the
comparison natural isomorphism keep the two representations interchangeable. Only transport
through the generated zigzag relation returns `Nonempty`.

Functorial homotopy transport is split at the reusable ownership boundary. The homotopy leaves own
the relation-map instances for alternating faces, normalized Moore chains, alternating cofaces,
the source-facing normalized quotient, and the canonical `degenerate.normalized` quotient. The
corresponding equivalence leaves apply the generic `HomRel.Equiv.map` construction, exposing
structured `HomotopyEquiv.{alternatingFace,normalizedMoore,alternatingCoface,normalizedCochain,
degenerate.normalized}` values together with `[simp]` formulas for their `hom` and `inv`. Thus a
downstream construction can retain and compose the selected inverse; the older
morphism-property theorems are consequences, not the only public representation.

Source facades retain the textbook ambient layer without weakening the reusable owners. In
particular, the alternating chain/cochain clauses of 14.27 and 14.28 state their main recalls in
an additive category (`Preadditive` plus finite biproducts) and pointwise for the given morphism.
The canonical ReasLib transport remains valid under the weaker `Preadditive` hypothesis and keeps
the global morphism-property inclusion as a companion API.

`HomotopyEquiv.whiskerRight` transports structured equivalences degreewise, while
`HomotopyEquiv.app` evaluates functor-valued simplicial objects. Its public target is
`HomotopyEquiv (U.flip.obj X) (V.flip.obj X)`, and its forward/inverse formulas use
`NatTrans.flipApp`; the evaluation functor remains an implementation detail.

The canonical comonad resolution owns its augmentation, but not a second set of center-action
wrappers. `CatCenter.whiskerRight` and `whiskerLeft` own the two simplicial endpoints,
`CatCenter.augmentedApp` bundles their action on augmented objects, and the generic
`whiskerRight.commSq`/`whiskerLeft.commSq` theorems apply to every augmentation into the identity
endofunctor. Their identity-component simp lemmas recover the original center element at the
augmentation point. `EndofunctorResolution.Realization.whisker` retains only the concrete
middle-insertion component and its homotopy laws; a comonad passes
`simplicialResolution.realization K` directly instead of entering a specialization namespace.
`Comonad.Realizes.iso` assembles the realization's explicit `objIso` components into the canonical
natural isomorphism, with separate hom and inverse component formulas. At the raw generator
boundary, `EndofunctorResolution.toComonad.{simplicialResolution_eq,augmented_eq}` names the strict
comparison with the generated comonad instead of asking clients to unfold either construction.

The standard extra degeneracy is rooted at the minimal datum `SplitEpi (G.ε.app X)`: the raw
`splitCounit.iteratedSection` is clean concrete data, and coalgebras enter only through the
canonical `Coalgebra.counitSplitEpi` specialization. The generic
`Augmented.ExtraDegeneracy` adapter identifies its section with `fromZero` and constructs the
corresponding structured homotopy equivalence.

The two adjunction contractions use genuinely different endpoint conventions. Precomposition
reuses the standard initial-face split-counit extra degeneracy pointwise. Postcomposition instead
owns a `LastExtraDegeneracy`, whose cancellation law uses the terminal face; forcing it into the
standard Mathlib owner would reverse the degree-zero face equations. Its section and split-epi
data are generic, while its homotopy comes from the resolution interchange API.
`Adjunction.SimplicialResolution` assembles both conventions into explicit inverses and structured
homotopy equivalences. Its `obj`, `δ`, `σ`, and `augmentation.app_zero` lemmas expose the
adjunction formulas without unfolding the comonad. Arbitrary realization hypotheses occur only in
transport companions, where `realization.inverse` and `realization.homotopyEquiv` retain the
transported inverse and both homotopies instead of collapsing the result to a property.
Polynomial and free-module resolutions specialize this generic owner objectwise; bracket and
`freeMk` formulas identify the generic inverse on generators but do not create a second
homotopy-equivalence structure. Their augmentation APIs expose both `hom_mem` at the simplicial
detector layer and `mem_quasiIso` for the whole natural transformation; componentwise
`augmentation.quasiIso` instances are projections of that reusable surface, whose generic owner
is `AlternatingFaceMapComplex.ModuleCat.quasiIso_ε_functorCategory_of_underlying`. The general functor
from commutative rings under `A` to `A`-modules is owned independently by
`CommRingCat.Under.forgetToModule`, together with object, morphism, and carrier compatibility
lemmas, rather than by the polynomial resolution namespace.

Finite-sum computation lemmas for the free-module resolution quantify their index types in
independent universes. Nested formulas allow a dependent finite family `κ : ι → Type`, so callers
do not flatten naturally varying inner sums or manufacture local `Fintype` instances.

### Eilenberg--MacLane extensions

The shape-generic construction is owned by `HomologicalComplex.double`, functorially on the arrow
category and requiring only that its selected endpoints are distinct. `ChainComplex.twoTerm`
specializes it to consecutive natural chain degrees and owns the representation-independent
endpoint, differential, support, map, splitting, acyclicity, and short-exactness API for an
arbitrary differential. `ChainComplex.disk` then specializes `twoTerm` to an identity differential,
retaining only the coefficient object and chain degree as explicit inputs. The Eilenberg--MacLane
extension applies Dold--Kan to this shared disk owner and never refers to the underlying
`doubleXIso₀`/`doubleXIso₁` representation. Thus `Double → TwoTerm → Disk → Extension` is the
dependency direction, and chain-level consumers can stop at the weakest owner that models their
mathematics. Its natural coefficient decomposition likewise targets the category-generic
`Limits.Sigma.diagonal`, so the extension module retains only the source-specific reindexing and
comparison data rather than owning another constant-coproduct functor.

The skeleton comparison follows the same singular-versus-uniform boundary as the shared Kan
extension infrastructure. For one coefficient object `B`,
`eilenbergMacLane.skeleton.{hom,inv,objIso}` and their unit formulas require only the selected
pointwise skeleton of `Truncated.concentrated B k`. The plural
`Truncated.HasPointwiseSkeletons A k` hypothesis first appears where coefficient naturality and
the natural isomorphism over all `B` are actually assembled. Objectwise clients therefore do not
pay for a category-wide choice merely to use the canonical comparison.

The Chap14 integration pass closes the inverse-coordinate boundary at the owner level. The
costandard-simplex restriction comparison now computes both `hom` and `inv` on product
projections; the Eilenberg--MacLane extension decomposition computes both directions on coproduct
inclusions; and the higher-coskeleton unit exposes both named maps of its objectwise isomorphism.
The between-level skeleton/coskeleton comparison also exposes both inverse counit/unit bridges, and
truncated standard-simplex representability exposes both natural-iso component directions. The
indexed-product and indexed-coproduct existence classes provide tagged canonical projection
instances, so source facades do not need to reconstruct degreewise limits with local `letI`.

Canonical natural transformations follow the same rule. The cylinder endpoints expose
`ι₀.natTrans`, `ι₁.natTrans`, and `π.natTrans`; normalized and degenerate cochains expose
`π.natTrans`, `ι.natTrans`, and `ρ.natTrans` beneath their respective owners. Naturality and
construction data therefore stay adjacent and symmetric.

### Namespaces and names

Declarations are grouped by mathematical owner, for example
`copower.deltaOne.Homotopy.ofCombinatorial.family.interior` rather than a flat chapter-derived
name. In the ReasLib leaves imported directly by Chap14, no declaration-name segment currently
contains more than three ASCII uppercase word markers. New APIs should normally use one or two;
three is reserved for established composite terms such as `objMk₁Equiv`.

Established Mathlib owners are not renamed merely to satisfy that heuristic. In particular,
`AlgebraicTopology.AlternatingFaceMapComplex` already owns Mathlib's augmentation `ε`; ReasLib
extensions of that augmentation stay in the same namespace. APIs attached to the lower-camel
functor itself, such as exactness and evaluation, remain under
`AlgebraicTopology.alternatingFaceMapComplex`.

Do not shorten a name by deleting mathematical information. Introduce an owner namespace and use
short role names such as `obj`, `map`, `hom`, `iso`, `equiv`, `apply`, `comp`, `naturality`, or
`isCompatible` inside it.

## Remaining Work

1. Replace remaining bare recall-style `#check` lines in Chap14 when they fail to expose the
   source parameters or exact result type. Secondary checks are acceptable only when the tagged
   main clause is already fully applied.
2. Keep adding symmetric computation API at construction boundaries: forward/inverse equivalence
   formulas, projection/inclusion formulas, and pre/postcomposition naturality.
3. Run target-file Lean checks for new owner leaves and their source facades once the shared build
   environment is idle. Static review cannot certify dependent-match elaboration.
4. Continue auditing each source item for exact clause coverage; a canonical theorem that changes
   assumptions or quantifier order remains a companion, not the main labeled entry.

## Acceptance Checklist

- Mathematical owner is independent of chapter numbering.
- Hypotheses are minimal and class-shaped canonical inputs are inferred.
- Data is explicit; only laws and propositions carry proof debt.
- The API is fine-grained and symmetric enough that downstream files do not unfold definitions.
- Stable notation and instances are global only when mathematically canonical.
- Each declaration has a short owner-local name, docstring, tag where source-relevant, and direct
  `#check` coverage in a key definition file.
- The Chap14 facade is a typed, tagged specialization of the shared owner.
- ReasLib never imports `stacks_project/Chap14`.
