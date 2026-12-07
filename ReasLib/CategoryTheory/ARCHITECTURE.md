# CategoryTheory Shared Library - Navigation

This directory is organized by the mathematical owner of an API, rather than by the chapter in
which a construction was first used. Import the narrowest leaf below when possible; the top-level
`ReasLib.CategoryTheory` module is a convenience entry point.

## Naming And Ownership

Canonical public declarations live below the namespace of the mathematical data or property that
owns them.  A namespace segment names one stable role, while its leaf names an operation,
component, or law: for example `BasedCategory.Inertia.map₂.app` and
`Functor.Cleavage.Reindex.compIsoApp.hom.naturality`.  This makes completion follow the same object/map/cell/
coherence structure as the mathematics.

New owner paths should normally use at most two or three PascalCase semantic segments before a
lower-camel-case leaf.  Established mathematical names such as `FiberedCategoryOver`,
`Pseudofunctor`, and `PseudoPullback` are retained intact; the rule targets flat leaves that
otherwise concatenate construction, direction, condition, and representation detail.  Historical
flat names are renamed at their declaration owners rather than retained as compatibility aliases.
Files follow the same ownership split, so a consumer can import a narrow construction,
computation, or coherence leaf without a chapter-level aggregate.

## High-use Leaf APIs

| Area | Leaf import | Main downstream surface |
|------|-------------|-------------------------|
| Fixed-diagram pointwise (co)limits | `Limits/FunctorCategory/Pointwise/Basic`, with shape leaves `Product`, `Coproduct`, `Pullback`, and `Pushout` | `Limits.FunctorCategory.evaluation.{limitIso,colimitIso}` owns the generic comparison under Mathlib's exact `∀ k, HasLimit/HasColimit` hypotheses, with projection/inclusion and forward/inverse naturality API. Shape comparisons are adapters through diagram isomorphisms; no redundant generic existence class or competing `HasLimit` instance is introduced. |
| Fubini comparisons | `Limits/Fubini/{Colimits,Limits}/{Basic,Comparison,Computations}` | `Basic` owns totalization transport and existence, `Comparison` owns `DiagramOfCocones.{colimitIso,swapIso}` and the dual `DiagramOfCones.{limitIso,swapIso}`, and `Computations` owns their forward/inverse nested coprojection/projection formulas. The historical `Colimits` and `Limits` paths are pure aggregates. |
| Fibred Yoneda evaluation | `Fibered/YonedaEvaluation/Basic/{Evaluation,Explicit,Chosen}` and `YonedaEvaluation/Slice/{Basic,Explicit,Chosen}` with thin unsuffixed aggregates; fixed groupoid owner `Fibered/YonedaEvaluation/Groupoids` | `BasedCategory.Yoneda.Identity.fiberObj` is the unique identity-slice object. `FiberedCategoryOver.YonedaSlice.evaluation.{obj,map,fiberObj}` is the forward surface; `sectionOfCleavage.{obj,obj.toCartesianBasedFunctor,map.hom,unitIso,counitIso,quasiInverse,equivalence}` supplies the explicit-choice inverse and stable readouts. The chosen specialization mirrors its object/map and unit/counit naturality APIs. Slice `evaluationIso` and `sectionIso` separate explicit and chosen owners with `.hom/.inv.{val,naturality,restrict}` computations, each using the shared `Cleavage.Reindex.specifiedCompIsoApp`. `FiberedCategoryOver.Groupoids.YonedaSlice.representative.{unitIso,fiberObjIso}` retains the fixed groupoid-fibred representative required by base change. |
| Based-category wrapper instances | `Fibered/BasedCategory/{Basic,Fibered}` | `BasedCategory.ofFunctor` owns the neutral wrapper; `ofFunctor.projectionIsFibered` is the narrow canonical parent instance, while `InGroupoids/Cartesian` owns the stronger groupoid-fibred projection. Consumers import the property leaf instead of rebuilding a local instance. |
| Neutral based fiber action | `Fibered/BasedCategory/{Fiber,NaturalIso,Whiskering}` | `BasedFunctor.fiberFunctor.{obj.val,obj.sourceFiberObj,map.val,id,comp}` and `BasedNatTrans.fiber.{app,app.val,naturality,app.transport,id,comp}` expose the `1`- and `2`-cell action on strict fibers. `BasedNatIso.{toNatIso,ofComponents,fiber,whiskerLeft,whiskerRight}` owns the corresponding isomorphism constructors, components, transport, and identity/composition laws independently of any fibred-category subtype. |
| Bundled fibred morphism action | `Fibered/CategoryOver/Fiber/{Action,Cartesian,TwoCell}`; aggregate `Fibered/CategoryOver/Fiber` | `FiberedCategoryOver.{toBasedFunctor,toFunctor,fiberFunctor,fiberNatTrans,fiberHomFunctor}` specializes the neutral action and exposes object/map plus identity/composition computations. `toCartesianBasedFunctor` and `ofBasedFunctor` own the cartesian-preserving constructor bridge, while `toBasedNatTrans`, `toNatTrans`, `ofBasedNatTrans`, and `toBase` expose the complete `2`-cell and terminal-base surface. |
| Bundled composition and strict-slice actions | `Fibered/CategoryOver/Composition/Functor`, `Fibered/CategoryOver/Slice/{Extend,Restrict}/Functor` | `FiberedCategoryOver.comp.{map,map₂,functor}`, `StrictSlice.Extend.{map,map₂,functor}`, and `StrictSlice.Restrict.{map,map₂,functor}` expose the direct action. Each `map`/`map₂` owner supplies `id`, `comp`, whiskering, component extensionality, and packaged strict-pseudofunctor readouts; the implementation core remains private. |
| Cartesian based-functor property | `Fibered/CartesianBasedFunctor/{Property,Definition,Composition,Equivalence}`; aggregate `Fibered/CartesianBasedFunctor/Basic` | `BasedFunctor.PreservesStronglyCartesian` is the neutral property owner, with identity, composition, and equivalence stability. `CartesianBasedFunctor` is the thin bundled full-subcategory specialization; `homMk`/`toBasedNatTrans` have round-trip and identity/composition APIs, `id`/`comp` expose object/map computations, and `fiberFunctor.{id,comp}` reuses the neutral fiber action. |
| Forgetful refinement chain | `Fibered/{InSets,Groupoids,Setoids}/Forgetful`; exported by each domain aggregate | `FiberedCategoryOver.Sets.toGroupoids`, `FiberedCategoryOver.Setoids.{toGroupoids,toFibered}`, and `FiberedCategoryOver.Groupoids.toFibered` retain stronger projection instances after forgetting. The domain `Hom/{OneCell,TwoCell,Fiber,Equivalence}` leaves expose `.toBasedFunctor`, `.toFunctor`, `.toBasedNatTrans`, `.toNatTrans`, and fiber computations, so downstream code crosses refinement levels without unfolding full-subbicategory lifts or reading induced `.hom` fields. |
| Inertia pseudofunctors | `Inertia/Functoriality/{NatTrans,Comparison}`, `Fibered/Inertia/Functoriality/{Map,NatTrans,Comparison,Computations,StrongTrans/{Forget,IdentitySection}}` | `CategoryTheory.Inertia.{map,map₂,mapFunctor,mapIso,mapIdIso,mapCompIso}` owns the ordinary action and comparisons. `BasedCategory.Inertia.{map,map₂,mapFunctor,mapIso,mapIdIso,mapCompIso}` owns the based action and its vertical comparisons. Both comparison families expose `.app`, `.app.{hom,inv}.underlying`, and `.{hom,inv}.app`; lowercase `strictPseudofunctor.*` and `pseudofunctor.*` bridges include direct `map_id` and `map_comp`. Forgetful and identity-section strong transformations have independent focused leaves, while generic `Pseudofunctor.mapEquivalence` handles equivalences. |
| Relative-inertia action | `Fibered/Inertia/Functoriality/Relative/{Action/{Construction,Computations},Comparison,Pseudofunctor/{Construction,Computations},StrongTrans/{Forget,IdentitySection}/{Construction,Computations}}` | `BasedCategory.RelativeInertia.pseudoComma.{map,map₂,mapFunctor,mapIso,mapIdIso,mapCompIso,pseudofunctor}` owns the pseudo-comma action, its `2`-cell action, and coherence comparisons. Concrete action data, projection readouts, pseudofunctor coherence, packaging bridges, and forgetful/identity-section strong transformations are separate import layers. The identity-section construction itself is split into `StrongTrans/IdentitySection/Construction/{Component,StrongTrans}`: `Component` is the explicit comparison/naturality surface, while `StrongTrans` is the bundled coherence owner. The strong-transformation leaves intentionally specialize to `BasedCategory.{vS,max w vS}` so both pseudo-comma legs have a common universe; no uppercase role ladder or compatibility alias is retained. |
| Relative-to-absolute inertia comparison | `Fibered/Inertia/Functoriality/{Relative/ToInertia,Naturality}` | `BasedCategory.RelativeInertia.toInertia.naturalityIso.{component,hom.app,inv.app}` owns the neutral based comparison; `RelativeInertia.pseudoComma.toInertiaIso.{hom.app,inv.app,naturality,invNaturality}` specializes its components and both naturality directions to pseudo-comma arrows, with direct underlying-arrow and `IsHomLift` readouts. No flat-name compatibility aliases are retained. |
| Relative-inertia diagonal comparison | `Fibered/Inertia/DiagonalComparison/{Comparison/Construction/{Basic,Naturality,Computations},Inverse,Unit,Counit,Equivalence,RelativeDiagonal}` | `BasedFunctor.relativeDiagonal.{obj,map}` owns the diagonal projections. `Comparison/Construction/Basic` owns the neutral concrete object `BasedFunctor.RelativeInertia.diagonalComparisonObj`, `Naturality` assembles the bundled comparison and its `map.comm`/`map.naturality`, and `Computations` owns `.obj_eq` plus `.obj/.map/.aut` projections; `diagonalComparison.{inverse,unitIso,counitIso,quasiInverse}` owns the inverse and coherence data, with `diagonalComparison.isEquivalence` providing the canonical instance. |
| Fixed-owner relative-inertia comparison | `Fibered/Inertia/Projection/Fixed/{RelativeDiagonal,Comparison,Inverse,Equivalence}` | `FiberedCategoryOver.RelativeInertia.{relativeDiagonal,diagonalComparison,diagonalComparison.inverse,diagonalComparisonEquivalence}` specializes the neutral owner. Projection, preservation, and total/based readouts stay below the corresponding lowercase data owner. Equivalence unit/counit cells cross the fibred boundary through `toBasedNatTrans`/`toNatTrans`; unit components have explicit underlying-identity formulas, while counit components use the pseudo-pullback `base/fst/snd` projections. |
| Fixed groupoid-fibred relative-inertia comparison | `Fibered/Inertia/Groupoids/FixedPseudoPullback/{RelativeDiagonal,Comparison,Inverse,Equivalence}` | `FiberedCategoryOver.Groupoids.RelativeInertia.{relativeDiagonal,diagonalComparison,diagonalComparison.inverse,diagonalComparisonEquivalence}` provides the full-sub-bicategory specialization with matching lowercase computation paths and no compatibility aliases. The groupoid bridge uses `Groupoids.toBasedNatTrans`/`toNatTrans`, with the same unit and pseudo-pullback counit projection API as the generic fixed owner. |
| Fibred-inertia pseudofunctor specialization | `Fibered/Inertia/Cartesian/{Detection/{Relative,Absolute},Map/{Absolute/{Construction,Computations,Comparisons},Relative/{Construction,Computations}},NatTrans,Pseudofunctor/{Construction,Projections,Strict/{Action,Comparisons,Computations/TwoCell},Computations/{Action,TwoCell,Comparisons},StrongTrans/{Construction,Computations}}}` | `FiberedCategoryOver.Inertia.{map,map₂,mapFunctor,mapIso,mapIdIso,mapCompIso}` and `FiberedCategoryOver.RelativeInertia.{map,toInertia}` own reusable typed data and component formulas. Relative and absolute lift/cartesianness detection, the two cartesian actions, their computations, and the absolute identity/composition comparisons are separate leaves; pseudofunctor construction, projections, field bridges, packaged `2`-cell readouts, and object-level StrongTrans computations are likewise separate. Strict and ordinary action leaves expose direct based `map`, `map₂`, local-action, `map_id`, and `map_comp` readouts; comparison leaves expose `mapId/mapComp.{hom,inv}.toBasedNatTrans` and their `.app` components. |
| Fibred relative-inertia pseudofunctor | `Fibered/Inertia/Cartesian/Pseudofunctor/Relative/{Action/{Construction,Functoriality/Construction,Computations/{Map,TwoCell,Functoriality}},Construction,Projections,Computations/{Action,TwoCell,Comparison/{Identity,Composition}},ToBased/{Construction,Computations/{Action,Comparisons}}}` | `FiberedCategoryOver.RelativeInertia.pseudoComma.{toBased,map,map₂,mapFunctor,mapIso,basedPseudofunctor,objectLift,pseudofunctor}` owns the forgetful pseudo-comma bridge, direct fibred action, and two property lifts. `toBased.map.{cell,cellIso,cellIso.hom,cellIso.inv}` exposes the complete mapped-square comparison paste; focused action leaves expose map, `2`-cell component/naturality, hom-functor, map-isomorphism, and whiskering readouts independently. The separate comparison leaves provide `pseudofunctor.mapId/mapComp.{hom,inv}.{toBasedNatTrans,app,app.underlying}`, so clients do not unfold `BasedFunctorIso.lift`. Cartesian relative StrongTrans remains a separate feasibility question; the stable based StrongTrans owner is the non-Cartesian relative path above. |
| Groupoid/setoid inertia pseudofunctor calculations | `Fibered/{Groupoids,Setoids}/Hom/{OneCell,TwoCell,Fiber,Equivalence}`, `Fibered/Inertia/{Groupoids,Setoids}/Functoriality/{Construction,Computations/{Map,TwoCell,Functoriality},Comparison/{Identity,Composition}}`, `.../AbsolutePseudofunctor/{Projections,Computations}` | Matching `FiberedCategoryOver.{Groupoids,Setoids}.Inertia.{map,map₂,mapFunctor,mapIso,mapIdIso,mapCompIso}` owners are constructed directly from based inertia and the full-subbicategory hom constructors. Typed computation leaves expose object/map/automorphism/underlying-arrow, `2`-cell/naturality/extensionality, local-hom, and comparison readouts; the pseudofunctor leaves only identify packaged fields. `toBasedNatTrans`/`toNatTrans` are the semantic boundary, while generic `Pseudofunctor.mapEquivalence` is used directly. |
| Set-fibred inertia bridge | `Fibered/InSets/Hom`, `Fibered/Inertia/Sets/{Objects,AbsolutePseudofunctor/{Construction,Computations,Projections}}` | `FiberedCategoryOver.Sets.Hom` now has the same based-functor and based-natural-transformation projection/reconstruction API as Groupoids and Setoids. The Sets inertia computation leaf remains a bridge to neutral `BasedCategory.Inertia` (rather than a duplicate typed owner), with stable `map₂.toBasedNatTrans`, local-hom, and comparison-cell projections for downstream rewriting. |
| Groupoid/setoid relative-inertia functoriality | `Fibered/Inertia/{Groupoids,Setoids}/RelativeFunctoriality/{Map,Naturality,Stable}` | Both specializations directly own `FiberedCategoryOver.{Groupoids,Setoids}.RelativeInertia.{toInertia,map,forget,identitySection}`; `toInertia.naturalityIso.{hom,inv}` owns the two component directions. The setoid specialization additionally owns `forget.equivalence`. |
| Stable-universe inertia transformations | `Inertia/Functoriality/StrongTrans/{Forget,IdentitySection}`, `Fibered/Inertia/Functoriality/Relative/StrongTrans/{Forget,IdentitySection,ToInertia}/{Construction,Computations}`, `Fibered/Inertia/Cartesian/Stable/{Maps,StrongTrans}` | Ordinary based inertia, relative pseudo-comma inertia, and the cartesian specialization each own `forget.strongTrans` and `identitySection.strongTrans` at the layer where their endpoints live. `toInertia.strongTrans` is an explicit universe-changing comparison whose target is `(PseudoComma.fst).comp Inertia.pseudofunctor`; its component and naturality readouts are in the same focused leaves. Construction leaves own concrete components/coherence; computation leaves own `app` and naturality readouts. In the relative identity-section path, `Construction/Component` can be imported without coherence and `Construction/StrongTrans` adds only the bundled transformation. The stable forget/section API remains deliberately specialized to `BasedCategory.{vS,max w vS}`, while the universe-changing endpoint is advertised with its honest composite target. |
| Groupoid/setoid stable inertia transformations | `Fibered/Inertia/{Groupoids,Setoids}/AbsoluteTransformations/{Maps,StrongTrans}` | direct `FiberedCategoryOver.{Groupoids,Setoids}.Inertia.{forget,identitySection}` declarations own bundled maps, projections, and `1`-/`2`-cell naturality; coherent data lies at `forget.strongTrans` and `identitySection.strongTrans`, with setoid equivalences at `forget.{equivalence,pointwiseEquivalence,pseudofunctorEquivalence}` |
| Neutral pseudocone morphisms | `Bicategory/Limits/PseudoCone/Hom`; historical aggregate `Bicategory/Limits/Bilimit/PseudoCone` | `PseudoCone.{map,fac,homMk,facApp,facAppIso,map₂,hom₂Mk}` and the reduction/extensionality laws form the shape-independent morphism surface over `ColaxCostructuredArrow`. `PseudoCone` and `PseudoCone.IsBilimit` remain in `Bilimit.Basic`; transport and readable pseudopullback leaves import the neutral hom owner directly. |
| Readable walking-cospan normalization | `Bicategory/Limits/PseudoPullback/PseudoCone/{Construction,Computations,Bilimit}`; aggregate `PseudoPullback/PseudoCone` | `Construction` owns the explicit `toPseudoCone`/`ofPseudoCone` data, `Computations` owns vertex, generator, and round-trip readouts, and `Bilimit` alone adds the readable `PseudoPullbackCone.IsBilimit` property bridge. This keeps the Stacks 003O square data separate from the 003Q finality condition. |
| Bicategorical bilimit apex equivalences | `Bicategory/Limits/{Bilimit/Equivalence,Bilimit/Family/Equivalence,PseudoPullback/{PseudoCone,Bilimit/{Basic,Lift,Lift/Functoriality,Equivalence}}}`; see [`PseudoPullback/ARCHITECTURE.md`](Bicategory/Limits/PseudoPullback/ARCHITECTURE.md) | `PseudoPullbackCone.IsBilimit` is the public shape-level facade; only its definition mentions `toPseudoCone.IsBilimit`. `PseudoPullbackCone.toBilimitCone` and `BilimitCone.toPseudoPullbackCone` provide the generic/shape-specific bridge, including roundtrips and the canonical transferred `IsBilimit` instance. Downstream imports increase by strength from `Basic` through `Lift` and `Lift/Functoriality` to `Equivalence`. Direct `PseudoCone.apexEquivalence`, `BilimitConeFamily.apexEquivalence`, and `PseudoPullbackCone.apexEquivalence` owners expose maps, units, counits, and whole-cone comparisons; `PseudoPullbackCone.lift.hom` retains `map`, `fac`, `fstIso`, `sndIso`, `baseFac`, and `baseIso` computations; equivalence directions are `homComparisonIso` and `invComparisonIso`, with readable legs at `homFstIso`, `homSndIso`, `invFstIso`, and `invSndIso`. |
| Readable pseudopullback-cone morphisms | `Bicategory/Limits/PseudoPullback/Hom/{Basic,Construction,Computations,Functoriality,Bilimit}`; aggregate `PseudoPullback/Hom` | `PseudoPullbackCone.{map,fac,fstFac,sndFac,baseFac,fstIso,sndIso,baseIso,map₂}` is the basic projection surface. The central comparison is the `WalkingCospan.one` component of the same generic `PseudoCone.fac`, not a second datum. `homMk`/`hom₂Mk` and their computation/extensionality laws are separate leaves; `toPseudoConePseudofunctor` owns normalization and its biequivalence, while `isBiterminal_iff_isBilimit` is isolated in the property leaf. Every declaration keeps the generic `PseudoCone` semantics and no compatibility alias is introduced. |
| Bicategorical cospan transformations | `Bicategory/Limits/Cospan/Hom/{Basic,Construction,Computations}`; aggregate `Cospan/Hom` | `Cospan.Basic` owns `CospanTransform` and its semantic projections; `Hom.Basic` owns canonical `id`/`comp`, `Hom.Construction` owns the explicit five-input `CospanTransform.mk`, and `Hom.Computations` owns `mk_*`, `id_*`, `comp_*`, and `mk_components`. Focused consumers import only the required layer; the old `Hom` path is a pure aggregate. |
| Bicategorical cospan modifications | `Bicategory/Limits/Cospan/Modification/{Basic,Construction,Computations}`; aggregate `Cospan/Modification` | `Basic` owns the three vertex cells, both orientations of the two generator naturality equations, extensionality, identity, and vertical composition. `Construction` owns the explicit five-input `CospanTransform.Hom.mk`; `Computations` owns constructor and identity/composition readouts. The hom-category layer imports only `Basic`, while construction consumers select the stronger leaves directly. |
| Bicategorical cospan mapping | `Bicategory/Limits/Cospan/{Map/{Basic,Computations,Modification,Functoriality},Map/Coherence/{Construction,Computations},Map/Functoriality/{Identity,Composition}}`; aggregates `Cospan/Map` and `Map/Coherence` | `Map.Basic` owns concrete `CospanTransform.map` (`1`-cell action) and its explicit endpoint/comparison data; `Map.Computations` owns the five transformation readouts; `Map.Modification` owns the componentwise `CospanTransform.Hom.map` (`2`-cell action), component formulas, and identity/vertical-composition laws; `Map.Functoriality` assembles `map.functor`/`map.iso` and their object/morphism/component readouts. `Map.Coherence.Construction` owns `map.idIso`/`map.compIso`, while `Map.Coherence.Computations` owns their twelve endpoint-cell readouts. Nested `Functoriality/{Identity,Composition}` owns identity/composite-pseudofunctor comparisons. No flat compatibility aliases are retained. |
| Bicategorical cospan equivalences | `Bicategory/Limits/Cospan/Equivalence/{Basic,Components,Construction,Computations}`; aggregate `Cospan/Equivalence` | `CospanTransform.pointwiseEquivalence` owns the three vertex equivalences and comparison isomorphisms; `Components` exposes vertexwise inverse/unit/counit readouts, `Construction` owns `equivalenceOfComponents`/`pointwiseEquivalenceMk`/`equivalenceMk`, and `Computations` exposes endpoint and mate formulas. The two generating comparison cells are the complete concrete input, while inverse naturality/coherence are delegated to the generic pointwise-equivalence owner; the old root is a pure aggregate. |
| Pseudo-pullback change of cospan | `Bicategory/Limits/PseudoPullback/ChangeCospan/{Presentation/{Construction,Computations},Hom/{Construction,Computations},Modification/{Construction,Functoriality,Computations},TransformationFunctor/{Construction,Computations},Pseudofunctor/{Basic,Computations,Modification/{Construction/{Component,StrongTrans},Computations/{Action,StrongTrans}}},Functoriality/{Identity,Composition}}`; aggregates remain at the unsuffixed paths | `Presentation` is the sole readable/generic comparison owner, with its comparison at `changeCospan.presentation.modification.iso`. `Hom.Construction` owns `changeCospan.fac/map/map₂` using neutral `PseudoPullback.Hom.Construction`; `Hom.Computations` adds six component/apex readouts. The ordinary `changeCospan.modification.{map,naturality,strongTrans}` action has separate concrete, functoriality, and computation leaves. `changeCospan.transformation.functor` packages that action at the hom-category level and `.iso` exposes the invertible case. `Pseudofunctor.Basic/Computations` owns the readable action and field readouts, while `Pseudofunctor/Modification` owns the contravariant strong-transformation action on cospan modifications, with component/coherence and action/strong-trans readouts physically separated. Identity/composition comparisons remain in the focused `Functoriality` leaves. This keeps 003O square data separate from 003Q finality and makes constructor-only downstream imports small. |
| Induced-bicategory isomorphisms | `Bicategory/InducedBicategory/Iso` | mathlib's `Bicategory.InducedBicategory.isoMk` remains the unique data constructor; `IsoMk.Hom.hom` and `IsoMk.Inv.hom` are generic ambient-cell readouts shared by Sets, Setoids, Groupoids, and every later induced bicategory |
| Inertia cartesian detection | `Fibered/Inertia/Cartesian/Detection` | `RelativeInertia.Detection.{HomLift,StronglyCartesian,Automorphism}` and `BasedCategory.Inertia.Detection.{HomLift,StronglyCartesian,Preservation}` separate detection equivalences, reflection, and preservation without flat compatibility aliases |
| Inertia projection fibredness | `Fibered/Inertia/Projection/Fiberedness` | `RelativeInertia.Projection.Fibered.{ofCartesian,self}` owns the neutral property-level result; `BasedCategory.Inertia.Projection.Fibered.self` and `FiberedCategoryOver.RelativeInertia.Projection.Fibered.ofHom` give matching explicit specializations while typeclass instances remain directly available to inference |
| Groupoid/setoid inertia closure | `Fibered/Inertia/{Groupoids,Setoids}/Closure` | direct `RelativeInertia.Projection.{Groupoids,Setoids}` and `RelativeInertia.Forget.Equivalence` owners provide closure and forgetful-equivalence criteria; based and bundled specializations mirror the same paths, and their instances remain directly available to typeclass inference |
| Relative-inertia square | `Fibered/Inertia/Square/{Routes,Comparison,Bilimit}` | `BasedCategory.RelativeInertia.Square.{toTarget,viaTarget,viaSource,comparisonIso,cone,cone.isBilimit}` is the direct reusable surface. Route computations live below `.toFunctor/.obj/.aut/.hom`, the comparison below `comparisonIso.{app,hom.app,inv.app}` with underlying arrows at `.app.{hom,inv}.underlying`, and the cone below `cone.{pt,fst,snd,iso}`; there are no uppercase `Route`/`Comparison`/`Bilimit` declaration layers. The bilimit theorem is universe-polymorphic inside one homogeneous based-category bicategory; no bridge for independently sized source and target is currently exported. |
| Selected-cleavage core | `Fibered/ChosenCleavage/Basic/Core` | `Functor.Chosen.{reindex,reindexObj,reindexMap,cartesianHom,cartesianFactor,verticalTarget,verticalFactor}` directly owns selected reindexing and its universal factorization data |
| Explicit-cleavage standard reindexing | `Fibered/Cleavage/Basic/Reindex/{Lift,Factorization,Functor}`; aggregate `Fibered/Cleavage/Basic/Reindex` | `Functor.Cleavage.reindexObj.{val,property}` and `cartesianHom.{isStronglyCartesian,isHomLift,map}` own chosen lifts; `cartesianFactor.{isHomLift,fac,unique,existsUnique}`, `cartesianHom.{hom_ext,ext}`, and `verticalFactor.{val,fac,unique,existsUnique,isIso_iff_isStronglyCartesian}` own factorization; `reindexMap.{isHomLift,fac,unique,existsUnique,id,comp}` and `reindex.{obj,map,map_fac,map_unique}` expose the functor without unfolding choice data |
| Co-Grothendieck based action | `Fibered/CoGrothendieck/{Basic,Map2,Computations,Realization}` | `toFibered.p` and `mapOver.{toBasedFunctor,toFunctor,comm,id,comp}` expose the bundled boundary. `map₂App`, `map₂Based`, and `map₂Over` place component, naturality, lift, identity, and composition formulas below the corresponding data owner; `mapBasedHomFunctor.{obj,map}` and `.map.app` own the local action. The global strict action is `realization`, with `realization.{obj,map,map₂,mapFunctor}`, `realization.map.{id,comp}`, and `realizationHomFunctor.{obj,map}` as its complete computation surface. |
| Strict co-Grothendieck models | `Fibered/CoGrothendieck/Strict/{SplitCleavage,Comparison,Recognition}`; aggregate `Fibered/CoGrothendieck/Strict` | `Functor.SplitCleavage.CoGrothendieck.{functor,inverse}` own both directions of the explicit strict comparison; `functor.obj.{base,fiber,fiber.val}` and `functor.map.{base,fiber,fiber.val,fiber.fac}` expose forward computations, `inverse.{obj,map}` exposes the reverse computations, and `StrictIso.{apply,hom,inv.toFunctor,inv.obj,inv.map}` supplies stable strict-isomorphism readouts without leaking private assembly terms |
| Chosen-cleavage reindexing | `Fibered/ChosenCleavage/Basic/{Composition,Coherence}` | `Functor.Chosen.Reindex.{idIsoApp,compIsoApp,congrIsoApp,specifiedCompIsoApp}` and `Reindex.eqId.{isoApp,iso,compIsoApp}` directly provide component, factorization, naturality, pentagon, cancellation, and base-congruence readouts below each datum owner |
| Selected reindexing-map comparisons | `Fibered/ChosenCleavage/Morphism/{Reindex,Reindex/Calculus,Reindex/PullHom,Naturality}` | `FiberedCategoryOver.Reindex.{mapIso,natIso,pseudonaturalityIso}` directly owns comparison maps, cartesian factorization, composition/conjugation calculus, and ordinary/map-presented naturality. Bundled specializations consistently use `X.chosenCleavage`, the named choice boundary backed by the fibredness witness stored in `X`. |
| Explicit-cleavage reindexing-map comparisons | `Fibered/CartesianBasedFunctor/Reindex/MapIso/{Basic,Naturality,Coherence}`, `Reindex/NatIso`; aggregate `Fibered/CartesianBasedFunctor/Reindex` | `CartesianBasedFunctor.Reindex.mapIso` is the neutral upstream datum for arbitrary cartesian based functors. Its lowercase `.hom`, `.inv`, `.comp`, `.specifiedComp`, `.conjugation`, and `.pullHom` namespaces carry the fine-grained laws, while `Reindex.natIso.{hom,inv}.app` gives the bundled comparison; no compatibility aliases remain. |
| Universe-polymorphic cartesian Yoneda | `Fibered/CartesianBasedFunctor/YonedaEvaluation/{Basic,Explicit,Chosen}`; aggregate `Fibered/CartesianBasedFunctor/YonedaEvaluation` | `CartesianBasedFunctor.Yoneda.{hom,evaluation}` is the neutral identity-slice owner. `sectionOfCleavage`, `unitIso`, `counitIso`, `quasiInverse`, and `equivalence` expose explicit choice data with object/map/component/naturality computations; `Chosen` contains only the canonical fibredness specialization. |
| Universe-polymorphic cartesian Hom-categories | `Fibered/CartesianBasedFunctor/{Basic,Precomposition,Postcomposition}` | `CartesianBasedFunctor p q` is the full subcategory of based functors satisfying `PreservesStronglyCartesian`, so vertical based transformations and their category structure are inherited canonically; `ofBasedFunctor`, `forget`, and `homMk` expose the construction. Heterogeneous `precomp` and `postcomp` provide symmetric left/right Hom-actions with `.{obj,map.hom,map.toNatTrans,map.app,id,comp,isEquivalence}` readouts without forcing owner universes to agree. |
| Universe-polymorphic Hom-presheaf action | `Fibered/CartesianBasedFunctor/HomPresheaf` | `CartesianBasedFunctor.HomPresheaf.Explicit.map.{app,app.apply,isIso_of_fiberwiseFullyFaithful,isIso_of_isEquivalence}` acts between minimally universe-lifted Hom-presheaves for supplied cleavages. `Chosen.map` is the actual fibredness-selected specialization with the same API; construction-level component and naturality helpers remain private. |
| Bundled Hom-presheaf action | `Fibered/CategoryOver/HomPresheaf/{Basic,Naturality,Reindex}` with thin `Fibered/CategoryOver/HomPresheaf` aggregate | `FiberedCategoryOver.Hom.presheafHomMap` is the unique data owner. Its `.app`, `.app.apply`, `.app.identity`, `.id`, and `.comp` computations support direct rewriting; `.natural`, `.endpoints.iso`, `.ownerIso`, `.fullyFaithful_iff_isIso`, and `.isIso_of_isEquivalence` own invariance and detection. `Functor.FiberPseudofunctor.PresheafHom.reindexEquiv.{apply,symm.apply,isIso_iff,symm.isIso_iff}` isolates generic selected-reindexing transport, while bundled target and extension surfaces use `X.chosenCleavage`. |
| Indexed cartesian-functor actions | `Fibered/CartesianBasedFunctor/IndexedFunctor/{Basic,Chosen,Comparison,FiberedCategoryOver}` | `CartesianBasedFunctor.Indexed.{explicit,chosen}.functor`, `Functor.Cleavage.Indexed.comparison`, and `FiberedCategoryOver.Indexed.{functor,cell,homFunctor}` directly own indexed functors, components, naturality, map transport, coherence, transformations, and fiberwise properties without role-layer or flat `fiberIndexedFunctor*` aliases |
| Descent-data transport | `Fibered/CartesianBasedFunctor/DescentData/{Explicit,Chosen,ChangeCleavage,PullFunctor,FiberedCategoryOver}` | `CartesianBasedFunctor.Descent.{Explicit,Chosen,PullFunctor}`, `Functor.Cleavage.Descent.Change`, and `FiberedCategoryOver.Descent.{Cover,PullFunctor}` directly own construction, object/map/cell computations, canonical-descent and family-pullback comparisons, hom equivalences, and prestack/stack criteria |
| Coverwise descent | `Fibered/CategoryOver/CoverDescent`; stack specialization `Fibered/Stack/Coverwise` | `GrothendieckTopology.Cover.Descent.functor` names the fixed-cover descent functor without a stack assumption. Its `hom`, `map_hom`, `eq_hom_iff`, componentwise extensionality, unique-preimage, component, and `hom_isIso` API owns all Full/Faithful consequences. `IsStack.OnSite.Descent` only supplies `isStackFor_iff` and the coverwise equivalence instance, while `IsStack.OnSite.iff_coverwise` owns the global characterization. |
| Selected fiber pseudofunctor | `Fibered/ChosenCleavage/Pseudofunctor{,/PullHom}` | `Functor.fiberPseudofunctor` is the direct default-choice construction; `Functor.FiberPseudofunctor.{obj,map,mapIso,mapIdOp,mapId,mapCompOp,mapComp,mapCompOp',pullHom}` mirrors the explicit-cleavage API for reindexing, identity, composition, specified-composite, and pull-hom computations without uppercase role ladders |
| Explicit-cleavage fiber pseudofunctor | `Fibered/Cleavage/Pseudofunctor/{Coherence,Construction,Computations/{Action,Identity,Composition}}` with thin aggregates | `Functor.Cleavage.toPseudofunctor` owns the choice-free construction; object/map/`2`-cell coherence lives below `toPseudofunctor.{obj,map,map₂}`, the reindexing comparison at `toPseudofunctor.mapIso.{hom,inv}.app`, and identity/composition comparisons have whole `Cat.Hom.toNatIso` readouts before their component formulas at `toPseudofunctor.{mapIdOp,mapId,mapCompOp,mapComp,mapCompOp'}`, including specified-composite factorization below `.fac`. |
| Local-equality quotients | `Fibered/Cleavage/LocalEquality`, `Fibered/CategoryOver/LocalEquality` | `Functor.Cleavage.LocalEquality` owns the cleavage-explicit relation and canonical mathlib quotient. `locallyEqual.of_comp_right_stronglyCartesian` is the cancellation API, while `QuotientTotal.eq_of_cover_comp_stronglyCartesian` and `QuotientTotal.fiberHom.eq_of_cover_comp_stronglyCartesian` expose total and fiberwise cover detection. `FiberedCategoryOver.LocalEquality` specializes the same data directly along `X.chosenCleavage`; no second cleavage alias or quotient owner is introduced. |
| Local Hom presheaves | `Fibered/HomPresheaf` | direct `Functor.LocalHom.Presheaf.{apply,Identity.equiv,ULift.apply,ULift.Restriction.down}` declarations separate the local Hom construction, identity-slice evaluation, and universe-lifted restriction computation; no flat compatibility aliases are retained |
| Based hom-category composition actions | `Fibered/BasedCategory/{Precomposition,Postcomposition,Equivalence/{Precomposition,Postcomposition}}` | `BasedCategory.{precomposition,postcomposition}.{obj,map,id,comp}` provides the heterogeneous left/right actions, with functor laws at `.map.{id,comp}` and equivalence transport at `.{isEquivalence_of_quasiInverse,isEquivalence}`; `BasedCategory.overMap.{toFunctor,id,comp}` owns canonical slice change, and no flat compatibility aliases are retained |
| Two-dimensional Yoneda strictification | `Fibered/BasedCategory/Yoneda/{Basic,Equivalence}`, explicit inverse leaves `Yoneda/Section/{Construction,Naturality,Equivalence}`, with thin `Yoneda/Section` and `Yoneda` aggregates; `Fibered/Groupoids/TwoYoneda/{Presheaf,SplitModel,Comparison/{Construction,Equivalence}}` with thin `Comparison` and `TwoYoneda` aggregates | `BasedCategory.Yoneda.evaluation.{obj,map}` is choice-free, and `evaluation.isEquivalence` is the narrow 004B property owner. `sectionOfCleavage.{obj,map,unitIso,counitIso,quasiInverse,equivalence}` separately owns the cleavage-selected inverse, both naturality orientations, component computations, and stable packaging readouts. `TwoYoneda.map.{obj,hom,id,comp}` owns restriction, `presheaf.{obj,map,isGroupoid}` exposes the Cat-valued boundary, and `splitModel` owns the split groupoid model. `Comparison.Construction` exposes `splitToOriginal.{comm,obj,map}` without leaking private co-Grothendieck assembly; `Comparison.Equivalence` owns `splitToOriginal.{fiberFunctor_isEquivalence,isEquivalence,equivalence.{hom,inv,unit,counit}}`, matching the fiberwise-to-total passage of 076J. |
| Isomorphism two-fibre products | `Fibered/YonedaEvaluation/TwoFibreProduct/Isomorphism`; collapse leaves `Isomorphism/Collapse/{Forward,Inverse,Computations,Unit,Counit,Equivalence,PresheafIso}` with aggregate `Isomorphism/Collapse` | `FiberedCategoryOver.TwoFibreProduct.Isomorphism` owns the literal source, projections, canonical discrete fibration, and `presheafULift.fiberObjectIso` with pointwise forward/inverse formulas. Its deterministic comparison `collapse` exposes `isomSection`, `element`, `inverse`, and only semantic object/map computations; ordinary functor assembly is private. `collapse.{unitComponent,counitComponent,unitIso,counitIso,quasiInverse,equivalence,sourcePresheafIso}` retains explicit coherence and both canonical/explicit-quasi-inverse presheaf components without forcing downstream imports of every layer. See `Fibered/YonedaEvaluation/TwoFibreProduct/ARCHITECTURE.md` for the semantic and universe rationale. |
| Pushforward construction and transport | `Fibered/Pushforward`, `Fibered/Pushforward/{Map,Map/{Fibered,TwoCell},Pseudofunctor,Equivalence,Cartesian,SourcePrecomposition,InGroupoids}` | `Functor.{pushforwardSource,pushforwardFractions,pushforward,pushforwardProjection}` owns the localization model; `pushforwardFractions.mem_iff`, `Pushforward.Q.{compProjection,compPushforwardProjection}`, and `FiberedCategoryOver.pushforward.p` expose its boundary. `Functor.Pushforward.{sourceMap,map,mapCanonical,map₂}` carries cartesian maps and natural transformations through localization. The bundled layer provides `FiberedCategoryOver.Pushforward.{mapCanonical,map₂,mapFunctor,pseudofunctor}` for a fixed base functor `u`, with direct object/map/`2`-cell/identity/composition readouts and `pseudofunctor.mapEquivalence` for equivalence transport. `Pushforward.Q.map.isStronglyCartesian.iffSnd` is the reusable cartesian criterion; `Pushforward.Source.{precomposeObj,precomposeHom,precomposeFactor}` supplies the raw lift and factorization API; `FiberedCategoryOver.Groupoids.pushforward` is only the groupoid-fibred specialization. |
| Pushforward-pullback Hom action | `Fibered/Pushforward/Unit`, `Fibered/Pushforward/Hom/{Precompose,Cartesian,Fibered}`; aggregate `Fibered/Pushforward/Hom` | `Functor.Pushforward.{Prelocalized,Unit}.functor.{obj,map}` owns the canonical unit and its computations. Its projection API is `Prelocalized.functor.compSourceProjection`, `Prelocalized.projectionIso.naturality`, `Unit.functor.compProjection`, and `Unit.functor.compPushforwardProjection`. `Hom.Precompose` owns the ordinary based-functor comparison; `Pushforward.CartesianHom.{obj,map,functor}` in `Hom.Cartesian` is the universe-polymorphic cartesian restriction with independent source and target total universes, and `CartesianHom.functor.isEquivalence` is the neutral equivalence owner. `Hom.Fibered` contains only the stable-universe specialization `Pushforward.{Hom,homFunctor}` through `FiberedCategoryOver.CartesianHom.{fromHom,toHom}`. |
| Stack inverse-image comparison and Hom action | `Fibered/Stack/Stackification/Pushforward/{Pullback,Map}`, `Fibered/Stack/InverseImage/Comparison/Cartesian/{Pullback,MapHom}`, and fixed companions below `Fibered/Stack/InverseImage/Comparison` | `CartesianBasedFunctor.PushforwardHom.pullbackComparison` and `mapFunctor` are the neutral heterogeneous owners; the latter takes an explicit Hom quasi-inverse and exposes `.{obj,map,comparisonIso,choiceIso,isEquivalence}`. `StackOver.InverseImage.Cartesian.{pullbackComparison,mapHom}` specializes only the explicit fields of chosen inverse-image stacks while retaining independent source/target universes. Root `StackOver.InverseImage.{pullbackComparison,mapHom}` declarations are fixed-universe bundled or lower-level explicit-choice companions, not the canonical owner. |
| Stack inverse-image pseudofunctor | `Fibered/Stack/InverseImage/Pseudofunctor/{Choice,Coherence,Construction,Computations,Comparison,LocalEquivalence}`; aggregate `Fibered/Stack/InverseImage/Pseudofunctor` | `StackOver.InverseImage.CoherentPseudofunctorChoice` is the explicit owner of the genuinely noncanonical objectwise inverse images, Hom quasi-inverses, and coherence isomorphisms. `choice.pseudofunctor.{obj,map,map₂,mapId,mapComp}` and the comparison leaf provide stable readouts without exposing assembly terms; `pseudofunctor.isLocallyEquivalence` supplies the property-level endpoint under the site hypotheses. No default global choice is manufactured from mere existence. |
| Full-subcategory stack criterion | `Fibered/FullSubcategory/{Fiber,Stack}` | `ObjectProperty.fiber` is the neutral fibrewise property owner. `ObjectProperty.IsStableUnder.{CartesianPullback,Pullback}` separates choice-free cartesian stability from a selected-cleavage presentation, with `cartesianPullback_iff_pullback` as the bridge; `IsFiberwiseLocal` and `FullSubcategory.{isFibered,isStackOnSite}` then package the reusable stack criterion without retaining descent-presentation scaffolding. |
| Bundled stack hierarchy | `Fibered/Stack/{InGroupoidsOver,InSetoidsOver,InSetsOver}` | `StackOver.{Groupoids,Setoids,Sets}` are nested full subbicategories with direct forgetful views, `setoidsEquiv`/`setsEquiv` Hom equivalences, canonical isomorphism lifts, ordinary forgetful functors, and both typeclass-based `ofProjection` and theorem-valued `ofProjectionWith` constructors; the strongest available fibre owner should be constructed first. |
| Stack-over morphism views and equivalence | `Fibered/Stack/Over/{Basic,Hom,Equivalence}` | `StackOver.Hom.{toMor,toBasedFunctor,toFunctor,fiberFunctor,toMorIso}` is the neutral ambient/based projection owner. `StackOver.Hom.IsEquivalence` is explicitly `BasedFunctor.IsEquivalence` on `toMor F`, and `Equivalence.{asEquivalenceOf,toOnHom,ofOnHom}` packages that same fixed-morphism property through the full subbicategory; no ordinary `Functor.IsEquivalence` coercion or duplicate stack-level predicate is used. |
| Stack localization over a slice | `Fibered/Stack/Slice/{Basic,Presentation/{Construction,Computations,Equivalence},ExtendRestrict/{Construction,Equivalence},Equivalence/{Construction,Computations}}` with thin aggregates | `StackOver.Localization.{Localized,OverSlice,StackSlice}` are the three presentations. `Extend.functor` and `Restrict.functor` own the topology-aware action; `StackSlice.toOverSlice` and `OverSlice.toStackSlice` own presentation change; `Localized.toStackSlice` and `StackSlice.toLocalized` own the direct equivalence. Object, `1`-cell, and `2`-cell readouts live below `.obj`, `.map`, and `.map₂`, including structural fields at `.obj.{obj,hom}` and underlying cells at `.{map,map₂}.hom`; weak inverses and biequivalence instances are independently importable. |
| Sheaf and stack-in-sets presentations | `Bicategory/FullSubbicategory/Restriction`, `Fibered/Stack/InSetsOver/Restriction`, `Fibered/Stack/CategoryOfElements` | `ObjectProperty.FullSubbicategory.categoryEquivalence` compares ordinary and locally discrete full-subcategory presentations, while `Equivalence.restrictFullSubbicategory` restricts an existing equivalence by an object property. `StackOver.Sets.Restrict.equivalence` identifies the direct and nested stack owners, and `StackOver.Sets.sheafEquivalence` is the final functorial comparison. `SheafEquivalence.directEquivalence.{functor,inverse}.{obj,map}` and `sheafEquivalence.{toStack,toSheaf}.{obj,map}` expose its category-of-elements and straightening computations. |
| Canonical associated stack refinements | `Fibered/Stack/{StronglyCartesianSubcategory,InSetoids/FiberIsoClassPresheaf}` | `StackOver.associatedGroupoid` bundles the strongly-cartesian wide subcategory; `StackOver.Setoids.associatedSets` bundles the category of elements of fibrewise isomorphism classes, and `toAssociatedSets` is its canonical equivalence comparison without choosing representatives |
| Stackification universal property | `Fibered/Stack/{Stackification,Stackification/Existence,InGroupoidsOver/Stackification,Hom/Precomposition/Stackification}` | `CartesianBasedFunctor.IsStackification.{lift,liftIsoUnique,precomp_isEquivalence}` is the universe-polymorphic predicate and universal-property owner; `Functor.IsFibered.Stackification.existsOverSite` and `Functor.IsFibered.InGroupoids.Stackification.existsOverSite` take the site explicitly and permit the target universe enlargement required by construction. Fixed `FiberedCategoryOver.Hom` predicates and local-equivalence theorems remain saturated bicategorical companions. |
| Gerbe morphisms and base change | `Fibered/CartesianBasedFunctor/{GerbeMorphism,HomPresheaf/LocallySurjective}`, `Fibered/PseudoPullback/GerbeMorphism`, `Fibered/Gerbe/{Over,BaseChange}` | Heterogeneous `CartesianBasedFunctor.IsGerbeMorphism` owns local essential surjectivity plus Homwise local surjectivity. The explicit pseudo-pullback owner provides base-change and detection before fixed-universe bicategorical transport; `FiberedCategoryOver` and `StackOver.Groupoids` are thin specializations. |
| Bands of abelian gerbes | `Fibered/Gerbe/Band` | `Band.Comparison` retains raw comparison data for prestacks, while neutral `Band.Choice` packages an explicit sheaf/comparison pair; `IsBand` and `Choice.isBand` add the gerbe predicate only at the specialization layer. `Comparison.compatibleIso`/`compatibleIso_spec`/`compatibleIso_unique` and `Choice.comparisonIso*` expose choice independence, while `IsGerbe.bandChoice` is a documented noncanonical convenience boundary. |
| Inherited precoverages and topoi | `Fibered/InheritedPrecoverage/{Basic,Morphism,Projection}`, `Fibered/InheritedTopology/{Precoverage,Morphism,Projection}`, `Sites/Descent/Precoverage` | `Precoverage.stronglyCartesianLift` is the intersection of the strongly-cartesian morphism-property precoverage with the pullback of the selected base precoverage; `stronglyCartesianTopology` generates its topology. `Precoverage.StronglyCartesianLift` owns presieve and coverwise functoriality, while `CartesianBasedFunctor.Inherited` owns the induced topology and topos API. The `J.toPrecoverage` declarations are non-instance compatibility specializations. |
| Inherited topology on groupoid fibrations | `Fibered/InheritedTopology/{Projection,InGroupoids}` | `Projection` owns continuity, cocontinuity, and `coverPreserving` for arbitrary fibred projections; `InGroupoids` owns saturated-precoverage continuity, the slice morphism of sites, and `inheritedTopology.overPost.covering_iff` |
| Selected fiber strong transformations | `Fibered/ChosenCleavage/Morphism/{StrongTransformation,StrongTransformation/HomFunctor,Modification}` | `FiberedCategoryOver.{strongTrans,strongTrans₂,strongTransMap,strongTransHom}` are the direct transformation, modification, hom-map, and hom-functor data owners. Their lowercase `.app`, `.naturality`, `.reindex`, `.ext`, `.id`, `.comp`, and `.map` APIs expose the corresponding computations without role-wrapper namespaces. |
| Canonical slice fibrations | `Fibered/InSets/Slice` | `FiberedCategoryOver.Sets.slice` is the strongest concrete owner, while `FiberedCategoryOver.Groupoids.slice` is its canonical forgetful view; `.total`, `.p`, and `.toGroupoids` expose the deterministic data without importing representability properties |
| Discrete fibrations and strict reindexing | `Fibered/DiscreteFibration/{Basic,Reindex,Fibers,Slice}`; aggregate `Fibered/DiscreteFibration` | `Functor.HomLift` and `Functor.IsDiscreteFibration` own unique varying-domain lifts; `lift.{isHomLift,eq,domain_eq,map,isStronglyCartesian}` and `Functor.IsHomLift.isStronglyCartesian` expose the lift API, `reindexObj.{val,property,eq_of_isHomLift,id,comp}` and `cartesianHom.{isStronglyCartesian,isHomLift,map,eq_of_isHomLift,id,comp}` own strict transport-aware reindexing, `Fibers` owns the groupoid/discrete-fiber characterizations, and `Slice` owns the explicit `Over.ForgetLift` construction |
| Discrete Grothendieck equivalence | `Fibered/DiscreteFibration/PresheafEquivalence/{OfPresheaf,ToPresheaf,FiberObject/{Basic,Map,Evaluation,StrictIso,Equivalence},Equivalence/{Presheaf,Fibration,QuasiInverse,Instances}}`; focused and top-level aggregates retain the unsuffixed module paths | `ofPresheaf.obj.{p,total}` and `ofPresheaf.map.toFunctor.{obj,map_apply}` expose the category-of-elements action; `toPresheaf.{obj,map.{app,app_apply,reindexObj}}` exposes straightening. `fiberObjectPresheaf.{obj,map_apply,map_eq_reindex,cartesianHom,tautologicalSection}` owns intrinsic restriction data, while `PresheafEquivalence.{ofIso,toIso,toObjIso,ofObjIso}` and the focused quasi-inverse leaves expose explicit comparisons below `.hom.app`/`.inv.app`; `ofPresheaf.isEquivalence` and `toPresheaf.isEquivalence` remain the canonical inference endpoints. |
| Representable fibred groupoids | `Fibered/Representable/{Slice,Setoids,Slice/Map,Slice/FullyFaithful,Presentation}`; aggregate `Fibered/Representable/SliceMorphisms` | `IsRepresentable.{iff_exists_equivalence,eq_equivalenceClosure}` owns the equivalence-invariant property over the neutral canonical slice; `overMap.*` and `slice.pullback.*` own slice change, `slice.{functor,eval,evalEquiv}`, `slice.eval.{functor,desc}`, and `slice.functor.fullyFaithful` own terminal evaluation and full faithfulness, and `Presentation.{map,recover,homEquiv}` owns reconstruction; `SliceMorphisms` is a stable aggregate and retains no flat compatibility aliases |
| Representable slice stacks | `Fibered/Representable/Stack` | `Over.representableStack` packages the neutral `FiberedCategoryOver.Sets.slice` as `StackOver.Sets` under the representable-sheaf condition, with `.toSets`, `.toGroupoids`, `.stack`, and projection readouts as forgetful views rather than parallel constructions |
| Groupoid-fibred slice base change | `Fibered/Groupoids/SliceBaseChange` | `FiberedCategoryOver.Groupoids.baseChange` owns the bundled pseudo-pullback along `G : slice U ⟶ Y`; `baseChange.overBase` handles a heterogeneous based slice leg while keeping base `Over U`. Both expose `.total` and `.p`, so relative representability, fiber-class, and stack layers consume neutral data without depending on one another |
| Groupoid-fibred diagonals | `Fibered/Groupoids/Diagonal/{Construction,Computations,Equivalence}` (aggregate `Diagonal`) | `FiberedCategoryOver.Groupoids.Hom.diagonal F` is the generic diagonal into the self two-fibre product; `Construction` owns its universal lift and comparison/projection isomorphisms, `Computations` owns the vertex readouts, and `Equivalence` states the fibrewise/full-faithfulness criteria using the fixed-morphism property `BasedFunctor.IsEquivalence (toBasedFunctor (Hom.diagonal F))`. `FiberedCategoryOver.Groupoids.diagonal X` is the bundled base-projection specialization used by relative representability. |
| Bicategorical homotopy category | `Bicategory/Zigzag`, `Bicategory/HomotopyCategory/{Category,Equivalence,Quotient,Map,Universal}`; aggregate `Bicategory/HomotopyCategory` | `Bicategory.Zigzag` owns composition stability independently; `Bicategory.HomotopyCategory` owns homwise `π₀`: `mkHom.{eq_iff_zigzag,eq_of_zigzag,eq_of_hom,id,comp,surjective,induction}` is the represented-arrow API, `isoOfEquivalence` compares equivalent objects, `quotient.{obj,map,map₂,mapId,mapComp}` is the locally discrete projection, `lift.{obj,mkHom,fac,unique,quotient}` is descent to a category, `map.{obj,mkHom,quotient,id,comp}` is functoriality between homotopy categories, and `functorEquiv.{apply,symm_apply}` states the object-level factorization equivalence; the root is a stable aggregate |
| Pseudofunctor local properties and weak inverses | `Bicategory/{LocalProperties,Biequivalence}`, `Bicategory/Pseudofunctor/WeakInverse/{Basic,Choice/{Construction,Comparison/{Left,Right},Computations/*,Equivalence}}` with thin aggregates | `Pseudofunctor.{IsLocallyFullyFaithful,IsLocallyEquivalence,EssSurj,IsBiequivalence}` are the property owners. `WeakInverse` retains explicitly supplied two-sided equivalence data, while `chosenInverse`, `ChosenInverse.{mapImage.transport,mapImage.natIso,mapImage.iso,leftEquivalence,rightEquivalence}`, and `chosenWeakInverse` construct it from a biequivalence without hiding object, `1`-cell, `2`-cell, or comparison data. Computations are available below the owning paths, including `chosenInverse.{obj,mapFunctor,map,map₂,mapId,mapComp}`, `mapImage.iso.{hom,inv}.naturality`, both comparison transformations and their inverse naturality, all component/modification readouts, and `chosenWeakInverse.{left,right}`; `chosenInverse.isBiequivalence` is the inference endpoint. |
| Concrete filtered-colimit families and comparisons | aggregate `Limits/Colimit/Concrete`; leaves `Limits/Colimit/Concrete/{Basic,Finite,Comparison}` | `IsColimit.exists_ι_preimage` works for an arbitrary preserved colimit cocone. `IsColimit.rep_eq_iff_exists` handles the common single-equality case directly; its finite-family companions choose one common stage or one common pair of transition maps for a `Finite`-indexed family. `IsColimit.desc_{injective,surjective,bijective}_of_*` and their `colimit.desc_*` specializations turn injective and jointly-surjective target legs into properties of the comparison map. Canonical-colimit companions avoid cocone plumbing. Finite cocones and finite wide spans themselves remain owned by Mathlib's `IsFiltered.cocone` and `IsFiltered.wideSpan`, rather than being rewrapped. |
| Colimits by connected components | `Limits/Colimit/ConnectedComponents/{Basic,Comparison}`; aggregate `Limits/Colimit/ConnectedComponents` | For an arbitrary original diagram `F : J ⥤ C`, `componentColimitCocone` explicitly assembles the colimits of `ConnectedComponents.ι q ⋙ F` through their coproduct, with `desc`, `fac`, `uniq`, and `isColimit`. `componentColimitIso.{ι_hom,ι_inv,colimMap,hom_naturality,inv_naturality}` compares this model with a chosen total colimit and computes maps without making clients reindex along `decomposedEquiv` or require shape-wide colimit instances. |
| Setoid fibrewise components | `Fibered/Setoids/Components/{Map,Presheaf,Grothendieck,Equivalence,PseudoPullback}`; aggregate `Fibered/Setoids/Components` | `Map` owns `componentsMap` and its `2`-cell invariance; `Presheaf` owns homotopy descent and its object/map/`2`-cell/identity/composition computations; `Grothendieck` owns the set-fibred pseudofunctor, ordinary functor, and concrete `mapHom.{toFunctor,obj,obj_mk,map,id,comp,eq_of_hom}` readouts; `Equivalence` isolates equivalence, essential-surjectivity, and Hom-bijection properties; the pseudo-pullback leaf depends only on the primitive map layer |
| Fully faithful image slices | `Comma/Over/FullyFaithful` | `CostructuredArrow.overEquivalence.ofFullyFaithful` identifies costructured arrows ending at an object in the image with the source slice, independently of presheaf or fibred-category presentations. Its inverse has strict `.obj.{left,hom}` and `.map.left` formulas together with `inverse.comm`; the chosen forward inverse is exposed through `functor.obj.leftIso` and `functor.projIso`, while `mapIso` gives target-postcomposition naturality with both underlying-arrow readouts. |
| Slice uniqueness over monomorphisms | `Comma/Over/Mono` | `Over.homSubsingletonOfMono` and `Over.isoSubsingletonOfMono` make comparison uniqueness available whenever the target structure arrow is mono, independently of the geometric construction that produced the slice objects. |
| Structured- and costructured-arrow Hom equations | `Functor/{StructuredArrow,CostructuredArrow}/Hom` | `StructuredArrow.{exists_hom_right_iff,homEquiv}` and `CostructuredArrow.{exists_hom_left_iff,homEquiv}` own the intrinsic triangle equations and Hom equivalences. Under an invertible structure arrow, `.{comp_eq_iff_map_eq,homMkInv,homEquivInv}` provides the inverse-form equation and constructor without adding a groupoid assumption to the generic comma owner. |
| Transported Hom bifunctors | `Functor/HomBifunctor/OfEquiv` | `Functor.HomBifunctor.ofEquiv` turns a universe-polymorphic family of equivalences with a naturality law into a bifunctor. Its `.obj`, `.map`, `.map_left`, `.map_right`, `.naturality`, and one-sided naturality formulas are the cross-universe API; `ofEquivIso` is added only when source and target live in the same universe. |
| Fraction Hom-colimits | `MorphismProperty/Localization/{Left,Right}FractionColimit/{Basic,Comparison,Representatives,Functoriality}` with thin unsuffixed aggregates | `LeftFraction.Localization.homColimit` and `RightFraction.Localization.homColimit` own the explicit quotient presentations, with `equiv`/`equivTo` as localization comparisons. The left canonical comparison exposes `iso.{hom_ι,inv_hom_ι}`; on the right, `quotientIso.{hom_ι,inv_hom_ι}` serves the explicit quotient and `iso.{hom_ι,inv_ι}` serves `W.Q`. `fractionToColimit` and its forward/inverse computation API expose abstract-colimit representatives without forcing consumers through `ColimitType`; `homColimit.bifunctor` and its `map`, `map_left`, and `map_right` formulas provide the reusable Hom action. The choice-free coprojection computations are `LeftFraction.Localization.homColimit.bifunctor.map_left_ι` and `RightFraction.Localization.homColimit.bifunctor.map_right_ι`; the opposite variance still requires the relevant Ore choices. |
| Chosen representability comparisons | `RepresentablePresheaf` | `Functor.RepresentableBy.map` is the morphism readout between chosen representing objects. `map_naturality`, its source/target specializations, and `map_naturality_inv` state the conjugacy laws under independent changes of source and target representations, so clients never compare choice-dependent maps by unfolding Yoneda witnesses. |
| Representable elements over a slice | `RepresentablePresheaf/Elements/{OverEquivalence,Fibered}` | the lightweight `overEquivalence` leaf specializes the generic fully faithful image-slice owner to Yoneda and exposes `.functor/.inverse.{obj,map}.left`; generic target naturality remains at `CostructuredArrow.overEquivalence.ofFullyFaithful.mapIso`. The separate fibred leaf owns `comparison`, the explicit `comparison.{inverse,quasiInverse}`, `fiberedEquivalence`, `comparison.{obj,map}.left`, and `fiberedEquivalence.{unit,counit}`, so the bundled inverse is not selected from a placeholder existence proof. |
| Prescribed quasi-inverses of fully faithful functors | `Functor/ObjwiseIsoLift` | `Functor.objwiseIsoLift` retains the prescribed object function and objectwise isomorphisms; `compIso`, `unitIso`, and `equivalence` expose component computations below `.hom.app` and `.inv.app`, with `essSurj` and `isEquivalence` as property-level consequences |
| Full-subcategory fibers | `Fibered/FullSubcategory/Fiber` | `ObjectProperty.FullSubcategory.Fiber.{Inclusion,Forget,Comparison,Equivalence}` directly owns restricted-fiber forgetful maps, forward/reverse comparisons, unit/counit, and the final equivalence |
| Relative representability | `Fibered/FiberIsoClassPresheaf/Slice`, `Fibered/RelativelyRepresentable/{BaseChange,Faithful,FiberPair,Criteria,DiagonalCriterion,DiagonalBaseChange,OverBase}` | `Hom.fiberPairClasses` is the concrete presheaf owner, with `property_iff` as representative-independence API; `fiberPairClasses.{satisfies,representable}` and `sliceFiberClasses.{satisfies,representable}` separate pair and all-slice conditions, while `relativelyRepresentable.{ofFiberwiseFaithful,ofFaithful,iffFiberwise,iffTotal}` separates construction from recognition |
| Presheaf diagonal criteria | `RepresentablePresheaf/RelativelyRepresentable` | `sections_iff_pairwisePullbacks` requires no limits in the indexing category; `diag_iff_pairwisePullbacks` and `diag_tfae` require only binary products, since all pullbacks in the statements are formed in the presheaf category. |
| Subfunctor precomposition | `Subfunctor/Precomp` | `Subfunctor.precomp` restricts a subfunctor along an arbitrary functor, with object, membership, associated-functor map, whole-functor, and inclusion-whiskering readouts. Geometric restrictions such as `Subfunctor.onSchemes` are thin specializations of this owner. |
| Identity-relative representability | `MorphismProperty/Representable/Identity` | `Functor.relativelyRepresentable.id_iff_hasPullbacksAlong` identifies mathlib's relative-representability predicate for `𝟭 C` with `Limits.HasPullbacksAlong`; the named forward and reverse theorems support one-way use without registering a typeclass loop. |
| Bicategorical square pasting | `Bicategory/Square`, `Bicategory/Limits/PseudoPullback/Postcompose` | `Bicategory.pasteSquareIso` owns horizontal pasting of invertible squares, with `.hom`, `.inv`, and `.assoc`; `PseudoPullbackCone.postcompose.{pt,fst,snd,iso}` is the readable-cone specialization and `postcompose.iso.assoc` exposes iterated pasting with its necessary boundary associators |
| Pseudo-comma leg changes | `Bicategory/Comma/Pseudo/ChangeLegs/{Basic,Computations,Target}` | `PseudoComma.changeLegs.{obj,cellIso,map,map₂,mapId,mapComp}` owns explicit data, while `.action` and endpoint projections form the computation facade; `changeTarget` specializes along a target-pseudofunctor equivalence and directly exposes object/map/cell/`2`-cell/comparison projections |
| Bicategorical arrow mapping | `Bicategory/Comma/Pseudo/MapArrow/{Construction,Computations}`; aggregate `Bicategory/Comma/Pseudo/MapArrow` | `Pseudofunctor.mapArrow` is the neutral analogue of `Functor.mapArrow`: it acts on both endpoints, structural arrows, invertibly commuting squares, and endpoint cells. `mapArrow.{obj,map,map₂,mapId,mapComp}` exposes left/right/structural-cell data, including both directions of identity and composition comparisons, without unfolding the coherence assembly. |
| Dotted-arrow factorizations | `Bicategory/DottedArrow/{Construction,Postcompose,Factorization}` | `postcomposeFunctor`, `factorRightFunctor`, `pasteFunctor`, `factorPasteNatIso`, and `Factorization.fiberComparison` are the public data owners; computation paths use `.obj.{arrow,left,right}`, `.map.{hom,leftComm,rightComm}`, `factorPasteNatIso.app.{hom,inv}`, and `fiberComparison.{obj,map}.*` |
| Costructured-arrow postcomposition | `Bicategory/CostructuredArrow/Postcompose/Pseudofunctor/{Computations,Modification/Functoriality}` | `ColaxCostructuredArrow.postcompose` keeps the explicit `K` boundary; object/map/`2`-cell projections live below `postcompose.{obj,map,map₂,mapId,mapComp}`, target-cell comparisons below `postcompose.cellStrongTrans.{id,comp}` and `postcompose.cellMap{Id,Comp}.{app,hom.app,inv.app}`, and the opposite-hom action below `postcompose.pseudofunctor.base.*`; no flat computation aliases are retained |
| Pseudofunctor action functoriality | `Bicategory/Pseudofunctor/Naturality/{Postcomposition,Precomposition}/Functoriality` | direct `Pseudofunctor.{Postcomp,Precomp}.{Composition,Identity}.{naturality,strongTrans,pointwise,equivalence}` owners, with computation leaves below the same paths; former flat names were removed |
| Constant bicategorical diagrams | `Bicategory/Pseudofunctor/Constructions/Constant/{Basic,Map}` | `Pseudofunctor.const`/`const.{obj,map,map₂,mapId,mapComp,mapFunctor}`, `constMap`/`constMap₂`/`constMapFunctor`, `constDiagram.{obj,map,map₂,mapFunctor,mapId,mapComp}`, and `mapConst.{app,naturality}` own fixed, varying-apex, and mapped-constant data; construction laws remain private and no chapter-specific aliases are exported |
| Universe-resized Cat-valued pseudofunctors | `Bicategory/Pseudofunctor/Constructions/AsSmall` | `Cat.asSmall.{map₂,mapFunctor,pseudofunctor}` owns the local Cat action and its pseudofunctor computations; `Pseudofunctor.asSmall.{obj,map,map₂,mapFunctor}` exposes valuewise resizing without unfolding pseudofunctor composition |
| Bundled categorical universe lifts | `Category/ULift`, `Fibered/DiscreteFibration/ULift` | `Cat.objULift` and `Cat.twoULift` store the canonical category structures; `Cat.{ObjULift,TwoULift}.{equiv,up,down}` provides symmetric data and both `down.isDiscreteFibration` instances without local or global `uliftCategory` registration |
| Pseudofunctorial adjunction action | `Bicategory/Pseudofunctor/Constructions/Adjunction/{Mapping,Action}` | `Pseudofunctor.mapAdj.{object,hom,hom₂,hom.functor,mapIdIso,mapCompIso}` owns mate-level data, while `mapAdj.{obj,map,map₂,mapFunctor,mapId,mapComp,id,comp}` exposes the assembled action and its computations; the low-level construction reuses mathlib's single-adjunction `mapAdjunction` and adds the missing functorial `Adj` action |
| Evaluation and pointwise pseudofunctor actions | `Bicategory/Pseudofunctor/Naturality/{Evaluation,MapAdjunctions,PointwiseAdjunction,PointwiseEquivalence}` | direct `evaluation.{obj,map,map₂,mapFunctor,mapId,mapComp}`, `evaluation.at.*`, `mapAdjunctions.object.*`, and pointwise component owners expose computations without duplicated `obj_obj` or `map_*` scaffolding |
| Locally induced bicategories | `Bicategory/{HomProperty,HomProperty/Equivalence,LocallyInduced/{Construction,Iso,Computations,Equivalence,Lift,Pseudofunctor,StrongTrans}}` | `HomProperty.{IsMultiplicative,IsClosedUnderIsomorphisms}` own identity/composition and isomorphism-closure data; `HomProperty.{prop_of_iso,prop_iff_of_iso,prop_of_isIso,prop_iff_of_isIso}` is the complete transport surface. `Q.AdmissibleEquivalence.{mk,id,symm,trans}` owns ambient equivalences selected by the property; `LocallyInducedBicategory.{ι,lift,ιOfLE,forget,equivalenceEquiv}` owns construction, factorization, and equivalence transport. `equivalenceMk.{unit,counit}` and their `.hom`/`.inv` projections expose the selected coherence without unfolding the bundled equivalence. `LocallyInducedBicategory.Iso.toAmbient` is the semantic boundary for hom-category isomorphisms, so computation and equivalence leaves expose ambient cells without public `.hom.hom`/`.inv.hom`; `Pseudofunctor/{Construction,Computations}` and `StrongTrans/{Construction,Computations}` separately own arbitrary lifts, exact endpoints, and their readouts. |
| Neutral pseudopullback universal-map action | `Bicategory/Limits/PseudoPullback/MapCospan/{Basic,Hom,Uniqueness,Projections}`, optional `Functoriality/{Construction,Computations,Identity,Composition}` | `mapCospan` owns the apex map, while `mapCospan.hom` packages the same data as a readable cone morphism and exposes `hom.{fac,fstFac,sndFac,baseFac,fstIso,sndIso,baseIso}`. `Functoriality` lifts the action to a hom-category functor and its modification `2`-cells; identity/composition comparisons are opt-in leaves. This mirrors 02XA and avoids forcing universal-map consumers to reconstruct a cone morphism. |
| Neutral pseudopullback-cone transport | `Bicategory/Limits/Transport/PseudoPullbackCone/Pseudofunctor/{Basic,Computations/{Object,Map,Coherence}}` | `Basic` owns the transported readable cone pseudofunctor; the three computation leaves expose object fields, `1`-/`2`-cell action, and identity/composition comparison components, including the central `baseFac`. |
| Categorical-pullback cospan mapping | `Limits/CategoricalPullback/{Map,Symmetric,ForgetMiddle,OuterProjection}` | `CategoricalPullback.{map,mapNatTrans,mapNatIso,mapIdIso,mapCompIso,mapFstIso,mapSndIso}` owns the generic action and projection computations; `Symmetric.comparison`, `ForgetMiddle.functor`, and `OuterProjection.ofIso` expose specialized `obj.{fst,snd,iso}`, `map.{fst,snd}`, and projection-component formulas without unfolding the generic map |
| Categorical-pullback bilimits | `Limits/CategoricalPullback/{PseudoCone,Bilimit,Resize,Biterminal,DiagonalBilimit,LeftLegDiagonal,DiagonalModels/Bilimit}` and `Bicategory/Limits/PseudoPullback/LeftLegDiagonal/{Construction,Presentation,Computations,Bilimit}` | `CatCommSqOver.IsBilimit` is the public square-level facade for `PseudoPullbackCone.IsBilimit`; `Resized.IsBilimit` applies the same facade after canonical universe resizing. Comparison criteria, the canonical pullback square, diagonal-model comparison, and diagonal stability state hypotheses and conclusions through `P.IsBilimit`. The neutral 04YR owner separates construction, presentation, computations, and the represented/bitterminal stability bridge; `toPseudoPullbackCone.toPseudoCone` remains an implementation bridge. |
| Pseudopullback pith restrictions | `Bicategory/Limits/PseudoPullback/{Pith/{Basic,Bilimit,Symmetry,Biterminal},Symmetry/Biterminal}`, `Limits/CategoricalPullback/Pith` | `PseudoPullbackCone.toPith` owns the generic data and `toPith.{pt,fst,snd,iso,isBilimit}` API; `toPith.swap` is the data-level symmetry computation, while the separate biterminality leaves add `toPith.isBiterminal` and `swap.isBiterminal_iff` without importing those bridges into data-only consumers. `CatCommSqOver.toPith` is the ordinary-square facade with the same four field computations, and the canonical square is exposed at `catCommSqOver.toPith.isBiterminal`. |
| Induced pseudopullback presentations | `Bicategory/Limits/PseudoPullback/{FullSubbicategory/{Basic,Bilimit},LocallyInduced/{Basic,Computations/{Cone,Action,Coherence,Lift},Bilimit,Lift},Induced}` | `FullSubbicategory.inFull` and `LocallyInduced.inLocallyInduced` are the concrete lift owners; their whole `iso` and `iso.{hom,inv}` readouts are available beside the point/leg fields, while the compact forgetful round-trip lives in `Computations/Lift`. These data leaves stay separate from the transferred `IsBilimit` criteria. `Induced` is only a compatibility aggregate, so data-only consumers do not import the universal-property layer accidentally. |
| Neutral pseudopullback symmetry and projection equivalence | `Bicategory/Limits/PseudoPullback/{Symmetry/{Basic,Bilimit},ProjectionEquivalence/{Left,Right,Computations},Pith/{Basic,Bilimit,Biterminal}}` | `swap` is the unique leg-exchange owner and the right projection equivalence is derived through it. Bilimit preservation, pith data, and biterminality remain separate proposition layers; directional consumers import only the required side, while `ProjectionEquivalence.Computations` supplies the four oriented standard-cone comparison-cell readouts. |
| Product slices and right-vertical comparisons | `Limits/CategoricalPullback/ProductSlice/{Basic,Computations,Equivalence}` (aggregate `ProductSlice`), `ProductSlice/RightVertical` | `ProductSlice.{toProduct,fromProduct,equivalence}` owns the canonical product-slice equivalence; `Basic` owns the two deterministic functors, `Equivalence` owns unit/counit/triangle data, and `Computations` owns object/map and unit/counit projections below their semantic fields. `RightVertical.{baseIso,functor,comparisonIso}` and `Diagonal.{comparisonOverBase,comparison,equivalence}` retain the reusable neutral comparison before fibred specialization. Domain-change invariance is independently importable from `Equivalences/{LeftDomain,RightDomain}/{Basic,Computations,Equivalence}`. |
| Categorical-pullback indexed universal property | `Limits/CategoricalPullback/{CatCommSqOver,PseudoCone,ProductSlice,Pseudofunctor/{Reindex/{Basic,Composition,Identity,Coherence},Construction,Cone,Lift,Equivalence}}` | `Pullback.Reindex.functor` and its projection/component formulas live in `Basic`; `mapCompIso` and `mapIdIso` have independent comparison leaves, while `Coherence` imports both and supplies the pseudofunctor laws. `Pullback.{pseudofunctor,Fst.indexedFunctor,Snd.indexedFunctor}` assembles the indexed pullback, and `Pullback.{Cone,Lift,equivalence}` owns the projection/lift universal property without flat compatibility aliases. |
| Categorical-pullback equivalences | `Limits/CategoricalPullback/Equivalences/{Base,Legs}` | `CategoricalPullback.BaseChange.equivalence` and `CategoricalPullback.LegChange.equivalence`, with projection comparison isomorphisms |
| Categorical-pullback diagonals | `Limits/CategoricalPullback/Diagonal/{Basic,ComparisonConstruction,Computations,Properties,Comparison,Equivalence}` (aggregate `Diagonal`), `Diagonal/Equivalence/Computations/{Inverse,Unit,Counit}`, `OuterProjection/{Basic,Computations}` | `Δₚ`, common-base postcomposition, diagonal comparison, projection/object/map readouts, postcomposition properties, and the explicit equivalence are separated from inverse/unit/counit computation leaves. `OuterProjection` owns square-to-square transport and its object/map projection formulas without flat aliases; import only the computation or property leaf needed by a consumer. |
| Categorical-pullback reindexing | `Fibered/CategoricalPullback/Reindex/{Explicit/{Construction,Naturality,Coherence},Chosen}` | `CategoricalPullback.Reindex.explicit.{comparisonIso,comparisonNatIso}` owns explicit-cleavage construction, naturality, and coherence; `Reindex.chosen.{idIso,compIso,comparisonNatIso}` is the default-cleavage specialization without flat compatibility aliases |
| Categorical-pullback fiber comparisons | `Fibered/CategoricalPullback/Fiber/{Forward,Reverse,Equivalence,Chosen}` | `Limits.CategoricalPullback.Fiber.{forward,reverse,equivalence,chosen}` separates explicit strictification, choice-free reverse embedding, unit/counit coherence, and selected-cleavage specialization; object/map/functor computations and equivalence fields are discoverable below those lowercase datum owners, with no uppercase role ladder |
| Categorical-pullback cleavages | `Fibered/CategoricalPullback/Cleavage` | `Limits.CategoricalPullback.Cleavage.lift*`, `Functor.Cleavage.ofRight`, `Cleavage.chosen.*`, and `Left.isFibered` separate explicit lift data, chosen reindexing, and the property instance; component and factorization readouts avoid unfolding the selected cleavage |
| Categorical-pullback indexed comparisons | `Fibered/CategoricalPullback/IndexedFunctor/{Explicit,Chosen,Canonical}` | `Limits.CategoricalPullback.Indexed.{explicit,chosen,canonical}` separates `functor`, `comparisonIso`, and `homEquiv` data owners with dotted computation, naturality, and coherence APIs |
| Fixed-base fibred pullback action | `Fibered/Pullback/Map/{Construction,TwoCell,HomFunctor}` with aggregate `Fibered/Pullback/Map` | `FiberedCategoryOver.Pullback.{square,totalMap,basedMap,mapCanonical}` owns the `1`-cell action and its projection readouts. `mapApp`, `totalMap₂`, `basedMap₂`, and `map₂` own components, naturality, identity, and vertical composition; `mapFunctor.{obj,map}` packages the hom-category action without making consumers unfold the pullback assembly. |
| Pseudo-pullback categorical comparison | `Fibered/PseudoPullback/Comparison/{Functor,Equivalence}` | `BasedCategory.PseudoPullback.Comparison.functor`, `{fstBaseIso,sndBaseIso}`, and `{equivalence,equivalenceOfLeft}` separate deterministic comparison data, both base legs, and right-/left-fibred equivalence choices without compatibility aliases |
| Explicit pseudo-pullback constructors | `Fibered/PseudoPullback/{Iso,Pair,ProductSlice}` | `PseudoPullback.mkIso` infers both cospan legs from its endpoint objects and asks only for the three component isomorphisms plus forward compatibility. `pair F G` is heterogeneous in the targets and lands in `X ×_C Y`, with computations below `pair.{obj,map,fst,snd}`. `ProductSlice.toProduct` mirrors the categorical-pullback owner through `.obj.hom.*`, `.map.*`, `.comp_forget`, and `.basedFunctor`. |
| Cartesian and fibred pseudo-pullbacks | `Fibered/PseudoPullback/{Cartesian,Fibered,ChosenCleavage}` | `BasedCategory.PseudoPullback.{cartesianFst,cartesianSnd,fibered}` are the direct bundled owners. Their `.ofCleavage` variants remove ambient fibredness instances, `.toBasedFunctor`/`.toBasedCategory`/`.p` expose deterministic data, and `.ofCleavage.eq` records proof-choice independence without aliases or an `apply` role layer. `FiberedCategoryOver.PseudoPullback.chosenCleavage` is the single instance-aligned choice boundary used by `Functor.Chosen` consumers. |
| Pseudo-pullback cospan action | `Fibered/BasedCategory/{Whiskering,Cospan/{Basic,Bicategorical}}`, `Fibered/PseudoPullback/Functoriality/Map/{Construction,ObjectComputations,MorphismComputations,Functoriality,Projection}`, `Comparison/{Identity,Composition,Computations}`, and `NatTrans/{Modification,HomFunctor,Comparison}` with thin aggregates | Endpoint-independent `BasedCospanTransform` and its `Hom` own ordinary based cospan maps and `2`-cells before bicategorical packaging. `BasedCospanTransform.Bicategorical.{mapIdIso,mapCompIso}` is the generic coherence bridge. `BasedCategory.PseudoPullback.{map,map₂,mapFunctor}` acts on explicit pseudo-pullbacks and its hom categories; `map.{compProjection,idIso,compIso,comparisonIso,iso,fstIso,sndIso}` packages its base law and coherence, while `map.obj.{base,fst,snd,comparisonIso,comparison}` and `map.hom.*` expose whole-structure and arrow computations without forcing endpoint universes to agree. |
| Pseudo-pullback pseudofunctor | `Fibered/PseudoPullback/Pseudofunctor/Construction/{Basic,Action,Equivalence}`, `Pseudofunctor/Computations/{Action,Naturality,Identity,Composition}`, and `Pseudofunctor/Projections/{Construction,Computations,Comparison,Naturality}` with thin aggregates | `Hom.toBasedTransform`, `Hom₂.toBasedModification`, and `basedTransformFunctor` are the explicit bridge from bundled bicategorical cospans to the neutral action. Direct `BasedCategory.PseudoPullback.pseudofunctor.{obj,map,map₂,mapId,mapComp,mapFunctor,mapEquivalence,fstIso,sndIso}` owners expose the packaged action. Pointwise `2`-cell components and verticality live in `Computations.Action`; naturality and extensionality live in `Computations.Naturality`; the historical `Pseudofunctor.Naturality` path is only a routing aggregate. Projection isomorphisms have whole-cell `.hom/.inv` and naturality `.hom/.inv` readouts; identity/composition formulas retain only the necessary `eqToIso` transport. |
| Pseudo-pullback fibre reindexing | `Fibered/PseudoPullback/ChosenCleavage`, then `Reindex/{Explicit/{Construction/{Basic,Composition,Identity},Pseudofunctor,Equivalence,IndexedEquivalence},Chosen/{Construction,Pseudofunctor,Equivalence,IndexedEquivalence}}` | `BasedCategory.PseudoPullback.reindex.explicit.{functor,mapCompIso,idIso,pseudofunctor}` owns cleavage-parametric reindexing and coherence; its projection API is grouped below `.fst` and `.snd`. `BasedCategory.PseudoPullback.Fiber.reindex.{iso,indexed.functor}` compares it with reindexing in the total pseudo-pullback. `FiberedCategoryOver.PseudoPullback.reindex.chosen` supplies the canonical specialization and uses the shared instance-aligned `chosenCleavage`, including projection and indexed-equivalence computations without compatibility aliases. |
| Full-subbicategory two-fibre-product closure | `Fibered/TwoFibreProduct/FullSubbicategory/ObjectProperty/{Equivalence,Identity,Congruence,Projection}` with a thin aggregate | `PseudoPullback.ObjectProperty.IsClosedUnder` remains the canonical property owner. The leaves expose cospan-equivalence transport, identity/swap stability, congruence/postcomposition, and projection characterizations independently, so consumers need not import graph, symmetry, and bilimit machinery together. |
| Full-subbicategory two-fibre-product functoriality | `Fibered/TwoFibreProduct/FullSubbicategory/Functoriality/Map/{Construction,Action,Functor,Projections,Strict}` and `Functoriality/Coherence/{Identity,Composition,Target}` with thin aggregates | `TwoFibreProduct.{map,map₂,mapFunctor,mapIdIso,mapCompIso,mapComparison}` and `map.{iso,fstIso,sndIso}` lift the neutral action into the full subbicategory. Component, naturality, strict identity/composition, and comparison readouts stay under their data owners; no hom-functor alias is retained. |
| Locally induced two-fibre-product functoriality | `Fibered/LocallyInducedTwoFibreProduct/{Basic,Functoriality/Map/{Construction,Action,Functor,Naturality,Projections},Functoriality/Coherence/{Comparison,Composition}}` and `Pseudofunctor/Construction` with thin aggregates | `LocallyInduced.TwoFibreProduct.{Projections.{fst_mem,snd_mem,mem_of_comp_fst_snd,mem_iff},map_mem,map,map_obj,map₂,mapFunctor,mapIdIso,mapCompIso,mapComparison}` provides the hom-property-selected analogue while keeping closure, data, and coherence distinct. The `map` owner exposes `fst_mem`/`snd_mem` without the detection hypothesis, while `map.mem` and `Projections.mem_iff` add it only when needed. `pseudofunctor.ambientBase` keeps its object construction at the minimal closure assumptions; `ambient.map_mem` carries the projection/detection assumptions. `graph.equivalence.{unit,counit}` and `swap.equivalence.{unit,counit}` are thin selected-hom bridges to the existing ambient equivalences, not new coherence owners. |
| Fibred-category two-fibre-product facade | `Fibered/CategoryOver/TwoFibreProduct/{Basic,Map/{Construction,Computations/{Action,Projections}},Pseudofunctor/{Construction,Action,Equivalence,Projections}}` | `FiberedCategoryOver.TwoFibreProduct.{apex,fst,snd,map,map₂}` fixes the generic object and hom properties once. The facade keeps high-value object/action/projection readouts, while general `2`-cell laws remain at the neutral locally induced owner. Its pseudofunctor exposes action, equivalence preservation, projection components, and whole naturality cells from separately importable leaves. |
| Full-subbicategory two-fibre-product pseudofunctor | `Fibered/TwoFibreProduct/FullSubbicategory/Pseudofunctor/Construction/{Basic,Action,Equivalence}` and `Pseudofunctor/Projections/{Construction,Computations,Comparison,Naturality}` with thin aggregates | direct `TwoFibreProduct.pseudofunctor.{obj,map,map₂,mapId,mapComp,mapFunctor,mapEquivalence,fstIso,sndIso}` owners specialize the cospan action without rewrapping apex data; projection isomorphisms and their naturality expose both forward and inverse whole cells. |
| Locally induced two-fibre-product pseudofunctor | `Fibered/LocallyInducedTwoFibreProduct/Pseudofunctor/{Construction,Equivalence}` and `Pseudofunctor/Projections/{Construction,Computations,Comparison,Naturality,Ambient}` with thin aggregates | direct `LocallyInduced.TwoFibreProduct.pseudofunctor.{obj,map,map₂,mapId,mapComp,mapFunctor,mapEquivalence,fstIso,sndIso}` owners provide the hom-property-selected specialization. The ambient leaf isolates forgetful comparison data, while computation and naturality leaves avoid pulling it into basic projection use. |
| Stack-valued two-fibre products | `Fibered/Stack/Over/TwoFibreProduct`, `Pseudofunctor/{Construction,Action,Comparison,Equivalence}`, and `Pseudofunctor/Projections/{Ambient,Construction,Computations,AppIso,Naturality}` with thin aggregates | `StackOver.TwoFibreProduct.{apex,fst,snd,comparisonIso,cone}` owns the stack specialization and bilimit. Its cospan pseudofunctor exposes direct `map`, `map₂`, `mapFunctor`, identity/composition comparisons, mapped equivalences, projection components, component isomorphisms, and whole naturality cells; every lifted datum has a named `.toAmbient` readout so applications do not unfold stack membership witnesses. |
| Pseudo-pullback symmetry | `Bicategory/Limits/PseudoPullback/Symmetry/{Basic,Bilimit,Biterminal}`, `Fibered/PseudoPullback/Symmetry/Swap/{Construction,Computations,Projection/{Fst,Snd},Comparison,Involution}` and `Symmetry/Equivalence`, with thin aggregates | `PseudoPullbackCone.swap` owns the neutral leg exchange and `swap.{isBilimit,isBilimit_iff}` transports represented finality; `swap.isBiterminal_iff` is isolated under the locally-groupoidal bridge. The based/fibred specialization `BasedCategory.PseudoPullback.swap` owns its universe-polymorphic leg exchange, object/map formulas, projection isomorphisms, structural comparison, and strict involutivity; property-selected layers import the exact ambient comparison and equivalence leaves they lift. |
| Identity pseudo-pullback graph | `Fibered/PseudoPullback/Graph/{Construction,Unit,Counit,Equivalence}` | `BasedCategory.PseudoPullback.graph` owns the construction, with `graph.{obj,map,fst,snd}` as computation API. Naturality belongs to `graph.{unitComponent,counitComponent}.naturality`, packaged component readouts use `graph.{unitIso,counitIso}.{hom,inv}.app`, and `graph.{quasiInverse,equivalence,isEquivalence}` owns the coherence; no intermediate `*NatIso` owner is retained. |
| Pseudo-pullback fibers | `Fibered/PseudoPullback/Fiber/Comparison/{Forward,Inverse}/{Construction,Computations}`, then `Fiber/{Equivalence,Computations,Projection/{Forward,Inverse}}`, with thin aggregates | `BasedCategory.PseudoPullback.Fiber.{comparison,comparisonInverse}` owns the two concrete directions independently of their object/map readouts. `comparison.obj.comparisonHom` and `comparison.map.{fst,snd}` are transport-normalized ordinary equalities, with `_heq` companions only for heterogeneous diagnostics; `comparison.{unitIso,counitIso,quasiInverse,equivalence}` packages coherence once. `Projection.Forward` depends only on forward construction, while `Projection.Inverse` adds the packaged equivalence. |
| Pseudo-pullback first fibers | `Fibered/PseudoPullback/FstFiber/{Basic,FromFiber,Equivalence,Computations}` | `BasedCategory.PseudoPullback.FstFiber.{comparison,comparisonInverse}` owns the two concrete directions. Generic morphism equations and constructors are reused directly from `StructuredArrow.{exists_hom_right_iff,homMkInv,homEquiv,homEquivInv}`; only `FstFiber.exists_hom_right_iff_map_eq` remains as the source-facing groupoid-fibre specialization. `comparisonInverse.obj.hom.isIso` registers the canonical recovered isomorphism, `comparisonInverse.obj.homIso` exposes its whole value, and `comparison.{unitIso,counitIso,quasiInverse,equivalence}` packages coherence. |
| Pseudo-pullback second fibers | `Fibered/PseudoPullback/SndFiber/{Basic,FromFiber,Equivalence,Computations}` | `BasedCategory.PseudoPullback.SndFiber.{comparison,comparisonInverse}` is the exact costructured-arrow counterpart, with public parameters ordered as the ambient cospan `(F) (G)`. The recovered structure map is `PseudoPullback.comparison` followed by second-endpoint transport. Generic Hom operations come from `CostructuredArrow.{exists_hom_left_iff,homMkInv,homEquiv,homEquivInv}`; `SndFiber.exists_hom_left_iff_map_eq` is the groupoid-fibre specialization, and the unit/counit/equivalence surface mirrors `FstFiber`. |
| Fiberwise isomorphism classes | `Fibered/FiberIsoClassPresheaf/{Basic,Cartesian,GroupoidTarget,Discrete,Equivalence}` | `Functor.fiberIsoClassPresheaf` owns the choice-independent construction; `fiberIsoClassPresheaf.restriction.{id,comp}` exposes its explicit restriction data and laws, while `.obj/.map_mk` gives the object computation and arbitrary-cleavage independence specification. `CartesianBasedFunctor.fiberIsoClassMap` and `BasedFunctor.fiberIsoClassMap` own functoriality; `Functor.IsDiscreteFibration.fiberClassesIso` and `BasedFunctor.IsEquivalence.fiberClassesIso` own the comparison isomorphisms with `.hom/.inv/.naturality/.ulift`; no compatibility aliases are retained |
| Universe-polymorphic isomorphism classes | `Functor/IsomorphismClasses` | `Functor.isoClassesMap` maps representatives and exposes `.{mk,id,comp}` plus `ulift.{mk,id,comp}` in a common ambient universe. `isoClassesToObj.{mk,bijective_of_isEquivalence}` and `isoClassesEquivOfIsEquivalence.{apply,symm_apply}` handle discrete targets, while a supplied equivalence uses `Equivalence.isoClassesEquiv.{apply,symm_apply}` without choosing a second inverse. |
| Derived functors | `DerivedCategory/Functor/TotalLeftDerived/Composition` | `Functor.LeftDerived.Homotopy.Composition.comparison`; `.iso` is available under explicit invertibility/derived-functor compatibility |
| Fixed-factor derived tensor products | `DerivedCategory/Monoidal/Tensor` | fixed-left and fixed-right homotopy tensor sources, their total-left-derived functors and counits, and direction-specific derivability/triangulated-exactness interfaces |
| Bounded-below derived composition | `DerivedCategory/Functor/Bounded`, `DerivedCategory/Functor/Composition/BoundedBelow{/Localization}` | one-stage/two-stage comparison isomorphisms (including transport from an underived functor iso), arbitrary-localization and standard-`D⁺` forms of `R(F ⋙ G) ⟶ RF ⋙ RG`, their unit factorizations and quasi-isomorphism transport, and general/source-faithful injective-acyclicity criteria |
| Exact functors on derived categories | `DerivedCategory/Functor/Exact` | `Functor.MapDerivedCategory.objIso` and `ExactFunctor.MapDerivedCategory.compObjIso` |
| Right-derived degree-zero API | `DerivedCategory/Functor/Bounded/RightDerived`, `Functor/Derived/RightDerived` | bounded-below and ordinary degree-zero comparisons, exactness criteria, degree bounds, model-map/model-isomorphism actions on delta functors, canonical universality from acyclic mono embeddings, and direct `RⁿF` exact-window and augmented low-degree functors |
| Bounded termwise-map homology | `DerivedCategory/Functor/Bounded/Homology` | `Functor.Homotopy.Plus.Homology`: natural forward and inverse comparisons between ordinary homology of a termwise mapped complex and derived-category homology |
| Derived cohomology conservativity | `DerivedCategory/Homology/Conservative` | `DerivedCategory.isIso_iff_homology_map_isIso` |
| One-sided acyclicity criteria | `DerivedCategory/Functor/Bounded/Acyclic/{Comparison,Characterization,Injective,Leray}` | bounded/unbounded objectwise and termwise equivalences, positive-degree vanishing, injective computation, and right/left Leray computation for termwise acyclic complexes |
| Pointwise derived functors | `Functor/Derived/{Pointwise,PointwiseValue/{Functor,Denominator,Total/Functor,Bounds,IdentityDenominator,Triangle/{Construction,Map,Distinguished}},PointwiseShift,Definedness,DefinedAt{/Denominator},ComputesAt{/Inverted}}` | denominator inversion, ordinary-denominator tests for definedness and pointwise existence, canonical denominator-to-pointwise value isomorphisms with leg formulas, concrete values/maps assembled as functors, total-to-pointwise natural isomorphisms, pointwise value triangles and bounds, identity-denominator naturality, functorial triangle maps, distinguishedness, shift/reindex comparison, computation predicates, and natural replacement-to-total-derived comparisons |
| Exact-functor derived API | `Functor/Derived/Exact` | quasi-isomorphism inversion, bounded and unbounded definedness/computation, acyclicity, and positive-degree vanishing for exact functors |
| Bounded-above acyclic classes | `Functor/Derived/AcyclicClass/BoundedAbove`, `Functor/Derived/UpperResolution` | bounded computation, upper-resolution colimit computation, pointwise existence, and total unbounded left-derived existence |
| Pointwise derived adjunctions | `Adjunction/Derived/Pointwise` | explicit Hom equivalence between pointwise left- and right-derived values, its denominator formula, and naturality in both variables |
| Objectwise adjunction base change | `Adjunction/BaseChange` | Mathlib-mate-backed `derivedBaseChangeMap`, its transpose predicate, and uniqueness API for a chosen component |
| Natural-transformation isomorphism loci | `NatTrans/IsIso` | invariance of component invertibility along arrows inverted by both functors, extending Mathlib's source-isomorphism transport lemma |
| Images of inverted morphisms | `MorphismProperty/IsInvertedBy` | `IsInvertedBy.{mapIso,transportIso}` and hom/inverse formulas package the canonical image isomorphism and transport an existing isomorphism across it without local `IsIso` boilerplate |
| Equivalences modulo a morphism relation | `HomRel/{Functor,Equiv}` | `HomRel.IsMappedBy` owns relation-preserving functors; `HomRel.Equiv` owns two-sided inverse data modulo a relation and its `map`, `toIso`, `refl`, `symm`, `trans`, `ofIso`, and quotient-representative APIs. Domain homotopy equivalences are thin abbreviations of this owner, not parallel structures. |
| Lifting properties and (co)limits | `MorphismProperty/Limits`, `MorphismProperty/LiftingProperty/{ChosenLift,Splitting,Sequence,FilteredColimit}` | explicit chosen lifts and symmetric split epi/mono data without local instances; endpoint-minimal `piMap`/`sigmaMap` eliminators used directly through Mathlib's RLP/LLP stability instances; every stage projection from inverse-sequence limits; and filtered-colimit stability from fixed diagrams through uniform shapes |
| Slice-indexed base-change properties | `MorphismProperty/Over` | `Over.{ObjectPropertyFamily,MorphismPropertyFamily}.IsStableUnderBaseChange` are inference-facing classes for properties that may genuinely vary with the base; `of_isPullback`, `pullback`, and `pullbackMap` avoid threading diagram arrows separately. `MorphismProperty.{overObjFamily,overFamily}` and their stability instances are the tagged bridge from Mathlib's global `MorphismProperty.IsStableUnderBaseChange`; downstream slice declarations should use these owners rather than rebuilding base-indexed families. |
| Localizer-morphism resolutions | `Localization/LocalizerMorphism/Resolution/{Right,Left}` | source-model and target-model functors, morphism computations, comparison naturality, natural comparison transformations, and explicit nonemptiness specifications for Mathlib right/left resolutions of an arbitrary localizer morphism |
| Full-subcategory localizations | `ObjectProperty/Localization/{FullSubcategory,Resolution,Equivalence,Triangulated}` | restricted denominator systems, thin full-subcategory specializations of the generic localizer-resolution API, localization comparison functors, cover criteria, and triangulated compatibility |
| Verdier-system saturation | `ObjectProperty/Localization/Triangulated/Saturation` | equivalence between saturation of `P.trW` and retract stability of the isomorphism-closed object property, with a canonical downstream instance |
| Preadditive and pretriangulated localizations | `MorphismProperty/Localization/{Preadditive,Triangulated}` | zero-object criteria for canonical localizations, including distinguished-retract and saturated exact-third-vertex forms |
| Ordinary localization denominators | `MorphismProperty/Localization/Denominator/{Comma,Final}` | explicit target/source denominator functors into localization comma categories, object/map computations, finality/initiality from the appropriate one-sided calculus of fractions, and reusable (co)limit-existence bridges |
| Localizer-morphism comma actions | `Localization/LocalizerMorphism/Comma/{Basic,Computation,Functoriality/{Target,Source},Projection,Comparison,Final,EssentiallyConstant}`; aggregate `Localization/LocalizerMorphism/Comma` | `LocalizerMorphism.{targetDenominators,sourceDenominators,costructuredArrow,structuredArrow}` owns the ordinary-denominator and localization-comma actions. Object/map equations, identity/composition comparisons for ordinary denominators, identity-component projection and arbitrary-diagram isomorphisms, and ordinary/localized comma comparisons are separate leaves; `HasTargetRefinements` and `HasSourceRefinements`, together with full faithfulness and the appropriate target calculus of fractions, supply reusable `Final`/`Initial` instances. The final leaf combines final/initial reindexing, projection comparison, and optional reflection through a retract-closed full subcategory, so applications do not rebuild transport chains or local instances. |
| Triangulated morphism properties | `MorphismProperty/Triangulated/{Basic,Calculus}` | one-shift and triangle-completion presentation, opposite compatibility, and left/right fraction calculi from cancellation |
| Homological-kernel denominators | `Functor/HomologicalKernel/{Localization,Triangulated}` | localization inversion, triangulation compatibility, and the saturated multiplicative system detected by all shifted values |
| Triangle-denominator categories | `MorphismProperty/Localization/Triangulated/DenominatorTriangle{,/Basic,/Rotation,/Filtered}` | the full subcategory of componentwise denominators under a triangle, three vertex projections with computation API, rotation equivalence, filteredness, and finality |
| Preadditive-source derived composites | `DerivedCategory/Functor/Induced/{Preadditive,TotalLeftDerived}` | `Functor.Homotopy.toDerived`, `Functor.Homotopy.Comp.toDerived`, and `Functor.Homotopy.LeftDerived.total` |
| Cochain-level total right derived functors | `DerivedCategory/Functor/TotalRightDerived/Cochain` | `Functor.RightDerived.Cochain.{toDerived,functor,unit,isRightDerived}` |
| Derived-limit presentations | `DerivedCategory/Limit/{Basic,RightDerived}` | prescribed-map Milnor triangles, `IsDerivedLimit`, concrete stage-comparison bundles, and the ordinary nonnegative right-derived inverse-limit functors |
| Derived products and coproducts | `DerivedCategory/Limit/{Products,CountableCoproduct}` | exact `DerivedCategory.Q` preservation, representative `modelFan` product cones, exact coproducts, and Grothendieck-abelian existence APIs; the K-injective specialization is in `CochainComplex/KInjective/DerivedProduct` |
| Sequential derived limits | `DerivedCategory/Limit/{Sequential,Sequential/KInjective}` | derived-stage evaluation, its functorial tower, the canonical total-right-derived inverse-limit realization, `DerivedLimit.TriangulatedModel`, independent stagewise-pro-isomorphism preservation/invariance interfaces, and the enough-injectives/exact-countable-products essential-surjectivity specialization |
| Tensor-derived sequential limits | `DerivedCategory/Limit/Tensor` | `DerivedLimit.tensorRightFactor`, `tensorLeftFactor`, `tensor`, and `tensorLeft`; direction-specific shift/exactness instances, distinguished-triangle images, and the conditional stagewise-pro-isomorphism transport theorem |
| Exact functors | `Functor/Exactness` | composition, pointwise evaluation/precomposition, and additive, left-exact, right-exact, and short-exact criteria |
| Free abelian presheaves and representables | `Functor/{FreeAbelian,FreeAbelianYoneda,FreeAbelianYoneda/ULift}` | `FreeAbelianPresheaf.{functor,obj,map,homEquiv,coproductIso}` owns objectwise free abelianization; `FreeAbelianYoneda` and `.ULift` own ordinary and universe-raised representables, mono-preservation instances, generator computations, additive Hom/sections equivalences, source/target naturality, and surjective restriction for injective presheaves along monomorphisms |
| Sequential morphism-property closure | `Functor/OfSequence/MorphismProperty` | multiplicative morphism properties, monomorphisms, and epimorphisms propagate from successor maps to every map, symmetrically for direct and inverse sequences |
| Stabilizing sequential morphism diagrams | `Functor/OfSequence/InitialThenMapThenIdentityTail/{Basic,Map}` | the initial-map-identity-tail diagram, tail and colimit computations, and naturality under commutative squares |
| Indexed product and coproduct diagrams | `Functor/{IndexedProduct/{Basic,Functoriality,Op,HomFamily,Op/HomFamily,ConstHom,Coyoneda,UliftCoyoneda},IndexedProduct,IndexedCoproduct,IndexedCoproduct/{HomFamily,UliftYoneda,Tensor,ConstHom}}` | indexed-product existence is isolated in `Basic`, with independently importable standard (`Functoriality`) and opposite (`Op`) variance leaves and the historical `IndexedProduct` umbrella; both product orientations and indexed coproducts expose compatible-family universal properties with source, target, and index variance; `indexedProd.{coyoneda,uliftCoyoneda}.representableBy` and `indexedCoprod.uliftYoneda.corepresentableBy` are the fixed-target Yoneda owners, while each corresponding `homEquiv.ofIso` transports along isomorphic index functors; indexed-coproduct Fubini comparisons; and equal-/cross-universe constant-target and constant-source Hom APIs remain at the generic family layer |
| Zero functors | `Functor/Zero` | adjointness, monomorphism preservation, and non-faithfulness/zero-detection criteria from a nonzero object |
| Pointwise isomorphism reflection | `Functor/ReflectsIsomorphisms/Evaluation` | joint reflection of isomorphisms by evaluation functors from a functor category |
| Additive functor criteria | `Functor/Additive/Biproduct` | equivalence with invertibility of either binary-biproduct comparison |
| Additivity of constant diagrams | `Functor/Additive/Constant` | the canonical `Functor.constant_additive` instance for constant-diagram functors |
| Iterated endofunctors | `Endofunctor/Iteration/{Natural,Positive,Center,Cosimplicial,Simplicial}`; aggregate `Endofunctor/Iteration` | `Natural` owns natural-number-indexed iterates, functorial maps, and additive factorization coherence; `Positive` adds source-facing positive iterates and splitting comparisons; the independent `Center`, `Cosimplicial`, and `Simplicial` leaves then add central actions and the two variance-symmetric inserted-map APIs. Both variances expose low-degree recursion and the complete face/coface, degeneracy/codegeneracy, and mixed relations; all inserted maps infer their endofunctor owner from the displayed natural transformation. |
| Iterated adjunction units | `Adjunction/Iteration` | `Adjunction.unit.{iterateApp,iterate}` gives the component-first and bundled natural iteration `V.obj X ⟶ V.obj (((V ⋙ U) ⁺⦋n⦌).obj X)` for any `U ⊣ V`, with zero, successor, and object-naturality API |
| Comonad simplicial resolutions | `Endofunctor/{ComonadResolution/{Realization,Generators,Construction,Augmentation,Evaluation},ComonadResolution/ExtraDegeneracy,ResolutionWhiskering/{Interchange,Center}}`, `Center/Whiskering`, `../AlgebraicTopology/SimplicialObject/Augmented/Center`, `Adjunction/SimplicialResolution/{Construction,Contraction,Evaluation,Realization}` | The endofunctor layer is linear: `Realization → Generators → Construction → Augmentation → Evaluation`. Thus generic realization consumers avoid generator code, and canonical construction consumers avoid augmentation/evaluation. `EndofunctorResolution.Realization.objIso` owns stable degree transports; the comparison API `Comonad.Realizes.{eq_simplicialResolution,iso,augmentedIso,augmentedIso.map}` is witness-first, so its comonad is inferred from the realization witness, while owner-only `existsUnique` remains explicit. `Realizes.{extraDegeneracy,lastExtraDegeneracy}` transports either endpoint convention, and `toComonad.{simplicialResolution_eq,augmented_eq}` compares raw and generated-comonad owners. Resolution whiskering is split into independent `Interchange` and `Center` leaves. A split counit supplies the assumption-minimal standard extra degeneracy, with coalgebras as a specialization. The adjunction API is split as `Construction → Contraction → {Evaluation, Realization}`: construction-only users avoid contraction and realization transport, and the realization leaf consumes the witness-first mapped comparison. |
| Monad cosimplicial resolutions | `Endofunctor/{MonadResolution/{Realization,Generators,Construction,Augmentation,Evaluation},MonadResolution/ExtraCodegeneracy}`, `Adjunction/CosimplicialResolution/{Construction,Contraction}`, `../AlgebraicTopology/CosimplicialObject/Augmented/{Composition,ExtraCodegeneracy,ExtraCodegeneracy/Homotopy,LastExtraCodegeneracy,LastExtraCodegeneracy/Homotopy}` | The endofunctor layer is the dual linear DAG `Realization → Generators → Construction → Augmentation → Evaluation`. `EndofunctorResolution.CosimplicialRealization.objIso` owns stable degree transports; `Monad.Realizes.{eq_cosimplicialResolution,iso,augmentedIso,augmentedIso.map}` is witness-first, while owner-only `existsUnique` remains explicit. `Realizes.extraCodegeneracy` transports chosen contractions, and `toMonad.{cosimplicialResolution_eq,augmented_eq}` compares raw generator presentations with the canonical monad owner. `splitUnit` constructs the zeroth-endpoint contraction from the minimal `SplitMono (T.η.app X)` input, with monad algebras only a canonical specialization. The adjunction API is `Construction → Contraction`, so object/formula/evaluation consumers do not import either endpoint contraction or its homotopy consequences. |
| Faithfulness of exact functors | `Functor/Exactness/Faithful` | `Functor.faithful_of_exact_of_kernel_le_isZero` |
| Homological kernels | `Functor/HomologicalKernel/{Retract,Localization}` | retract/direct-summand closure and the canonical denominator-inversion certificate used by localization lifts |
| Abelian adjunctions | `Adjunction/Abelian` | exactness, injective preservation, and enough-injectives transfer |
| Zero-kernel triangulated adjunctions | `Adjunction/ZeroKernel` | counit invertibility, essential surjectivity, and equivalence of a fully faithful triangulated left adjoint |
| Separator coproduct presentations | `Abelian/SeparatorCoproduct` | chosen component maps and epimorphic coproduct presentations from proper-subobject tests, including small and cardinally bounded forms |
| Cohomological-dimension functions | `Abelian/CohomologicalDimension` | zero-locus mono embeddings, binary (co)product closure, short-exact estimates, isomorphism invariance, and elementary dimension-lowering cokernel bounds |
| Right-derived cohomological dimension | `Abelian/Functor/CohomologicalDimension` | `Functor.HasCohomologicalDimensionLE`, `Functor.HasFiniteCohomologicalDimension`, and `Functor.PreservesCoproductsOfRightDerived` for arbitrary additive functors between abelian categories |
| Epi/mono criteria for adjunctions | `Adjunction/EpiMono` | explicit counit-epi and epi-reflection bridges, with mono/iso reflection consequences |
| Partial adjoints with covers | `Adjunction/PartialAdjoint` | epimorphic-cover criteria for total definedness and right-adjointness |
| Counits into `Type` | `Adjunction/TypeCounit` | `Adjunction.{counitTerminalIso,counitTerminalPoint,counitSection,counitSection_comp,counit_leftInverse,counit_isSplitEpi,faithful_of_preservesTerminal,reflectsMonomorphisms_of_preservesTerminal,reflectsEpimorphisms_of_preservesTerminal}`; source tag 05UX and component/specification bridges |
| Tensor-invertible objects | `Monoidal/Invertible`, `Monoidal/Invertible/{Closed,Duality}` | `MonoidalCategory.isInvertibleObject`, its left/right/existence criteria and explicit `ofTensorRight` bridge, chosen `inverse`, both unit comparison isomorphisms, closure and monoidal-functor preservation. `ExactPairing.ofTensorInverse` turns either tensor-inverse presentation into duality data; `isInvertibleObject.{exactPairing,inverseIso,inverseUnitIso,inverseTensorProductIso,mapInverseIso}` supplies choice comparison, tensor, unit, and monoidal-functor compatibility. The closed leaf owns `closed`, `inverseIsoIhom`, `ihomUnit`, `evaluationIsIso`, and `MonoidalClosed.RightInverse.{pairing,isoIhomUnit}`. |
| Tensor powers and monoidal-functor comparisons | `MonoidalCategory/TensorPower` | `MonoidalCategory.{tensorPowerWithDegreeZeroFunctor,tensorPowerWithDegreeZero,tensorPowerWithDegreeZeroMap,tensorPowerWithDegreeZeroMapIso}` owns powers with an explicit degree-zero object; the standard `{tensorPowerFunctor,tensorPower,tensorPowerMap}` API is its `𝟙_ C` specialization, with zero/successor map readouts and `tensorPowerMapIso`/`tensorPowerAddIso` bridges. `Functor.Monoidal.{tensorPowerIso,tensorPowerNatIso}` supplies comparisons for strong monoidal functors. Concrete ringed-site and affine-tilde APIs specialize these owners instead of rebuilding the recursion. |
| Picard groups | `Monoidal/Picard` | `MonoidalCategory.PicardGroup`, `mk`/`repr`, concrete representative comparisons for classes, zero, addition, negation, and functorial maps, additive `map`, and equivalence-induced `equiv`; commutativity is required only at the braided layer |
| Invertible quotient data | `Monoidal/InvertibleQuotient`, `Monoidal/InvertibleQuotient/Conormal` | `CategoryTheory.InvertibleQuotient.{object,isInvertible,hom}` stores the canonical invertible-object property, source-isomorphism transport `precomposeIso` and the induced equivalence `equivOfIso` preserve that target data, and `conormalObject` supplies the closed-monoidal construction; geometric projective bundles use these generic owners directly |
| Braided closed monoidal bridges | `Monoidal/Closed/{Braided,TensorInternalHom,Functoriality,Source}` | source-order currying and composition, iterated internal-Hom comparison, tensor/internal-Hom units, the concrete `tensorInternalHomComparison`, and the explicit-owner `MonoidalClosed.TensorInternalHom.comparisonOf` with all variance laws |
| Chosen right internal Homs | `Monoidal/RightInternalHom/{Basic,Adjunction,Enrichment,Computation,Naturality,Comparison,Comparison/Transpose,BraidedClosed,BraidedClosed/Source}`; stable aggregate `Monoidal/RightInternalHom` | `Basic` owns the bifunctor, parametrized adjunction, canonical maps, and choice iso; `Adjunction` owns curry/uncurry calculus; `Enrichment` owns identity/composition/transpose laws; `Computation` records identity transposes and triangle identities; and `Naturality` owns evaluation/coevaluation variable laws. Choice-comparison formulas live below `uniqueIso.{hom,inv}.app`; `uniqueIso.app.nestedIso` handles iterated internal Homs. `BraidedClosed/Source` identifies the canonical specialization's `comp`, `tensorLeft`, `coev`, and `compTranspose` with the `MonoidalClosed.Source` owners. |
| Pointwise monoidal preadditivity | `Monoidal/FunctorCategory` | the canonical `Monoidal.FunctorCategory.monoidalPreadditive` instance |
| Injective images | `Functor/Injective` | `Functor.isInjectiveObj`, its typeclass form, and product closure |
| Additive Hom transport | `Preadditive/HomCongr` | `Iso.homCongrAddEquiv` for additive transport across source/target isomorphisms |
| Right-exact additivity | `Preadditive/RightExact` | the canonical low-priority `PreservesFiniteColimits F → F.Additive` bridge, avoiding repeated local biproduct-instance assembly |
| Compact objects | `Preadditive/CompactObject`, `Preadditive/CompactObject/Relative`, `Pretriangulated/CompactObject/{Closure,Approximation,Factorization,Generation,Resolution}` | `IsCompactObject`, `IsCompactObjectOn`, `compactObjectSubcategory`, closure, generating-family approximation, finite factorization, and compact-generator resolution APIs |
| Additive extension constructions | `Pretriangulated/Extension/{Interval,Coproduct,Stage,Functor,Supremum}` | finite additive stages, bounded shifts, coproduct closure, functoriality, and supremum formulas |
| Linear triangulated equivalences | `Pretriangulated/Functor/RLinearEquivalence` | `RLinearTriangulatedEquivalence`, its inverse, and typeclass-visible shift, triangulated, and linear structures for both directions |
| Explicit colimit cocone maps | `Limits/ColimitCocone/{Morphism,Iso}` | shape-general `ColimitCocone.map` and `mapIso`, cocone-leg/descent equations, identity/composition laws, and selected-colimit comparisons without a global `HasColimit` requirement on the explicit layer |
| Indexed (co)product Hom equivalences | `Limits/Shapes/Products/HomEquiv` | `Limits.Pi.homEquiv` and `Limits.Sigma.homEquiv` package arbitrary indexed universal properties with coordinate and naturality APIs; `Limits.{prod,coprod}.homEquiv` are their walking-pair specializations |
| Sequential telescope maps | `Limits/Sequential` | telescope endomorphisms, coproduct computation/naturality, and finite-prefix cocones |
| Admissible short complexes | `ShortComplex/Admissible` | relative split admissible monos/epis and admissible short exact sequences |
| Split short complexes | `ShortComplex/Splitting` | uniqueness of the complementary section or retraction in a chosen splitting |
| Sequential homotopy colimits | `Pretriangulated/HomotopyColimit/{Definition,Presentation,RepresentedHom,Homological,Subsequence}` | intrinsic hocolim predicate and iso-closed object properties, explicit presentation morphisms and transport, represented-Hom short complexes, homological image comparisons, and subsequence invariance |
| Sequential homotopy limits | `Pretriangulated/HomotopyLimit/{Definition,Presentation,Comparison,RepresentedHom,Shift}` | intrinsic holim predicate and iso-closed object properties, explicit Milnor presentations and morphisms, cone comparisons, represented-Hom consequences, and finite-tail invariance |
| Idempotent-completeness criteria | `Idempotents/{Preadditive,Countable}`, `Pretriangulated/IdempotentComplete` | preadditive cokernel criteria, split-morphism criteria, and countable-(co)product specializations |
| Arrow kernel-cokernel normal forms | `Arrow/{KernelCokernel,ProjectionCoprojection}`, `Pretriangulated/KernelCokernel` | transport across arrow isomorphisms, biproduct projection-coprojection normal form, and pretriangulated kernel/cokernel equivalences |
| Orthogonal extension products | `Pretriangulated/Subcategory/Orthogonal` | canonical triangulated instances for `extensionProduct A A.rightOrthogonal` and `extensionProduct A.leftOrthogonal A` |
| Orthogonality across triangles | `ObjectProperty/Orthogonal/Triangle` | symmetric injectivity, surjectivity, vanishing, and local/colocal equivalence criteria for maps in distinguished triangles |
| Brown representability | `Pretriangulated/BrownRepresentability` | detecting factorization sets and the representability criterion for product-preserving contravariant homological functors |
| Triangle-morphism uniqueness | `Pretriangulated/TriangleMorphism/Uniqueness` | Hom-vanishing criteria which determine the middle component and give outer-component extensionality |
| Triangle zero cones, completions, and endomorphisms | `Pretriangulated/Triangle/{Zero,Completion,Endomorphism}` | fixed-morphism zero-cone criteria, completion comparison, and idempotent endomorphism calculus |
| Coproducts and binary biproducts of triangles | `Pretriangulated/Triangle/{Coproduct,Biproduct,Biproduct/Map}` | arbitrary coproducts, direct binary biproducts, universal maps, componentwise naturality, and distinguishedness criteria |
| Special and co-special triangles | `Pretriangulated/Triangle/Special` | shifted Hom exactness, factorization/zero-composite APIs, and isomorphism criteria for arbitrary triangles |
| Distinguished three-by-three diagrams | `Pretriangulated/ThreeByThree` | explicit six-triangle diagrams over a `CommSq`, their row/column views, four comparison `TriangleMorphism`s, and the triangulated existence theorem |
| Triangulated generation | `Pretriangulated/Generation/{Stage,Generated,Orthogonal,Comparison,Compact}` | positive object stages, canonical envelopes, and weak/strong/classical comparison APIs |
| Integer-indexed finite families | `IntFamily`, `Shift/ShiftedHom/Vanishing` | reverse zero extensions of finite object families and displaced-diagonal shifted-Hom vanishing predicates |
| Complex composable rows | `ComposableArrows/{Complex,ZeroPrecomp,ZeroPrecomp/Map,ZeroPrecomp/Functor}` | restriction to consecutive subrows, front/back truncation, compatible left precomposition, and functorial explicit zero padding with recursive component and tail computations |
| Finite and sequential Postnikov systems | `Pretriangulated/PostnikovSystem/{Recursive,Tower,Tower/Morphism,Construction,Stages,IntFamily,Morphism,LowLength,Precomp,Extension,Existence,Uniqueness}` | recursive finite systems, sequential towers and their componentwise morphisms, restriction to reversed finite rows and finite systems, successor construction, indexed stage triangles, comparison, existence, and Hom-vanishing uniqueness criteria |
| Total Postnikov-system projections and detection | `Pretriangulated/PostnikovSystem/Total/{Basic,Forget,Evaluation,Displayed,Faithful}` | `Total.forget` owns the row projection and hom-lift API, `row`/`aux`/`toRow` expose objectwise evaluation, `toDisplayed`/`ofDisplayed` and strict/based comparisons bridge the generic displayed model, and `joint` packages row plus all auxiliary `yMap` components with a reusable `Faithful` instance and componentwise equality criterion |
| Triangulated Grothendieck groups | `Pretriangulated/K0/{GrothendieckGroup,Additivity,Universal,Bifunctor,Euler}` | `TriangulatedK0`, object-class computations, distinguished-triangle lifts and extensionality, exact-functor maps and iso invariance, bifunctorial pairings, and alternating Euler maps of homological functors |
| Bounded-derived Grothendieck groups | `DerivedCategory/Bounded/K0` | the degree-zero map `Bounded.K0.fromAbelian`, Euler inverse `toAbelian`, and `AbelianK0 A ≃+ TriangulatedK0 (DerivedCategory.Bounded A)` |
| Bounded cohomology-in subcategories | `DerivedCategory/Bounded/CohomologyIn{,/K0}` | reusable degree-zero and lifted-homology functors, automatic homological/shift-support instances, and the weak-Serre `K₀` equivalence |
| Weak-Serre derived comparisons | `DerivedCategory/CohomologyIn/Comparison{,/Minus}` | the unbounded comparison, its two-stage bounded-above restriction, the `HasEpiLift` equivalence criterion, and separate full/faithful/essentially-surjective APIs |
| Derived Serre quotients | `DerivedCategory/SerreQuotient{,/Bounded}` | cohomology comparison, kernel identification, and unbounded plus `Plus`/`Minus`/`Bounded` localization interfaces |
| Sequential derived colimits | `DerivedCategory/Colimit/Sequential{,/Transport}` | canonical telescope cocone map `toCocone`, connecting morphism and presentation for termwise colimits, plus coproduct ownership and transport of the homotopy-colimit predicate across an isomorphism; activates the opt-in `CountableFromSequential` instance scope internally |
| Shift-vanishing subcategories | `Pretriangulated/Homological/ShiftVanishing{,/Interval,/Extension}` | one-sided and bounded vanishing, exact interval closure, and additive-extension amplitude bounds |
| Contravariant cohomological rows | `Pretriangulated/Homological/Opposite/FiveTerm` | the concrete centered five-term row and its exactness on distinguished triangles |
| Admissible subcategories | `Pretriangulated/Admissible{,/Decomposition,/Orthogonal,/Pair,/Localization}` | one- and two-sided admissibility, partial-adjoint domains, double orthogonals, semiorthogonal pairs, and named Verdier-quotient comparisons |
| Fixed-endpoint and Yoneda extensions | `Abelian/Extension/{Basic,Isomorphism,Yoneda,Yoneda/Quotient,Yoneda/Ext,PullPush,BaerSum,Ext,ThreeByThree,Classification}` | concrete extensions and exact rows, quotient/head computations, comparison with all positive-degree `Ext`, endpoint base change, Baer sum, and the three-by-three criterion for a zero Yoneda product |
| Abelian Grothendieck groups | `Abelian/GrothendieckGroup`, `Abelian/GrothendieckGroup/{Additivity,Functor,TwoPeriodic}` | `AbelianK0`, its universal lift, additive formulas, exact-functorial maps, and two-periodic homology cancellation |
| Serre quotients and their Grothendieck groups | `Abelian/SerreQuotient`, `Abelian/GrothendieckGroup/SerreQuotient` | canonical quotient exactness and factorization data, the induced K₀ sequence, surjectivity, and its kernel characterization |
| Injective characterizations | `Abelian/Injective/{Characterizations,Ext}` | exact represented functors, split short exact sequences, and the optional `Ext¹` criterion |
| Injective dimension from Ext | `Abelian/Injective/Dimension/Ext` | fixed-target and uniform degreewise Ext-vanishing criteria under the canonical `HasInjectiveDimensionLT` owner |
| Integer-indexed injective resolutions | `Abelian/Injective/{Resolution,RightDerived}` | restriction of the canonical `ℤ`-indexed extension to the native `ℕ`-cocomplex, naturality, and homology comparison with ordinary right-derived functors |
| Projective characterizations | `Abelian/Projective/{Characterizations,Ext}` | exact corepresented functors, split short exact sequences, and the optional `Ext¹` criterion |
| K-projective vanishing | `Algebra/Homology/DerivedCategory/KProjective/Vanishing` | homotopy- and derived-category orthogonality from independent source/target bounds, with the adjacent homology-vanishing specialization |
| Injective/projective object-property bridges | `Preadditive/Injective/{Embedding,Closure}`, `Preadditive/Projective/Cover` | automatic mono embeddings into injectives, finite-product closure of injectives, projective epi covers, and the projective zero-object witness |
| Abelian short-complex criteria | `Abelian/{Yoneda,ShortComplex,SnakeLemma}` | Yoneda exactness detection, canonical kernel/cokernel rows, and the snake connecting morphism specification |
| Opposite additive structures | `Preadditive/Opposite`, `Abelian/Opposite` | the canonical forward product instance and explicit reverse preadditive and abelian constructions |
| Resolution Ext computations | `DerivedCategory/Ext/Resolution` | chosen-model-independent `CochainComplex.{InjectiveResolution,ProjectiveResolution}.extAddEquiv` |
| Derived Ext spectral sequences | `DerivedCategory/Ext/SpectralSequence`, `DerivedCategory/Ext/SpectralSequence/Functor` | target/source filtered, truncation/cohomology/stupid models with page-one, boundedness, convergence, and renumbering APIs; variance-correct Ext functors, stage/quotient maps, and their naturality computations |
| Object-property covers | `ObjectProperty/Cover{,/Opposite}` | `HasEpiCover`, `HasMonoEmbedding`, canonical top-property instances, monotone enlargement, and automatic `op`/`unop` duality |
| Full-subcategory functor restriction | `ObjectProperty/FullSubcategory/Restriction{,/Additive,/Identity,/Composition}` | canonical restriction and inclusion comparison, generic additive inference in a separate preadditive leaf, and coherent identity/composition comparisons |
| Retract-stable object properties | `ObjectProperty/Retract/{InverseImage,Lattice}` | automatic stability under functor inverse image and pointwise lattice operations |
| Retract-stable orthogonals | `ObjectProperty/Orthogonal/Retract` | automatic retract stability for the canonical left and right orthogonal object properties |
| Zero-object properties | `ObjectProperty/Zero` | isomorphism, retract, and triangulated closure of `IsZero`, yielding automatic kernel closure APIs |
| Lifted functor kernels | `Functor/Kernel/Lift` | invariance of `Functor.kernel` under restriction of the codomain to a full subcategory |
| Weak Serre classes | `ObjectProperty/WeakSerre` | `IsWeakSerreClass`, closure instances under its owner namespace, and `IsWeakSerreClass.Inclusion` exactness/finite-(co)limit API |
| Small injective closures | `ObjectProperty/InjectiveClosure` | `InjectiveClosure.ofProperty` and `.ofFamily`, producing small weak-Serre full subcategories with enough injectives from ambient enough injectives |
| Sequential inverse systems | `InverseSystem/{Basic,EventualIso,Milnor,Coproduct,ShortExact}` | object families, transition maps, final-successor factorizations and eventually-isomorphic tails, tail shifts, Milnor difference/product maps and naturality, countable coproducts, and stagewise exactness |
| Constant integer sheaves | `Sites/ConstantSheaf/Integer` | `constantIntegerSheaf J`, the `Γ(F) ≃ Hom(ℤ, F)` carrier/additive comparisons and their naturality; coefficient corepresentability is mathlib's `AddCommGrpCat.uliftZMultiplesAddEquiv` |
| Constant ideal-power quotient sheaves | `Sites/ConstantSheaf/IdealPower` | `Λ / I^n` quotient stages, transition maps, and their constant-sheaf inverse system |
| Homology of simplicial presheaves | `Sites/Simplicial/Homology` | `SimplicialPresheaf.Homology.{complexFunctor,functor,constZeroIso}` and their object/map computation API |
| Augmented simplicial-presheaf homology | `AlgebraicTopology/SimplicialObject/Augmented/Over`, `Sites/Simplicial/{Augmented,Augmented/LocalHypercover,Augmented/Homology}` | topology-independent degree-zero/degree-one matching maps; Cech degree-zero comparison; the morphism-property local-hypercover predicate; local-hypercover homology and coskeletal comparison criteria |
| Change-of-index (co)limit functors | `Limits/ChangeOfIndex` | `colimitComparison` and `limitComparison` own maps induced by reindexing plus their leg, uniqueness, and two-sided naturality APIs; `colimitPreNat` and `limitPreNat` bundle restriction maps when all shapes exist, with `.app`, `.id_app`, and `.comp_app` exposing the indexing-functor identity and composition laws. |
| Pointwise Kan-extension maps and exact image values | `Functor/{KanExtension/AtImage,LeftKanExtension/ColimitMap,RightKanExtension/LimitMap}` | `LeftKanExtension.colimitMap` and `RightKanExtension.limitMap` specialize generic change-of-index comparisons to comma categories. `LeftKanExtension.AtImage` and `RightKanExtension.AtImage` give the symmetric exact values at objects in the image of a fully faithful functor, including arbitrary-leg formulas and the pointwise unit/counit instances. |
| Right Kan extension transitivity | `Functor/RightKanExtension/Transitivity` | `RightExtension.precomp₂` is the concrete pasting functor dual to Mathlib's left-extension construction. Its `isKan`, `isKanOf`, and `isKan_iff*` declarations expose pasting and cancellation at the canonical Prop-valued property layer, without replacing data-bearing `IsUniversal` witnesses by placeholders. |
| Limits of individually chosen right Kan extensions | `Functor/RightKanExtension/Limits` | `RightKanExtension.{map,diagram}` and `RightKanExtension.limit.{cone,sourceCone,lift,isLimit,iso}` require extensions only at the objects of one diagram and its limit. `prod` and `pullback` provide shape-specific cones, explicit universal lifts, comparison isomorphisms, and both projection formulas without constructing a global `ran` functor. |
| Reindexed coproduct morphisms | `Limits/Coproduct/Reindex` | `Sigma.descReindex` and its injection, identity, and composition APIs |
| Finite connected (co)limits | `Limits/FiniteConnected/{Basic,Equivalence,Preserves}`; umbrella `Limits/FiniteConnected` | `HasFiniteConnected{Limits,Colimits}` and `PreservesFiniteConnected{Limits,Colimits}` are universe-stable owners. Shape projections have priority `90`, below Mathlib's full finite owner, so full hypotheses preserve its canonical `limit` witness while connected-only hypotheses still infer automatically. The layer also provides `ofSize`, finite specialization, low-priority `comp`, natural-isomorphism, opposite, equivalence, and pullback/equalizer criteria. |
| Finite nonempty (co)limits | `Limits/FiniteNonempty/{Basic,Criteria,Equivalence,Preserves,Preserves/Criteria}`; umbrella `Limits/FiniteNonempty` | `HasFiniteNonempty{Limits,Colimits}` and `PreservesFiniteNonempty{Limits,Colimits}` mirror the connected owners. Their direct arbitrary-universe shape projections use priority `95`; the derived connected bridges remain at `90`. Thus an explicit nonempty owner is used directly, while Mathlib's priority-`100` full finite witnesses remain canonical whenever they apply. Generator criteria, equivalence transport, composition, natural-isomorphism, and opposite bridges remain independently importable. |
| Finite wide (co)pullbacks | `Limits/WidePullback/Finite` | `HasPullbacks.widePullbackShape` supplies all limits of a finite wide-pullback shape from pullbacks, with the dual `HasPushouts.widePushoutShape`. Shape-level instances avoid the cycle that an aggregate `HasPullbacks → HasFiniteWidePullbacks` instance would create with Mathlib's reverse inference. |
| Preorder-indexed inverse systems | `InverseSystem/Preorder` | inverse-system alias, transition maps, composition, and upper-tail restrictions for arbitrary preorders |
| Predecessor limits | `InverseSystem/PredecessorLimit` | strict-predecessor restrictions, their canonical stage cones and stage-to-limit comparisons, and projection specifications for partially ordered inverse systems |
| Mittag-Leffler towers | `InverseSystem/MittagLeffler/{AddCommGrp,Envelope,Shift,ShortExact}` | categorical image stabilization, finite-prefix-product Mittag-Leffler envelopes and their monomorphic comparison, the `AddCommGrpCat`/underlying-`Type` bridge, tail invariance, and short-exact transfer criteria |
| Countable Mittag-Leffler limits | `InverseSystem/MittagLeffler/CountableLimit` | short exactness of countable directed abelian-group inverse limits using mathlib's underlying-type Mittag-Leffler predicate |
| Sequential Mittag-Leffler limits | `InverseSystem/MittagLeffler/Limits` | formal left exactness, short exactness under image stabilization, and exact four-term tails |
| Homology of sequential limits | `InverseSystem/MittagLeffler/Homology` | the degree-uniform `limit.post` homology comparison under Mittag-Leffler and essential-constancy hypotheses |
| Retracts of limit data | `Limits/Retract` | transport of `HasLimit` and `HasColimit` across functor retracts |
| Colimits of binary biproducts | `Limits/BinaryBiproduct/Colimit` | explicit pointwise-biproduct cocones, the comparison isomorphism, and the colimit-existence criterion |
| Binary biproduct existence | `Limits/BinaryBiproduct/Existence` | equivalence of binary product and coproduct existence in a preadditive category |
| Constant-family biproduct functor | `Limits/Shapes/Biproducts/Diagonal` | `Limits.biproduct.diagonal` packages the biproduct of a constant `J`-family under the exact objectwise `HasBiproduct` Pi-instance; its componentwise map, natural inclusions, and natural projections are shared by coefficient-indexed constructions without requiring preadditivity or all (co)products of shape `J` |
| Constant-family coproduct functor | `Limits/Shapes/Coproducts/Diagonal` | `Limits.Sigma.diagonal` packages the coproduct of a constant `J`-family under the exact objectwise `HasCoproduct` Pi-instance, together with object/map formulas and its natural family of inclusions |
| Constant-family product functor | `Limits/Shapes/Products/Diagonal` | `Limits.Pi.diagonal` is the strictly dual constant-product owner, requiring only objectwise constant products and exposing object/map formulas and its natural family of projections |
| Zero-object bridges | `Limits/ZeroObject` | construction of `IsZero` from compatible initial and terminal structures, and the factorization criterion `IsZero.factors_through_iff_eq_zero` |
| One-object functor properties | `SingleObj/MapProperties` | `MonoidHom.toFunctor.{faithful_iff_injective,full_iff_surjective,fullyFaithful_iff_bijective,isEquivalence_iff_bijective}` gives the monoid-level criteria, with the group-specific `fullyFaithful_iff_isIso` and `isEquivalence_iff_isIso` at the same owner |
| Filtered-colimit comparison maps | `Filtered/{Colimits,ColimitComparisons}` | `Types.FilteredColimit.{preservesFiniteConnectedLimits,preservesFiniteConnectedLimits_of_postcomposition}` returns the reusable `PreservesFiniteConnectedLimits` class, with `preservesLimitsOfShape_of_postcomposition` as the explicit-shape bridge; `prodComparison.colim.{ι.{fst,snd},surjective,surjective_of_commonSuccessors}` and `AddCommGrpCat.colimitComparison.{ι,ι_apply,naturality,surjective*}` provide representative computations, naturality, and weak-filteredness consequences |
| Essentially constant diagrams | `Filtered/EssentiallyConstant/{Diagram,Limits,Limits/Comparison,Representability,Transport,FullSubcategory,FullSubcategory/Comparison,Retract,Biproduct}` | terminal/initial-index and canonical (co)limit presentations, selected-to-chosen `colimitIso`/`limitIso` comparisons with leg computations, transport along final/initial reindexing, reflection through retract-closed full subcategories, explicit value comparison across a full-subcategory inclusion and final/initial change of index, retract stability, and symmetric filtered/cofiltered biproduct criteria; `Cocone/Cone.comparison.{ι,naturality}` owns the Hom-colimit maps, while `Is{Co,}filtered.IsEssentiallyConstant.{tfae,comparison.*,stageMap.iff_exists}` provides aggregate and direct representability criteria. |
| Filtered modulo a kernel | `Filtered/ModuloKernel` and `/Transport` | `IsFilteredModuloKernel` and `IsCofilteredModuloKernel` own the elementwise quotient conditions. Postcomposition, natural-isomorphism transport (`ofIso`/`iff_of_iso`), and reindexing along an equivalence (`whiskerEquivalence`/`whiskerEquivalence_iff`) are neutral APIs, so applications do not reconstruct kernel quotients after changing presentations. |
| Sequential tail decompositions | `InverseSystem/TailDecomposition` | `TailDecomposition.HasLimit` and its essential-constancy bridge |
| Preorder tail biproduct decompositions | `InverseSystem/TailBiproduct` | fixed-summand tail decompositions, eventual-zero complements, and the pretriangulated essential-constancy criterion |
| Additive inverse-system ranges | `InverseSystem/EventualRange` | `Functor.eventualRangeAddSubgroup`, `stableImage`, and `mem_stableImage_iff` |
| Eventual split (co)limits | `Filtered/EssentiallyConstant/Split` | stable split stages and the essential-constancy criterion |
| Binary biproduct transport | `Limits/BinaryBiproduct/Map` | `BinaryBiproductData.map` with coordinate computations |
| Countable coproduct bridge | `Limits/Countable`, `Abelian/GrothendieckAxioms/Countable` | theorem-level bridges and the opt-in `CountableFromSequential` scope, combining sequential colimits, Mathlib's canonical finite biproducts, and `CountableAB4` without a global instance-search cycle |
| Image and kernel subobjects | `Subobject/{Image,Kernel,Quotient}` | image calculus, kernel pullbacks, and subquotient maps |
| Coimage-image comparison | `Abelian/CoimageImage` | the canonical coimage-to-image comparison and its source-facing uniqueness property |
| Sequential pro-objects | `Pro/Sequential/Shift` | `Pro.SequentialHom.ofShiftNatTrans` |
| Filtered objects | `Filtration/Strict` | `FilteredObject.Hom.Strict` and quotient/image criteria |
| Abelian strict filtered morphisms | `Filtration/Strict/Abelian` | canonical filtered kernels, coimages, images, cokernels, exact rows, and comparison maps |
| Filtered kernel and cokernel universality | `Filtration/Strict/Universal` | canonical `kernelLift` and `cokernelDesc`, computation and uniqueness, and explicit kernel/cokernel fork owners |
| Finite filtered kernels and cokernels | `Filtration/Strict/FiniteKernelCokernel` | finite induced and quotient filtrations, with source-kernel and target-cokernel specializations |
| Finite-filtration strictness criteria | `Filtration/Strict/Finite` | associated-graded detection of isomorphisms and exactness, including the six-way strictness criterion |
| Homology of strict filtered short complexes | `Filtration/Strict/Homology` | graded cycles, boundaries, homology projections, subquotient short exactness, and the canonical graded-subquotient comparison |
| Finite filtered objects | `Filtration/{Finite,FinitePreadditive}` | `FilteredObject.IsFinite`, finite-filtration separation/exhaustivity, its full subcategory, and the canonical preadditive/zero-morphism presentation |
| Functorial filtered objects | `Filtration/Map` | `DecreasingFiltration.map`, `FilteredObject.Hom.map`, `FilteredObject.mapFunctor`, and `FilteredObject.Finite.mapFunctor`; zero-morphism preservation is inferred from the mapped functor's premise |
| Left-exact filtered functors | `Filtration/LeftExact` | automatic mono/zero-morphism/additivity bridges and the finite-filtered functor induced by `C ⥤ₗ D` |
| Zero objects of finite filtrations | `Filtration/ZeroObject` | the canonical filtered zero object, finite-zero predicate, and the `ContainsZero` instance yielding `HasZeroObject Fil^f(C)` |
| Filtered complex foundations | `Filtration/Complex/{Basic,Finite,FiniteCategory,FiniteAcyclic,FiniteReplacement}` | `FilteredComplex`, termwise finite filtrations, the category/inclusion/lift API for finite filtered complexes, finite-filtered associated-graded and homotopy bridges, abelian acyclicity compatibility, and strict filtered-injective replacements |
| Filtered stage sequences | `Filtration/Complex/{StageSequence,NegStage}` | functorial antitone sequences of filtration stages, their canonical cocones and map computations, with the negative-index specialization used by truncation towers |
| Bounded filtered replacements | `Filtration/Complex/BoundedReplacement{,/GE,/LE,/Support,/Square,/Functor,/Vanishing}` | explicit lower and upper filtered truncations, universal descent/lift maps, functors and projection/inclusion natural transformations, associated-graded quasi-isomorphism calculus, canonical bounded squares, and source-facing vanishing criteria |
| Brutal truncation towers | `Algebra/Homology/CochainComplex/{Filtration/Stupid/Functor,Truncation/Brutal,Truncation/Brutal/Trunc,Truncation/Brutal/Trunc/Step,Truncation/Brutal/Colimit,Truncation/Brutal/Derived/Postnikov}` | functorial stupid filtrations, general and negative-stage brutal towers, the `stupidTrunc` model, successive short exact rows, natural colimit comparison, and the derived Postnikov specialization |
| Filtered cochain-complex vocabulary | `Filtration/Complex/Cochain` | `FilteredCochainComplex`, its underlying complex, stages, and graded pieces |
| Finite filtered derived categories | `Filtration/Derived/{Quotient,Triangulated,AssociatedGraded,Bounded,BoundedQuasiIso,BoundedLocalization,BoundedFunctor,BoundedFunctor/{AssociatedGraded,AssociatedGraded/Computation,GradedPiece/Computation,Forget/Computation,Comparison},Injective,LeftExact,LeftExact/SpectralSequence,Preadditive,InjectiveHomotopy}` | `Quotient` owns the canonical `finiteQuasiIso.Localization` carrier and `Q`; `Triangulated` is the optional Verdier enhancement; `AssociatedGraded`, `GradedPiece`, `Forget`, and `Graded` expose proof-stable `canonical*` entries while retaining explicit-certificate descent for transport-sensitive uses, with computation leaves for both interfaces; the bounded-functor leaves provide symmetric whole-associated-graded, graded-piece, and forgetful functors, bounded-to-unbounded inclusion comparisons, and map-level factorization computations; the remaining leaves provide bounded subcategories/localizations, the finite filtered-injective model, left-exact bounded-below derived functors and their filtered spectral sequence, normalized preadditive homotopy images, and the cochain-level null-homotopy bridge; `Filtration/Derived` is the convenience import |
| Grothendieck spectral sequences | `Algebra/Homology/SpectralSequence/Grothendieck/{Basic,Map,Map/Category,Existence}` | Neutral realization data, page-two/abutment targets, filtered-complex and spectral-sequence maps, identity/composition/naturality, and the canonical bounded-below right-derived existence specialization; `Existence.canonical` is the reusable type owner, while `nonempty` and `existsMap` expose choice only through propositions. |
| Derived cohomology splittings | `DerivedCategory/TruncationSplitting` | `ShiftedCohomology.{family,on}` and the Ext-vanishing decompositions in `ShiftedCohomology.Split` |
| Filtered-object functors | `Filtration/Functors` | neutral stage, quotient, and associated-graded functors with object-level computation/naturality API; this is the owner imported by arbitrary homological-complex layers |
| Filtered complex functors | `Filtration/Complex/Functors` | cochain-specialized bridge (`FilteredComplex.underlying`, stages, comparisons, and graded pieces) built on `Filtration/Functors` |
| Filtered complex cohomology | `Filtration/Complex/Cohomology` | source-facing cochain bridge to `HomologicalComplex.Filtered.Homology`; the arbitrary-shape stage maps and induced filtration are owned by `Filtration/HomologicalComplex/Homology` |
| Filtered-complex spectral sequences | `Filtration/Complex/{SpectralSequence,SpectralSequenceComparison}` | initial-page comparisons, association data, functoriality, and the page-one isomorphism criterion for filtered-complex spectral sequences |
| Filtered-complex convergence | `Filtration/Complex/Convergence` | boundedness from finite term filtrations, explicit `E∞` comparison, convergence, and weak-Serre dévissage |
| Stagewise convergence criteria | `Filtration/Complex/ConvergenceCriteria` | eventual stage-cohomology vanishing/stabilization and associated convergence |
| Representative convergence criteria | `Filtration/Complex/ConvergenceRepresentatives` | concrete eventual-cycle/boundary equalities and their intrinsic convergence bridges |
| Filtered Euler characteristics | `Filtration/Complex/EulerCharacteristic` | page support, weak-Serre closure, and page/cohomology Euler-characteristic comparison |
| Filtered-complex infinity pages | `Filtration/Complex/InfinityPage` | cohomology graded pieces as subquotients of explicit or canonical limit pages |
| Filtered-complex first pages | `Filtration/Complex/PageOne` | two-step quotient sequence, boundary differential, and filtration-raising specialization |
| Filtered homological-complex homology | `Filtration/HomologicalComplex/Homology` | canonical stage complexes, stagewise homology maps, and the induced filtration on homology for arbitrary complex shapes; cochain consumers reuse this owner through `Complex/Cohomology` |
| Filtered homological-complex convergence | `Filtration/HomologicalComplex/Convergence` | category-general weak convergence, separated/exhaustive homology filtrations, and abutment criteria |
| Convergence from representatives | `Filtration/HomologicalComplex/ConvergenceRepresentatives` | cycle/boundary representative predicates and bridges to intrinsic convergence and abutment |
| Two-step filtered-complex quotients | `Filtration/HomologicalComplex/TwoStep` | the shape-independent short exact sequence `gr^(p+1) K ⟶ F^p K / F^(p+2) K ⟶ gr^p K` and its homology boundary |
| Filtered differential-object spectral sequences | `Filtration/HomologicalComplex/SpectralSequence` | canonical finite-page representatives, all-page differential compatibility, and limit-page subquotient comparisons |
| Complete filtrations | `Filtration/Complete` | quotient towers, `IsComplete`, and finite-filtration completeness |
| Sequential colimit filtrations | `Filtration/Sequential` | `SequentialColimitFiltration`, its cocone/colimit comparison, and telescope short-exact API |
| Sequential inverse filtrations | `Filtration/SequentialInverse{,/Milnor}` | chosen-limit data and transition rows, followed by product comparisons and Milnor short complexes |
| Filtered-morphism page representatives | `Filtration/Morphism/PageRepresentatives` | finite and eventual cycle/boundary representatives attached to one filtered morphism |
| Filtration-shifting morphisms | `Filtration/MorphismShift` | `FilteredObject.Hom.RaisesFiltrationBy` and induced shifted stage/graded-piece maps |
| Filtered weak-Serre dévissage | `Filtration/WeakSerre` | reconstruction of weak-Serre membership from a finite filtration's graded pieces |
| Filtered injectives | `Filtration/Injective` | `FilteredObject.IsFilteredInjective` and degreewise injectivity of associated graded pieces |
| Finite filtered injectives | `Filtration/FiniteInjective{,/Splitting,/Factor,/Embedding,/Extension,/Extension/Homotopy,/Limits}` | `IsFilteredInjective`, its full subcategory and forgetful functor, splitting and extension across strict monomorphisms, strict embeddings, additive filtered extensions, their bounded-below homotopy action and forgetful comparison, and the canonical zero-object/binary-biproduct instances |
| Filtered biproducts | `Filtration/Biproduct` | stagewise `DecreasingFiltration.biprod` |
| Filtration lattice criteria | `Filtration/Lattice` | exhaustive and separated indexed filtrations as `iSup`/`iInf` conditions |
| Ordinal smallness | `MorphismProperty/OrdinalSmall` | `I.IsOrdinalSmall A α` for ordinal-indexed `I`-diagrams |
| Formal coproduct functoriality | `Limits/FormalCoproduct/Map` | componentwise `FormalCoproduct.map` with object and morphism computation lemmas |
| Formal coproduct products | `Limits/FormalCoproduct/Products` | binary products of formal coproducts inherited componentwise |
| Formal coproduct equalizers | `Limits/FormalCoproduct/Equalizers` | equalizers inherited from the component category |
| Formal coproduct finite limits | `Limits/FormalCoproduct/FiniteLimits` | finite limits from terminal objects and pullbacks |
| Formal coproduct evaluation exactness | `Limits/FormalCoproduct/Exact` | exactness of fixed-object `FormalCoproduct.evalOp` evaluation under exact products |
| Formal-coproduct presheaves | `Limits/FormalCoproduct/Presheaf` | the representable-presheaf sigma API `FormalCoproduct.toPresheaf` |
| Formal-coproduct presheaf preservation | `Limits/FormalCoproduct/Presheaf/Preserves` | direct coproduct- and limit-preservation instances for `FormalCoproduct.toPresheaf` |
| Formal coproduct object membership | `Limits/FormalCoproduct/Objects{,/Simplicial}` | ordinary/fixed-target `objectsIn` and its topology-independent simplicial degreewise extension |
| Fixed-target formal coproducts | `Limits/FormalCoproduct/{Over,Augmentation}` | `forgetOver`, `ofArrows`, `toSieve`, and the canonical augmentation |
| Singleton formal coproducts | `Limits/FormalCoproduct/Singleton` | `coproductSingleton`, its canonical and morphism-induced maps, naturality, composition, and component computations |
| Singleton presheaf comparisons | `Limits/FormalCoproduct/Singleton/Presheaf` | the presheaf map induced by a chosen singleton-coproduct replacement |
| Fixed-target singleton formal coproducts | `Limits/FormalCoproduct/Singleton/Over` | slice-family singleton replacement, canonical and morphism-induced maps, naturality, and forgetful computations |
| Degreewise singleton replacements | `Limits/FormalCoproduct/Singleton/Simplicial` | topology-independent `FormalCoproduct.Over.IsDegreewiseCoproductSingleton` |
| Slice binary products | `Limits/Over/Products` | the reusable `Over.instHasBinaryProductsOfHasPullbacks` instance |
| Slice and coslice finite connected (co)limits | `Limits/{Over,Under}/FiniteConnected` | `Over.{hasFiniteConnectedLimits,Forget.preservesFiniteConnectedLimits,Map.preservesFiniteConnectedLimits}` and the dual `Under.{hasFiniteConnectedColimits,Forget.preservesFiniteConnectedColimits,Map.preservesFiniteConnectedColimits}` aggregate existence, forgetful creation, and base-change preservation. |
| Slice-product right adjoints | `Limits/OverPost` | `TwoSquare.overPost.rightAdjointIso` |
| Terminal slice representable | `RepresentablePresheaf/Over` | `Over.Yoneda.mkIdIsoTerminal` |
| Unique presheaf sections on a predicate | `Presheaf/UniqueSections` | `Presheaf.HasUniqueSectionsOn` and its objectwise elimination API |
| Presheaf fibers and Kan extension | `Functor/PresheafFiber{/Map,Pushforward}` | `Functor.presheafFiber`, `NatTrans.presheafFiber`, `presheafFiberCostalkAdj`, and `lanCompPresheafFiberIso` |
| Finite connected limits of left Kan extensions | `Functor/LeftKanExtension/FiniteConnectedLimits` | `Functor.LeftKanExtension.preservesFiniteConnectedLimits` is the aggregate canonical instance for `Type`-valued presheaves; `Pullbacks.ofEqualizers` is the shape-level construction and its projection instances recover individual shapes. |
| Type-valued over-fiber elements | `Functor/TypeValued/Over` | `FunctorToTypes.FromOverFunctor.elementsEquivalence`, the computational category-of-elements/over-category bridge |
| Type-valued sections at initial and terminal objects | `Functor/SectionsTerminal` | initial evaluation and reconstruction for compatible sections of any `Type`-valued functor, its contravariant terminal specialization, and slice-terminal naturality formulas |
| Constant diagrams and endpoint evaluation | `Functor/Const/Adjunction` | `IsInitial.{constTo,constHomEquiv,constAdj}` and the dual `IsTerminal.{toConst,evalHomEquiv,evalAdj}` reconstruct natural transformations and expose the corresponding adjunctions without target-category (co)limits |
| Slice-forgetful left Kan extensions | `Functor/Over/LeftKanExtension` | `Over.Forget.LeftKanExtension.{objIsoSigma,fiberIsoMk,fiberIso}` owns the objectwise sigma and fibre charts; `objIsoSigma.{hom_unitApp,hom_map,inv_mk}` and `fiberIso{Mk}.inv_val` expose both directions, while `preservesFiniteConnectedLimits` is the aggregate instance with pullback/equalizer specializations. |
| Finite-cover lifts of covariant fibers | `Sites/Family/CoverLifting` | source-to-target `NatTrans.HasFiniteCoverLifts`, target-functor `Functor.HasFiniteCoverLifts`, and canonical `Functor.FiniteCoverLiftRequest` data, transport, realization, and `IsSolvedBy` APIs |
| Fixed-target family covering relations | `Sites/Family/Covering` | canonical finite reindexing, `Refines`, combinatorial and tautological equivalence, and their presieve/sieve bridges |
| Sieve-preserving precoverage comparison | `Sites/Precoverage/Comparison` | `Precoverage.coversUpTo` and topology/sheaf transfer along any relation preserving generated sieves |
| Common ambient combinatorial covers | `Sites/Precoverage/Combinatorial` | `Precoverage.coversUpToCombinatorialEquivalence` and the induced equality of Grothendieck topologies |
| Tautological closure of precoverages | `Sites/Precoverage/Tautological` | `Precoverage.tautologicalClosure`, tautological cover comparison, inherited stability, and topology invariance |
| Pretopology comparison bridges | `Sites/Pretopology/Comparison` | tautological-cover and refinement criteria transported to generated topologies and sheaf conditions |
| Global sections through terminal sheaves | `Sites/GlobalSections/{Terminal,Equalizer,ToposMorphism}`, `Sites/FilteredColimit/GlobalSections` | `Sheaf.ΓObjEquivTerminalHom`, its universe-lifted natural form, the generic `ΓRes_equalizes`, terminal-cofork equalizer transport, `MorphismOfTopoiIn.pushforwardCompΓIso`, the class-shaped `GrothendieckTopology.QuasiCompact.HasTestSet`, and `Sheaf.FilteredColimit.GlobalSections.{comparison,ι_comparison,preservesFilteredColimits}` |
| Global sections under direct image | `Sites/GlobalSections/Naturality` | `Sheaf.globalSectionsPushforwardNat` for continuous functors of sites |
| Coefficient functors on slice sheaves | `Sites/Over/SheafCompose` | `GrothendieckTopology.HasSheafCompose.over` transports canonical sheaf-composition evidence to every slice topology. |
| Sheaf-theoretically empty object basics | `Sites/SheafTheoreticEmpty/Basic` | the intrinsic bottom-sieve definition and pullback stability of `GrothendieckTopology.IsSheafTheoreticallyEmpty` |
| Sheaf-theoretically empty object sections | `Sites/SheafTheoreticEmpty/Sections` | terminality of arbitrary sheaf sections and universe-polymorphic unique sections |
| Sheaf-theoretically empty object characterizations | `Sites/SheafTheoreticEmpty` | initial sheafified representables, named bottom-sieve/sheafification equivalences, and the textbook `TFAE` bridge |
| Site-layer architecture and descent ownership | [`Sites/ARCHITECTURE.md`](Sites/ARCHITECTURE.md), [`Sites/Descent/ARCHITECTURE.md`](Sites/Descent/ARCHITECTURE.md) | canonical Mathlib `Pseudofunctor.DescentData`, chosen-overlap adapters, family-local pullback assumptions, indexed/Hom-presheaf transport, and the topology/sheaf boundary; chapter files remain recall consumers |
| Absolute glueing of sheaves | `Sites/Descent/AbsoluteGlueing` | `GrothendieckTopology.AbsoluteGlueing`, `AbsoluteGlueing.FromSheaf.functor`, `AbsoluteGlueing.ToSheaf.functor`, `AbsoluteGlueing.ToSheaf.OverIso`, and `AbsoluteGlueing.sheafEquivalence` |
| Categorical gluing descent | `GlueData` | `GlueData.{CompatibleFamily,desc,descFamily,ι_descFamily,descFamily_unique,homEquiv,homEquiv_apply,homEquiv_symm_apply,hom_ext}` owns the generic multicoequalizer mapping property. The bundled `CompatibleFamily`/`descFamily` surface is the reuse-first API; the separated family/proof `desc` form remains a thin compatibility bridge. |
| Sheafified sieve inclusions | `Sites/Sheafification/Sieve` | `Sieve.mem_iff_W_functorInclusion` under the necessary universe-lift sheafification-preservation hypothesis |
| Free abelian sheafified representables | `Sites/Sheafification/FreeAbelianRepresentable` | `GrothendieckTopology.FreeAbelianRepresentable.{functor,obj,map,homEquiv,homAddEquiv,homSectionsEquiv,sectionsIso,sectionsMap_surjective}` owns the sheafify-then-free construction, its raw/canonical-sections naturality API, and injective-section surjectivity; `Sheaf.composeAndSheafify.free_preservesMonomorphisms` owns the generic mono bridge |
| Sheafified free abelian Yoneda presheaves | `Sites/Sheafification/FreeAbelianYoneda{/Weak}` | `GrothendieckTopology.FreeAbelianYoneda.{functor,obj,map,homEquiv,homAddEquiv,homSectionsEquiv}` owns the distinct free-then-sheafify construction: weak sheafification suffices for raw evaluation, while additive canonical sections require `HasSheafify` |
| Finite connected limits of sheaf pullback | `Sites/Pullback/FiniteConnectedLimits` | `Functor.SheafPullback.preservesFiniteConnectedLimits` is the aggregate canonical instance; `Pullbacks.ofEqualizers` and its projection instances expose the pullback/equalizer criterion without duplicating the owner. |
| Sheaf image through coefficient functors | `Sites/Pullback/SheafCompose` | `Functor.sheafPushforwardContinuous.comp_sheafCompose` and the constructed/abstract `sheafPullback.compSheafComposeIso` comparisons |
| Almost cocontinuous site functors | `Sites/AlmostCocontinuous` | `Sieve.almostPullback`, `Functor.IsAlmostCocontinuous`, and cover-lifting bridge APIs |
| Almost-cocontinuous sheafification comparison | `Sites/AlmostCocontinuous/Sheafification` | explicit and `Presheaf.HasUniqueSectionsOn`-instance-driven invertibility of the continuous sheafification comparison |
| Almost-cocontinuous colimits | `Sites/AlmostCocontinuous/Colimits` | `Functor.IsAlmostCocontinuous.pushforwardContinuous_preservesFiniteConnectedColimits` is the aggregate preservation instance with all source hypotheses explicit; individual pushout/coequalizer shapes use `PreservesFiniteConnectedColimits.preservesColimitsOfShape`. |
| Almost-cocontinuous exactness | `Sites/AlmostCocontinuous/Exactness` | exactness of continuous direct image on sheaves and sheaves of modules |
| Fully faithful functors of sites | `Sites/FullyFaithful` | unit/counit isomorphisms and fully faithful sheaf pullback for continuous, cocontinuous site functors |
| Locally injective type-valued sheaves | `Sites/LocallyInjective` | `Sheaf.isLocallyInjective_iff_mono` |
| Locally surjective type-valued sheaves | `Sites/LocallySurjective` | `Functor.PreservesLocallySurjective`, mapped-map, epi, pushout/coequalizer, and pullback bridges |
| Cover-dense continuous functors of sites | `Sites/DenseSubsite/Reflection` | local injectivity/surjectivity reflection and the direct-image mono/epi reflection instances |
| Dense subsites on slice sites | `Sites/DenseSubsite/Over` | `Functor.IsDenseSubsite.overPost` |
| Finite refinement of site covers | `Sites/FiniteRefinement` | chosen-cover and sieve-saturated finite-refinement properties, `GrothendieckTopology.HasFiniteRefinement.hasEnoughPoints`, and `Point.Fiber.of_finite_cover_lifts` |
| Scheduled point-refinement saturation | `Sites/Point/Refinement/Saturation/{Target,TargetDiagram,Refinement,RefinementDiagram,RefinementAdvance,RefinementTower,SeparatingStage,Stage/{Basic,Category},Diagram,Specialization/{Separating,Stage,Diagram,Tower},Advance,Tower,Limit,Scheduled/{Basic,Computations,Step/{Basic,Computations},Prefix/{Basic,Minimal,Operations,Successor,Adapters,Computations},OpenTower/{Basic,Operations,Computations,Terminal}}}` | Source-free `Target`, unseparated `RefinementStage`, separating `SeparatingStage`, and scheduled `Stage` form a factorized forgetful chain. Hom projections, request preservation, bundled-order-hom reindexing, telescope inclusions, request naturality, and tower forgetful bridges are exposed once at their neutral owners. `Step` owns one-request extension data with explicit existence/choice specifications; `Prefix` owns closed/open initial segments, minimal and successor APIs, and scheduled-diagram equivalences; `OpenTower` is equivalent to the terminal top prefix and supplies unambiguously named terminal-diagram adapters in both directions. Specialization and computation leaves remain narrow, while `Saturation` is only the broad convenience import. |
| Cardinally bounded precoverage covers | `Sites/Precoverage/Cardinality` | raw-presieve and chosen-generating-family cardinal bounds, with equivalence bridges |
| Filtered-colimit sheaf sections | `Sites/FilteredColimits` | `GrothendieckTopology.HasCofinalRefinement` canonically synthesizes `HasFiniteRefinement`; `Sites.FilteredColimitSections.{comparison,injective_of_mono,injective_of_quasiCompactObject,isIso_of_quasiCompactObject_of_mono,bijective_ofCofinalRefinement,isIso_ofCofinalRefinement,preservesFilteredColimits}` gives the neutral comparison API and aggregate preservation instance. |
| Cardinal-filtered sheaf sections | `Sites/FilteredColimits/Cardinal` | `Sites.FilteredColimitSections.isIso_of_cardinalFiltered` for coverage-presented sites |
| Ordinal-indexed sheaf sections | `Sites/FilteredColimits/Ordinal` | coverage-level `isIso_of_ordinal` and the precoverage `IsIso`/bijectivity source bridges |
| Semi-representable family basis API | `Sites/Family/FormalCoproduct/{Basis,Adjoin}` | precoverage/Grothendieck basis-covering predicates and `addSingleton` computations |
| Objectwise sheaf cohomology | `Sites/Cohomology/Objectwise` | `Sheaf.cohomologyOverObjectFunctor` with object and morphism computations |
| Ext cohomology of abelian sheaves | `Sites/Cohomology/Ext` | `H^p(K,F)` from free abelian sheaves and positive-degree total acyclicity |
| Semi-representable families | `Sites/Family/FormalCoproduct/{Augmentation,Augmentation/Over}` | `SemiRepresentableFamily.map`, `SR(C, X)`, `OverFamily.{forget,augmentation,augmentation_naturality}`, and `OverFamily.Augmentation.toOver` with computation and preservation APIs |
| Covering formal coproduct morphisms | `Sites/Family/FormalCoproduct/Covering` | component fibers and the `MorphismProperty` owners `SemiRepresentableFamily.covering J` and `OverFamily.covering J` |
| Site hypercoverings | `Sites/Hypercovering/{FixedTarget,Category,Constructors,Product,Pullback,Refinement,Map,Properties,Finite,Presheaf/Augmentation,Cech/{Cohomology,Refinement,Comparison,DerivedComparison,ComparisonData,Colimit}}` | `Hypercovering J X`, matching maps, constructors, categorical morphisms, Čech complexes/cohomology, homotopy refinement diagrams, normalized derived `DegreeSystem`s, refinement-natural comparison bundles, joint `ComparisonSystem`s, certified colimit comparisons, products, pullbacks, continuous-functor images, prescribed refinements, augmentations, and degreewise basis/finite predicates |
| Presheaf-target hypercoverings | `Sites/Hypercovering/PresheafTarget/{LocalHypercover,Category,Terminal,Refinement,Homology,Cech/{Refinement,Augmentation,Injective,DerivedComparison,ComparisonData,Representatives}}` | representability-free local hypercovers specialized to simplicial semi-representable families, augmentation-preserving morphisms, homotopy refinement categories, normalized coefficient-natural Čech/derived comparison systems, bifunctorial spectral systems, certified filtered-colimit comparisons, and representative/common-refinement APIs |
| Slice Cech complexes | `Sites/Cech/{Basic,Computations,Refinement}` | restriction to `Over U`, `cechComplexOnPresheaves`, iterated-intersection/differential computations, and refinement naturality |
| Free-abelian Cech cover complexes | `Sites/Cech/FreeAbelian{,/Sections}` | tuplewise fibre-product Čech nerves, their free-abelian chain complexes, and sectionwise scalar-extension views |
| Locally constant sheaves | `Sites/LocallyConstant/{Basic,Finite}` | `Sheaf.IsLocallyConstantWith` and finite local-constant specializations |
| Continuous sheafification comparisons | `Sites/SheafificationComparison` | `Functor.continuousSheafificationComparison` and `sheafifyLift_isIso_of_isLocallyBijective` |
| Type-valued sheafification | `Sites/TypeSheafification` | local `toPlus`/abstract `toSheafify` properties and universe-generic `W` bridges |
| ULift sheafification | `Sites/TypeSheafification/ULift` | universe-lift reflection of local properties and sheafification-preservation criteria |
| Large-universe Type sheafification | `Sites/LargeTypeSheafification` | the `W` API at `Type (max w (max u v))`, including `largeType_WEqualsLocallyBijective` and `toPlus_mem_W_of_largeType` |
| Type-valued sheaf colimits | `Sites/Sheaf/Types/Colimits` | canonical same-universe indexed coproduct and coequalizer instances for sheaves on an arbitrary site |
| Representable flatness views | `Sites/Flat` | symmetric `representablyFlat_iff` / `representablyCoflat_iff` views of Mathlib's structured- and costructured-arrow owners |
| Slice flatness | `Functor/Over/Flat` | `RepresentablyFlat.overPost` for the functor induced on slice categories, without a topology dependency |
| Slice-site continuity | `Sites/Over/Continuity` | `Functor.IsContinuous.overPost` and the resulting sheaf-precomposition criterion |
| Slice cocontinuous direct image | `Sites/Over/Cocontinuity` | `Functor.sheafPushforwardCocontinuousOverPostComp`; Mathlib owns the underlying `Over.post` cocontinuity instance |
| Slice morphisms of sites | `Sites/Over/MorphismOfSites` | `IsMorphismOfSites.overPost`, the site-level upgrade of slice flatness and continuity |
| Slice direct image | `Sites/Over/Pushforward` | `Functor.sheafPushforwardOverPost` and its localization composition isomorphism |
| Sheaf functors on slice sites | `Sites/Over/Topos` | topology-parametric postcomposition/pullback adjunctions; `Over.Site.{InverseImage,DirectImage,Morphism,LowerShriek}` owns objectwise computations, hom/inverse naturality in both the slice object and sheaf arguments, bundled-morphism readouts, aggregate finite-connected preservation, direct pullback/equalizer projections, and criterion-specific `LowerShriek.Pullbacks` API. |
| Slice-site functoriality | `Sites/Over` | aggregate export of normalized slice triangles, continuity, flatness, site morphisms, direct-image comparisons, coefficientwise sheaf composition, and explicit full-faithfulness of `Over.forget` |
| Slice identity-object comparisons | `Comma/Over/Map` | `Over.mapIdentityIso`, `Over.mkHomIso`, `Over.homMkTerminal`, and the identity/composition-compatible `Over.mapIdentityToIdentity`, without a topology dependency |
| Topology comparisons on one site | `Sites/TopologyComparison` | `Functor.id_isContinuous_of_le` and `Functor.id_isCocontinuous_of_le` |
| Covers by objects with a property | `Sites/EnoughObjects` | `Coverage.HasEnoughObjectsWithProperty`, its fixed-target-family view and `toGrothendieck` bridge; the `GrothendieckTopology` owner is the sieve-saturated companion |
| Enough weakly contractible objects | `Sites/WeaklyContractible/Enough` | the `HasEnoughObjectsWithProperty J.IsWeaklyContractible` specialization, without a duplicate class or covering-sieve strengthening |
| Quasi-compact site objects and bases | `Sites/QuasiCompact{,/Coproducts,/Basis}` | chosen-cover `Coverage.QuasiCompactObject`, finite-image refinements, coproduct preservation, and independent `Coverage.Basis.{IsQuasiCompact,HasQuasiCompactOverlaps}` hypotheses; `GrothendieckTopology` declarations are explicit sieve-saturated specializations |
| Sheaf presentations from enough objects | `Sites/EnoughObjects/Presentation` | coverage-native and sieve-saturated `HasEnoughObjectsWithProperty.{existsSheafifiedRepresentableCover,existsCoequalizerPresentation}` APIs |
| Finite presentations from quasi-compact bases | `Sites/QuasiCompact/Basis/Presentation` | the topology-neutral finite sheaf-presentation property and coverage-native filtered-colimit generation theorem |
| Hom from sheafified representables | `Sites/SheafifiedRepresentable/Hom` | `sheafifiedRepresentableHomEquiv`, its universe-lifted form, and composition/restriction laws |
| Terminal coforks of sheafified representables | `Sites/SheafifiedRepresentable/Terminal` | `SheafifiedRepresentable.terminalCofork` and its canonical cofork equation |
| Terminal slice sheafified representable | `Sites/SheafifiedRepresentable/Over` | `SheafifiedRepresentable.Over.mkIdIsoTerminal` and `mkIdIsTerminal` |
| Pullback of sheafified representables | `Sites/SheafifiedRepresentable/Pullback` | data-clean `Functor.lanSheafificationIso`, `Functor.SheafifiedRepresentable.pullbackIso`, and its forward map `pullbackComparison` |
| Construction of site points from fibers | `Sites/Point/Construction` | `Point.Fiber.coversLift`, `Point.Fiber.ofCoversLift`, and `Point.Fiber.exists_iff` |
| Pointwise localization lower shriek | `Sites/Point/Localization/LowerShriek` | coefficient-general coproduct and Type-valued sigma decompositions of a localization lower-shriek fiber |
| Pointwise localization direct image | `Sites/Point/Localization/Pushforward` | the nonexistence of a uniform sigma decomposition for localization direct image |
| Localized point fibers | `Sites/Point/OverFiber` | coefficient-general `Point.OverFiber.{presheafObjIso,presheafIso,sheafIso,sheafObjIso}` |
| Points over a localized point | `Sites/Point/OverClassification` | isomorphism-class `Point.Over.LiesOver` and its localization essential-surjectivity classification |
| Pointwise detection of sheaf-pullback exactness | `Sites/Point/Exactness` | isomorphism-invariant `Functor.HasPointwiseFiberRealization`, its `exactSheafPullback`/`preservesFiniteLimits` consequences, and `morphismOfTopoiIn` construction |
| Enough points and indexed point families | `Sites/Point/Enough` | `PointFamily` stalkwise detection/separation APIs and cover-local `HasEnoughPoints` constructors |
| Reindexed inverse-system fibers | `Sites/Point/RefinementFiber` | minimal essentially-small fiber owners and element-colimit APIs, canonical-universe `EssentiallySmallFiber.fiberMax` / `.presheafFiberMax` / `.presheafFiberMaxOfIsCofiltered` / `refinementFiberOfEssentiallySmallMax`, cofiltered convenience owners, and the thin `OrderedRefinement` facade |
| Stagewise inverse-system presheaf fibers | `Sites/Point/PresheafFiber` | generic cofiltered generator, joint-surjectivity, and equality APIs with explicit element-colimit assumptions, reindexing generator squares, plus `presheafFiberCocone` / `presheafFiberIsColimit` for the directed-preorder presentation |
| Directed inverse-system refinements | `Sites/Point/Refinement` | `DirectedInverseSystem.toPoint(OfFiniteCoverLifts)`, fixed-endpoint `RefinementHom`, `DirectedRefinement.id`/`comp`, fiber-map functoriality, `OrderedRefinement.ofEmbedding`, and canonical-universe finite-cover-request transport through `EssentiallySmallFiber.FiniteCoverLiftRequest(Max)` / `OrderedRefinement.mapRequest(Max)` |
| Directed refinement stage diagrams | `Sites/Point/Refinement/StageDiagram` | coherent `StageDiagram` and compatible cocone data, isolating transition coherence from application-specific stage payloads |
| Point fibers of sheafified representables | `Sites/Point/SheafifiedRepresentable` | `Point.uliftYonedaGenerator` and `Point.SheafifiedRepresentable.stalkElement` with their stalkwise comparison API |
| Point fibers and separating sections | `Sites/Point/SeparatingSections` | germ refinement/equalizer-lift criteria, `Point.uliftSheaf`, and stalk-family isomorphism reflection |
| Site-presented subtopoi | `Sites/Topos/Subtopos/Basic` | `GrothendieckTopology.SubtoposPresentation`, `IsSubtopos`, and essential-image presentations of embeddings |
| Slice presentations and open subtopoi | `Sites/Topos/Subtopos/Slice` | `MorphismOfTopoiIn.SlicePresentation`, `PresentsSlice`, and `GrothendieckTopology.IsOpenSubtopos` |
| Closed subtopoi | `Sites/Topos/Subtopos/Closed` | `closedSubtopos`, bundled `Subterminals` presentations, and `IsClosedSubtopos` |
| Open and closed immersions of topoi | `Sites/Topos/{OpenImmersion,ClosedImmersion/Basic}` (`Immersion` aggregate) | `MorphismOfTopoiIn.{IsOpenImmersion,IsClosedImmersion}` |
| Pasting base-change maps of topoi | `Sites/Topos/BaseChange` | `MorphismOfTopoiIn.baseChange`, `baseChange_vcomp`, and `baseChange_hcomp` |
| Closed-immersion direct-image exactness | `Sites/Topos/ClosedImmersion/Exactness` | preservation of epimorphisms, coequalizers, and pushouts; embedding consequences remain in `Adjunction/LeftExact` |
| Continuous topos morphisms | `Sites/Topos/Continuous` | `Functor.morphismOfTopoiInOfContinuous` |
| Direct image of continuous/cocontinuous site functors | `Sites/Topos/Cocontinuous`; see [`Topos/ARCHITECTURE.md`](Sites/Topos/ARCHITECTURE.md) | the `Functor.SheafPushforwardContinuous.preservesLocallySurjective` and `Functor.SheafPushforwardContinuous.preservesEpimorphisms` instances, together with the tagged `ComparisonIso` data/spec fields |
| Cocontinuous direct image and coefficients | `Sites/Topos/Cocontinuous/SheafCompose` | `Functor.sheafPushforwardCocontinuous.compSheafComposeIso` compares direct image with any coefficient functor preserving the defining right Kan extensions. |
| Canonical mates between topos morphisms | `Sites/Topos/TwoMorphism` | `MorphismOfTopoiIn.pushforwardIsoOfInverseImageIso` turns an inverse-image isomorphism into its canonical right-adjoint mate. |
| Retractions from two site presentations | `Sites/Topos/Retraction` | `Functor.Retraction.comp_eq_id` and `Functor.Retraction.over_comp_eq_id` are the direct reusable identities |
| Direct image of continuous right adjoints | `Sites/Topos/ContinuousRightAdjoint` | `Functor.ContinuousRightAdjoint.pushforwardPresheafIso` and `pushforwardContinuousIso` |
| Objectwise direct-image computations | `Sites/Topos/ContinuousRightAdjoint/Computations` | `Functor.sheafPushforwardContinuousObjObjIso` and `Functor.ContinuousRightAdjoint.pushforwardCocontinuousObjObjIso` |
| Pullback of continuous functors with left adjoints | `Sites/Topos/ContinuousLeftAdjoint` | `Functor.LeftAdjoint.opWhiskeringIsoLan`, `sheafPullbackIso_sheafPullbackCocontinuous_of_leftAdjoint`, and the continuous/cocontinuous left-adjoint comparisons |
| Localized topos morphisms | `Sites/Topos/Localized` | `Functor.localizedMorphismOfTopoi` |
| Localization lower shriek and sheafification | `Sites/Localization/LowerShriek/AssociatedSheaf` | `localization_lowerShriek_associatedSheafIso`, without a global `IsIso` search instance |
| Subcanonical localization lower shriek | `Sites/Localization/LowerShriek/Subcanonical` | raw `Presieve.IsSheaf` preservation, the underlying left-Kan-extension iso, and concrete `objIsoSigma`/`fiberIso{Mk}` charts with inverse-value and mapped-sigma computation formulas. |
| Surjection lifting for topos morphisms | `Sites/Topos/SurjectionLifting` | `MorphismOfTopoiIn.HasSurjectionLifting` and its local-surjectivity/epi equivalents |
| Jointly-surjective `G`-set sites | `Sites/Action/JointlySurjective` | `Action.jointlySurjectivePrecoverage`, `Action.jointlySurjectiveTopology`, and its covering-sieve criterion |
| Coinduced actions | `Action/Coinduction` | `Action.CoinducedMap`, its named right-translation action, and evaluation at `1` |
| Restriction of action sites | `Sites/Action/Restriction` | finite-limit, flatness, continuity, and injective cover-density facts for `Action.res` |
| Sheaves on a jointly-surjective `G`-set site | `Sites/Action/SheafEquivalence` | `sheafSectionsOnLeftRegularFunctor`, its Yoneda quasi-inverse comparison, and the `00W0` equivalence instance |
| Forgetful point of a `G`-set site | `Sites/Topos/Point/{Action,ActionDirectImage}` | `Action.forgetfulPoint`, its left-regular generator, `Action.rightTranslationAction`, and the direct-image/fiber formulas for `G → S` |
| Topos point from a site point | `Sites/Topos/Point/FromSite` | `Point.toToposPoint` and its inverse/direct-image comparison isomorphisms |
| Site point from a topos point | `Sites/Topos/Point/FromTopos` | `MorphismOfTopoiIn.toSitePoint` and `ToSitePoint.sheafFiberIso` |
| Type-valued images of a topos point | `Sites/Topos/Point/TypeImage` | `typeInverseImage`, `typePushforward`, `typeAdjunction`, and their finite-limit/right-adjoint instances |
| Fiber factorization through `Type` | `Sites/Topos/Point/FiberToTypes` | `Point.FiberToTypes.morphism`, `typePushforwardIso`, and `typeInverseImageIso` |
| Counits and direct images of topos points | `Sites/Topos/Point/{CounitSplit,Properties}` | `MorphismOfTopoiIn.typeCounitSection` and direct-image preservation/reflection properties |
| Canonical point of `Type` | `Sites/Types/Point` | `Point.typesPoint`, its `PUnit` fiber comparison, and its skyscraper comparison |
| Localized topos base change | `Sites/Topos/Localized/BaseChange` | `Functor.Localized.inverseImageOverPullback` and `inverseImageOverMapPullback` |
| Cocontinuous topos composition | `Sites/Topos/Composition` | `Functor.sheafPushforwardCocontinuousComp` |
| Beck-Chevalley for sites | `Sites/BeckChevalley` | `CatCommSq.sheafInverseImageComparison` and slice pullback squares |
| Slice-site localization | `Sites/Localization/Basic` | `GrothendieckTopology.localizationMorphism` |
| Localization lower shriek | `Sites/Localization/LowerShriek` | `GrothendieckTopology.Localization.LowerShriek.{preservesFiniteConnectedLimits,preservesPullbacks,preservesEqualizers,preservesMonomorphisms,reflectsMonomorphisms,reflectsEpimorphisms}` owns exactness and reflection for the `Over.forget U` pullback. |
| Localization sheaf-Hom | `Sites/Localization/SheafHom` | `Sheaf.HomRepresentable.isomorphic_pushforwardRestriction` |
| Category-of-elements localization | `Sites/Localization/CategoryOfElements` | `Presheaf.elementsOpRestrictedTopology`, `Presheaf.elementsOpEquivOver`, and the sheaf-facing `sheafCategoryOfElementsEquivOver` |
| Representable localization | `Sites/Localization/Representable` | `RepresentableLocalization.identityPullbackIso`, `comparison`, `comparison.forget`, and `comparison.isEquivalence`, without caller-supplied `IsIso` witnesses |
| Representable-localization base change | `Sites/Localization/Representable/BaseChange` | `RepresentableLocalization.localizedInverseImage`, `sheafPullbackOverPullback`, and `sheafPullbackAtImage` |
| Representable localization lower shriek | `Sites/Localization/Representable/LowerShriek` | `RepresentableLocalization.lowerShriekOverPullbackComparison` |
| Representable relocalization | `Sites/Localization/Representable/Relocalization` | relocalization lower-shriek and inverse-image comparisons |
| Higher direct images | `Sites/HigherDirectImage` | `Sheaf.higherDirectImageFunctor`, `higherDirectImage`, and `R^{i}_[u](F)` |
| Torsors on sites | `Sites/Torsor/{Pseudo,Basic}` | `Sheaf.PseudoTorsor`, `Sheaf.Torsor`, canonical trivial sections, and equivariant maps |
| Graded linear categories | `Graded/Functor` | `GradedCategory` and `Functor.Graded` |
| Degree-zero category | `Graded/DegreeZero` | `GradedCategory.DegreeZero` and `C^0` |
| Graded direct sums | `Graded/Biproduct` | `IsGradedDirectSum`, degree-zero comparison maps, and binary-biproduct APIs |
| Exact-pairing stability | `Monoidal/Duality/{Adjunction,Comparison,Biproduct,Retract,Module}` | adjunction transport, comparison maps, explicit biproduct pairings, retract splittings, and perfect pairings of finite-dimensional modules |
| Graded-object additive and homology infrastructure | `GradedObject/{Instances,Preadditive,Homology}` | pointwise additive structure, named componentwise mono/epi criteria, canonical preadditive zero morphisms, and the homology package used by graded-complex APIs |
| Koszul duality of graded modules | `GradedObject/{KoszulBraiding,Duality}` | explicit signed braiding, finite total dimension, homogeneous projections, and degreewise exact pairings |
| Functorial injective embeddings | `Abelian/FunctorialInjectives` | `HasFunctorialInjectives.{functor,ι,mono_app,injective_obj}`, the derived `obj`, `map`, `arrowFunctor`, `presentation`, and adjunction transfer |
| Functorial projective surjections | `Abelian/FunctorialProjectiveSurjections` | `HasFunctorialProjectiveSurjections.{overFunctor,πNatTrans,arrowFunctor,presentation}`, the owner APIs `arrowFunctor.{comp,obj,map}` and `π.naturality`, and left-resolution transfer |
| Natural transformations as arrows | `NatTrans/Arrow` | `NatTrans.arrowFunctor` with `arrowFunctor.{obj.hom,map.{left,right},comp.{left,right}}` computation APIs |
| Cohomological delta functors | `Homology/CohomologicalDeltaFunctor{,/Universal/{Desc,Iso},/Effaceable,/Sequence,/Sequence/Model/Computation,/Sequence/Naturality,/Sequence/Functoriality,/Sequence/Augmented,/Sequence/Augmented/Naturality,/Sequence/Augmented/Model,/Sequence/Augmented/Functoriality}` | degreewise additive functors, connecting maps, morphisms, chosen universal extensions and canonical comparisons, exact windows, model-map component computations, whiskering-based functorial augmented low-degree sequences, positive-degree effaceability, vanishing-on-property, and isomorphism-invariance criteria |
| Homological delta functors | `Homology/HomologicalDeltaFunctor{,/Universal/{Desc,Iso},/Coeffaceable}` | lower-indexed additive functors, connecting maps, exact windows, universal extensions and canonical comparisons, split-mono vanishing, and epi-cover coeffaceability criteria |
| Chain shifts and shifted homology | `Homology/{ChainShift,ChainShiftSequence}` | canonical integer shifts on chain complexes and the ordinary chain-homology shift sequence |
| Degreewise-split complexes | `Homology/DegreewiseSplit{,/Chain,/ChainHomology,/CochainHomology,/ChainHomotopy,/CochainHomotopy}` | explicit `ShortComplex.DegreewiseSplitting` data, the composable `DegreewiseSplitting.Hom` subtype, connecting maps, structured `BoundaryHom` data, the classification `homEquiv`, generic middle-map formulas and uniqueness APIs, and splitting-change homotopies |
| Homotopies and shifts | `Homology/Homotopy/{ChainShift,CochainShift}` | chain/cochain self-homotopies as shifted maps and their torsor structure |
| Double-complex support | `Homology/DoubleComplex/Support` | finite antidiagonal support and flip invariance without totalization dependencies |
| Double-complex total support | `Homology/DoubleComplex/TotalSupport` | total existence from finite antidiagonal support, boundedness, and termwise injectivity |
| Total-complex finite support | `Homology/DoubleComplex/Total/FiniteSupport` | shape-polymorphic finite support on total-degree fibres and the generic finite-coproduct totalization criterion; cohomological antidiagonal support is a thin specialization |
| Total-complex support projections | `Homology/DoubleComplex/Total/{Support,Projection}` | shape-polymorphic bidegree support cutoffs, image stages, cutoff naturality, retained/discarded summand laws, and summand projections; no filtration or convergence assumptions |
| Mapped double-complex totals | `Homology/DoubleComplex/MapTotal{,/Axis}` | shape-polymorphic functorial comparison of termwise mapping with totalization; `Total.Support.Finite` gives its invertibility, while the axis leaf supplies the cohomological compatibility maps |
| Double-complex shifts and symmetry | `Homology/DoubleComplex/{BidegreeShift,TotalSymmetry}` | `BidegreeShift.totalIso`, bidegree shifts, total-shift comparisons with component signs, and automatic total-existence transport through `flipFunctor` |
| Additive antidiagonal assembly | `Homology/DoubleComplex/{Additive,Antidiagonal}` | canonical additive flip/total functors and componentwise maps on fixed total degrees |
| Totalized degreewise splittings | `Homology/DoubleComplex/DegreewiseSplit` | symmetric first-/second-direction splittings and connecting-map compatibility with totalization |
| Filtered double-complex totals | `Homology/DoubleComplex/Filtration` | integer-axis `Total.Filtration` with a mathlib `OrderHom` axis, cutoff, stages, filtered total, and maps; thin `First`/`Second` coordinate facades and finite-antidiagonal support criteria; generic convergence consequences remain in `Filtration/Complex/Convergence` |
| Double-complex graded pieces | `Homology/DoubleComplex/Filtration/{GradedPieces,GradedPieceHomology}` | explicit graded-piece comparisons for both standard filtrations and their homology consequences |
| Double-complex initial pages | `Homology/DoubleComplex/Filtration/InitialPages/{First,Second}` | first/second filtration page-one and page-two comparisons with computation and naturality API |
| Double-complex spectral-sequence existence | `Homology/DoubleComplex/Filtration/SpectralSequence` | `Filtration.SpectralSequence.existsPair`, the joint neutral existence statement for spectral sequences associated to both standard filtrations |
| Intrinsic double-complex pages | `Homology/DoubleComplex/Pages` | the two page-zero presentations and their page-one/page-two complexes |
| Mapped double-complex pages | `Homology/DoubleComplex/Pages/PreservesHomology` | the signed whole-`E₁` and induced `E₂` comparisons with the mapped row-homology complex under local homology preservation |
| Axis-to-total comparisons | `Homology/DoubleComplex/TotalComparison` | functorial zeroth-row and zeroth-column maps to a total complex and their cycle/homology maps |
| Total-to-axis comparisons | `Homology/DoubleComplex/TotalComparison/Descent` | maps out of a coproduct total supported on the zeroth row or column, with explicit incoming-differential conditions |
| Product total complexes | `Homology/DoubleComplex/ProductTotal` | objectwise `ProductTotal.HasTotal`, antidiagonal projections and extensionality, the countable-product total functor, and `ProductTotal.{ZeroColumn,ZeroRow}.{ToTotal,FromTotal}` comparisons |
| Augmented resolutions | `Homology/DoubleComplex/AugmentedResolution` | coproduct- and product-total maps for reindexed augmented resolutions, exact-cycles and exact-product criteria |
| Coaugmented coresolutions | `Homology/DoubleComplex/CoaugmentedResolution` | coproduct- and product-total maps for reindexed coaugmented coresolutions, including exact rowwise-cokernel criteria |
| Double-complex quasi-isomorphism criteria | `Homology/DoubleComplex/TotalComparison/QuasiIso` | columnwise, rowwise, and axis-concentration criteria for total comparison maps |
| Totalized homotopies | `Homology/DoubleComplex/TotalHomotopy{,/Flip}` | totalization of homotopies in both directions, self-homotopy shift compatibility, and single-zero homotopy equivalences |
| Exact couples | `Homology/ExactCouple{,/Derived}` | `ExactCouple`, page-complex functoriality, derived couples, iteration, and the associated spectral sequence |
| Bockstein exact couples | `Homology/ExactCouple/Bockstein` | quotient short complexes, the associated exact couple, zero-based pages, and zeroth-page cycle/boundary filtrations |
| Exact-couple subobject formulas | `Homology/ExactCouple/Subobjects` | fine-grained exactness, kernel, image, and composite-map identities for the first derived page |
| Exact-couple page filtrations | `Homology/ExactCouple/PageFiltration` | kernel-image cycle and boundary stages, canonical page quotients, transported differentials, and representative formulas |
| Shifted exact couples | `Homology/ExactCouple/Shifted` | exact couples with two shift autoequivalences, explicit derivation and iteration, page-dependent shifts, and the associated shifted spectral sequence |
| Shifted exact-couple filtrations | `Homology/ExactCouple/Shifted/PageFiltration` | canonical forward/backward iterates of the outer map and closed-form cycle/boundary subobjects |
| Zeroth pages for shifted exact couples | `Homology/ExactCouple/Shifted/ZeroPage` | adjoining a specified previous-page differential object to the positive pages and pulling their filtrations back to page zero |
| Short-complex homology descent | `ShortComplex/PreservesHomology` | computation of mapped homology descents through the canonical preservation isomorphism |
| Spectral-sequence page filtrations | `Homology/SpectralSequence/PageFiltration` | recursive cycle and boundary stages, page comparison maps, infinity pages, and degeneration |
| Spectral-sequence page-one rows | `Homology/SpectralSequence/PageOneRow` | fixed-row restriction, entry comparison, differential formulas, and whole-complex assembly |
| Explicit spectral-sequence limit stages | `Homology/SpectralSequence/LimitStages` | chosen boundary/cycle limits and their infinity-page quotient |
| Bounded spectral sequences | `Homology/SpectralSequence/Bounded` | regularity, coregularity, antidiagonal boundedness, and stabilization criteria |
| Weak-Serre spectral-sequence propagation | `Homology/SpectralSequence/WeakSerre` | propagation through later pages and into the infinity page of a bounded spectral sequence |
| Morphism-property hypercoverings | `MorphismProperty/Hypercovering` | relative simplicial matching conditions and augmentation/face closure APIs |

## Layering

```text
Mathlib category theory
  -> generic category-theory leaves in ReasLib
  -> algebraic/topological/geometric specializations
  -> stacks_project/ChapXX compatibility modules
```

Shared leaves must not import `stacks_project.Chap*`. Compatibility modules may import the
corresponding shared leaf to retain historical chapter-local names.

The statement-stage proof-debt boundary for this area is documented in
[`Pretriangulated/PROOF_DEBT.md`](Pretriangulated/PROOF_DEBT.md).
The pointwise-derived value, reindexing, and computation-closure proof units are
listed in [`Functor/Derived/PROOF_DEBT.md`](Functor/Derived/PROOF_DEBT.md).
The countable-coproduct bridge is tracked separately in
[`Limits/PROOF_DEBT.md`](Limits/PROOF_DEBT.md).
The preorder inverse-system and tail-biproduct proof units are listed in
[`InverseSystem/PROOF_DEBT.md`](InverseSystem/PROOF_DEBT.md).
Finite filtered derived-category proof debt is listed in
[`Filtration/Derived/PROOF_DEBT.md`](Filtration/Derived/PROOF_DEBT.md).

For the detailed derived-category hierarchy, see
[`DerivedCategory/ARCHITECTURE.md`](DerivedCategory/ARCHITECTURE.md).

## Relative Admissibility

`ShortComplex/Admissible` owns admissibility relative to an arbitrary functor
which forgets structure: a map is admissible exactly when its image is split.
The owner deliberately stops at the functor-relative formulation, while
`HomologicalComplex/Admissible` and `CochainComplex/Admissible` supply the
degreewise specializations.  Filtration APIs consume this layer through their
declared admissible transition maps rather than redefining splitness locally.

`InverseSystem/Milnor` is the elementary product-level owner of the sequential
inverse-system map `1 - shift`, induced product maps, and their naturality.
`Filtration/SequentialInverse` then adds a
chosen limit presentation, its product comparison, and the resulting short
exact Milnor sequence.  The established derived-limit compatibility surface
uses the same inverse-system vocabulary without forcing ordinary filtration
clients to import triangulated infrastructure.

## Formal-Coproduct Hypercoverings

The fixed-target family API is layered so that downstream code can import only the property it
uses:

```text
Limits/FormalCoproduct/{Singleton,Presheaf}
  -> Limits/FormalCoproduct/Singleton/Presheaf
       singleton-replacement presheaf comparisons

Limits/FormalCoproduct/{Over,Singleton}
  -> Limits/FormalCoproduct/Singleton/Over
       fixed-target singleton replacement and canonical map

Limits/FormalCoproduct/Singleton/Over
  -> Limits/FormalCoproduct/Singleton/Simplicial
       degreewise singleton-replacement predicate

Limits/FormalCoproduct/{Map,Over}
  -> Limits/FormalCoproduct/Objects
       ordinary and fixed-target `objectsIn`

{SimplicialObject/Basic, FormalCoproduct/Objects}
  -> Limits/FormalCoproduct/Objects/Simplicial
       ordinary degreewise `objectsIn`

{FormalCoproduct/Over, FormalCoproduct/Objects}
  -> Sites/Family/FormalCoproduct/Basis
       `IsCovering`, `IsBasisCovering`

FormalCoproduct/Objects
  -> Sites/Family/FormalCoproduct/Adjoin
       `addSingleton` and its membership computation

{FormalCoproduct/{Augmentation,Equalizers,FiniteLimits,Presheaf/Preserves},
 Sites/Family/FormalCoproduct/Augmentation}
  -> Sites/Family/FormalCoproduct/Augmentation/Over
       `OverFamily.Augmentation.toOver`, its object/map computations, and
       coproduct/finite-limit preservation

Sites/Hypercovering/FixedTarget + FormalCoproduct/Objects
  -> Sites/Hypercovering/Properties
       `degreewiseObjectsIn`, `degreewiseFinite`
Sites/Hypercovering/FixedTarget + finite products
  -> Sites/Hypercovering/Product
       binary product hypercoverings and their underlying-simplicial computation
Sites/Hypercovering/FixedTarget + pullbacks
  -> Sites/Hypercovering/Pullback
       matching-pullback maps, projection computations, and pullback hypercoverings
Sites/Hypercovering/Category + pullbacks
  -> Sites/Hypercovering/Refinement
       prescribed degreewise covering maps and refining hypercoverings
Sites/Hypercovering/FixedTarget + continuous pullback-preserving functors
  -> Sites/Hypercovering/Map
       degreewise images and underlying-simplicial computations
Sites/Hypercovering/Presheaf/Augmentation + coefficient-valued Cech API
  -> Sites/Hypercovering/Cech/Cohomology
       fixed-hypercovering Cech sections, complexes, and cohomology
Sites/Hypercovering/Cech/Cohomology + HomotopyCategory + Product
  -> Sites/Hypercovering/Cech/Refinement
       homotopy-invariant fixed-coefficient refinement diagrams
Sites/Hypercovering/Cech/Refinement
  -> Sites/Hypercovering/Cech/Comparison
       refinement diagrams valued in coefficient functors
{Sites/Hypercovering/Cech/Comparison, DerivedComparison, Sites/Cohomology/Objectwise}
  -> Sites/Hypercovering/Cech/ComparisonData
       derived-compatible refinement comparisons and bifunctorial spectral systems
Sites/Hypercovering/Cech/ComparisonData
  -> Sites/Hypercovering/Cech/Colimit
       canonical lifted colimit and certified objectwise-cohomology comparison
Sites/Presheaf/LocallySurjective + MorphismProperty/Hypercovering
  -> Sites/Simplicial/Augmented/LocalHypercover
       representability-free local-hypercover predicate
Sites/Simplicial/Augmented/LocalHypercover + FormalCoproduct/Presheaf
  -> Sites/Hypercovering/PresheafTarget/LocalHypercover
       simplicial semi-representable hypercoverings of an arbitrary presheaf
{FormalCoproduct/Basis, FormalCoproduct/Adjoin, Hypercovering/Properties}
  -> Sites/Hypercovering/Finite
       `IsFiniteBasisCovering` and `addSingleton` closure
```

`FormalCoproduct.Over` owns the generic slice-category construction. `OverFamily` is the
site-facing vocabulary for the same `SR(C, X) = FormalCoproduct (C / X)` model;
`OverFamily.Augmentation.toOver` is the canonical augmented presheaf functor. The older
`SemiRepresentableFamily.Over` data model remains separate and is not used by this hierarchy.
Chapter 25 files are compatibility imports or source-specific hypercovering statements; new
applications should import the narrow ReasLib leaf.

## Idempotent Completeness

Mathlib owns `CategoryTheory.IsIdempotentComplete` and its equalizer/kernel
characterizations. `Idempotents/Countable` adds the orthogonal countable
swindle criteria: kernels of split epimorphisms together with countable
products, and their dual cokernel/coproduct version. The pretriangulated
specialization belongs separately in `Pretriangulated/IdempotentComplete`,
where split morphisms acquire the needed (co)kernels from distinguished
triangles. Consumers needing only the criterion should import the generic
leaf; consumers with pretriangulated hypotheses should import the specialized
leaf directly.

## Kernel-Cokernel Normal Forms

Mathlib owns the canonical kernel and cokernel forks for biproduct projection
and coprojection, together with the generic kernel/cokernel machinery. The
shared Arrow API is separated from the pretriangulated result:

```text
Arrow/KernelCokernel
  -> Arrow/ProjectionCoprojection
  -> Pretriangulated/KernelCokernel
```

`Arrow/KernelCokernel` is the zero-morphism-level transport API and can be
used by localizations or any other arrow-category argument. The next leaf owns
the canonical biproduct model and its `IsProjectionThenCoprojection` predicate.
Only `Pretriangulated/KernelCokernel` uses distinguished triangles, where it
provides the kernel, cokernel, and normal-form equivalences. Import the narrow
generic leaf when only transport or normal forms are needed; import the
pretriangulated leaf for the equivalences. The pending proposition-level units
are listed in [`Arrow/PROOF_DEBT.md`](Arrow/PROOF_DEBT.md) and
[`Pretriangulated/PROOF_DEBT.md`](Pretriangulated/PROOF_DEBT.md).

## Additive Extension Constructions

Mathlib owns `ObjectProperty.extensionProduct`, `extensionProductIter`,
`retractClosure`, and the general shift/colimit-closure machinery. ReasLib adds
only the independently useful operations and comparisons not currently owned
there:

```text
Pretriangulated/Extension/Interval
  -> Pretriangulated/Extension/Stage
     -> Pretriangulated/Extension/Functor
  -> Pretriangulated/Extension/Supremum
Pretriangulated/Extension/Coproduct
  -> Pretriangulated/Extension/Stage
{Interval, Coproduct, Stage, Functor, Supremum}
  -> Pretriangulated/Extension
```

`Interval` owns `additiveClosure`, `shiftInterval`, and
`objectShiftInterval`. `Coproduct` supplies closure instances for extension
and retract constructions. `Stage` owns natural-number and positive additive
extension stages. `Functor` exposes image comparisons, while `Supremum`
records exactly the monotonicity hypotheses needed for commuting closures with
unions. Import the narrow leaf when possible; `Extension` is the convenience
entry point and is the compatibility dependency of the Chapter 13 shims.
The statement-stage proof obligations are listed in
[`Pretriangulated/Extension/PROOF_DEBT.md`](Pretriangulated/Extension/PROOF_DEBT.md).

## Triangulated Generation

Mathlib owns the property-level natural-number construction and the generator
predicates:

```text
Mathlib/CategoryTheory/Triangulated/Generators
  `ObjectProperty.triangEnvelopeIter`
  `ObjectProperty.triangEnvelope`
  `ObjectProperty.IsStrongTriangulatedGenerator`
  `ObjectProperty.IsClassicalTriangulatedGenerator`
```

The ReasLib leaves deliberately add only the object-level and presentation
bridges that Mathlib does not provide:

```text
Pretriangulated/Extension
  + Mathlib triangulated generators
    -> Pretriangulated/Generation/Stage
       positive `ObjectProperty.Generated.stage`, additive and interval bridges
    -> Pretriangulated/Generation/Generated
       `ObjectProperty.Generated.property`, positive-stage membership, interval bridge
```

Use Mathlib's generator predicates directly. Import `Stage` only for positive
object stages or additive/interval formulas, and `Generated` for `⟨E⟩` and its
object-level universal-property helpers. `Orthogonal` and `Compact` remain
separate leaves because neither depends on triangulated-envelope construction.

## Compact Objects and Approximations

The compact-object owner is deliberately separated from the approximation
machinery that happens to use it:

```text
Preadditive/CompactObject
  -> Preadditive/CompactObject/Relative
  -> Pretriangulated/CompactObject/Closure
  -> Pretriangulated/CompactObject/Generation
Pretriangulated/CompactObject/Approximation
  -> Pretriangulated/CompactObject/Factorization
  -> Pretriangulated/CompactObject/Resolution
```

`Approximation` owns `ObjectProperty.directSumOfShifts` and the sequential
triangle data `IsGeneratingFamilyApproximation`; it does not assume compactness.
`Factorization` adds the compactness hypotheses only at the theorem boundary
and returns a finite coproduct together with a Mathlib `triangEnvelope` or
`ObjectProperty.Generated.stage` witness. This keeps the reusable approximation shape
available in contexts where no compactness theorem is needed.

`Preadditive/CompactObject/Relative` is orthogonal to the approximation tower.  Its predicate
`IsCompactObjectOn P K` still tests coproducts computed in the ambient category and merely asks
that the chosen coproduct apex satisfy `P`.  It should not be modeled as preservation of
coproducts in `P.FullSubcategory`, where existence and the universal property are different.

`Resolution` is the higher layer: `GeneratingFamilyResolution E A` owns the
actual sequential objects, transition and triangle maps, a homotopy-colimit
object, and its isomorphism to `A`.  Its `nonempty_of_compactGeneratingFamily`
theorem is the only place
that assumes both compactness of `E` and generation.  Consumers that already
have resolution data should import this leaf and use its projections rather
than unpack a chapter-shaped existential statement.

## Finite Postnikov Systems

The finite Postnikov API is deliberately split by dependency:

```text
ComposableArrows/Complex -> ComposableArrows/ZeroPrecomp
  -> ComposableArrows/ZeroPrecomp/Map
  -> ComposableArrows/ZeroPrecomp/Functor
IntFamily + Shift/ShiftedHom/Vanishing
  -> Pretriangulated/PostnikovSystem/IntFamily
Pretriangulated/PostnikovSystem/Recursive
  -> Pretriangulated/PostnikovSystem/Construction
  -> Pretriangulated/PostnikovSystem/Stages
     -> Pretriangulated/PostnikovSystem/Morphism
{ComposableArrows/Complex, Pretriangulated/PostnikovSystem/Stages}
  -> Pretriangulated/PostnikovSystem/Tower
{Pretriangulated/PostnikovSystem/Tower, Pretriangulated/PostnikovSystem/Morphism}
  -> Pretriangulated/PostnikovSystem/Tower/Morphism
{Construction, Morphism, ComposableArrows/Complex}
  -> Pretriangulated/PostnikovSystem/LowLength
{Recursive, ComposableArrows/ZeroPrecomp}
  -> Pretriangulated/PostnikovSystem/Precomp
{Stages, IntFamily}
  -> Pretriangulated/PostnikovSystem/Extension
     -> Pretriangulated/PostnikovSystem/Existence
{Filtration/Complex/Convergence, Filtration/Complex/Quotient,
 Filtration/Complex/SpectralSequence/Realization,
 Filtration/Complex/SpectralSequence/Renumbering, DerivedCategory/Ext}
  -> DerivedCategory/Ext/SpectralSequence
     -> DerivedCategory/Ext/SpectralSequence/Functor
Morphism
  -> Pretriangulated/PostnikovSystem/Uniqueness
{Recursive, Tower, Tower/Morphism, Construction, Stages, IntFamily, Morphism, LowLength, Precomp,
 Extension, Existence, Uniqueness}
  -> Pretriangulated/PostnikovSystem
```

`ComposableArrows/Complex` is the non-triangulated owner of restriction and compatible
left-precomposition for `IsComplex`; `ZeroPrecomp` owns the explicit, deterministic row obtained
by adjoining any finite number of zero arrows, while its `Map` and `Functor` leaves extend that
operation to row morphisms and a reusable functor between fixed-length row categories.  The
successor component and `δ₀Functor` computations make both pointwise and functor-level removal
of newly adjoined zeros available without unfolding the recursive construction.
`Recursive` owns the recursive concrete
data on `ComposableArrows` and the head-step API. `Construction` turns a tail system plus a
factorization of the first differential into a whole-row system. `Stages` owns the indexed
auxiliary objects, comparison maps, and distinguished-triangle computations. `Morphism` owns
compatible stage maps and the canonical bridge to `TriangleMorphism`. `LowLength` owns the
specialized length-zero, length-one, and complex length-two API, while `Precomp` owns the
Postnikov-system consequences of the canonical zero padding. Consumers that only construct a
successor system can import `Construction`; users of stagewise data should import `Stages`; and
consumers comparing systems should import `Morphism`.
`Tower` owns the category-generic sequential datum and its computation API on every reversed finite
row. Domain-specific constructions, such as the brutal truncation tower of a cochain complex,
build this owner while keeping their truncation formulas in narrow domain leaves.
`Tower/Morphism` owns componentwise tower maps, their identity and composition, and restriction to
the existing `PostnikovSystem.Morphism` owner on every finite prefix.
The root `IntFamily` leaf has no triangulated dependency: it owns the reverse zero extension of a
`Fin (n + 1)`-indexed object family. `ShiftedHom/Vanishing` similarly owns the generic displaced
diagonal condition. `PostnikovSystem/IntFamily` only supplies their views for rows and auxiliary
objects. `Extension` transfers successor-diagonal vanishing to auxiliary objects and returns a
morphism of systems; `Existence` separately returns a system or a levelwise-isomorphic comparison.
`Uniqueness` adds the separately named target-extreme, source-extreme, and cross-vanishing
criteria. Each produces `Subsingleton` for the morphisms over a fixed finite-row map, while
`homVanishing` packages their disjunction for the textbook-style application.
The dependent `Total` branch is an independent projection/detection layer: `Total.Basic`
owns the category of a row together with its auxiliary `yMap` data, `Total.Forget` owns the
row projection and hom-lift predicates, `Total.Evaluation` exposes row and auxiliary
evaluation functors, and `Total.Displayed` gives strict and based comparisons with the
generic displayed model. `Total.Faithful` packages the row-plus-auxiliary joint map and its
faithfulness/extensionality criteria. Derived Ext spectral sequences form a separate
domain branch over the generic filtered-complex realization and renumbering owners; its
`Functor` leaf keeps target/source variance, stage/quotient maps, and naturality available
without importing the larger spectral-sequence construction.

## Triangle-Morphism Uniqueness

Mathlib owns `Triangle.hom_ext` and the covariant and contravariant exactness
lemmas for distinguished triangles. `Pretriangulated/TriangleMorphism/Uniqueness`
adds the five standard Hom-subsingleton criteria that determine a triangle
morphism's middle component, together with the resulting equality criterion
for parallel triangle morphisms with equal outer components. Import this narrow
leaf directly when a construction needs uniqueness; its five atomic lemmas
avoid forcing downstream users to build the source-level disjunction.

## Orthogonal Extension Products

Mathlib owns orthogonals and the extension-product operation on object
properties. `Pretriangulated/Subcategory/Orthogonal` supplies the two
canonical triangulated instances under the minimal ambient triangulated
hypotheses:

```text
[A.IsTriangulated] -> (extensionProduct A A.rightOrthogonal).IsTriangulated
[A.IsTriangulated] -> (extensionProduct A.leftOrthogonal A).IsTriangulated
```

They are instances because the closure property is canonical and is consumed
by the existing `ObjectProperty` closure API. Downstream code should use the
resulting closure instances directly rather than recreate a three-by-three
argument or install a local instance.

## Sequential Homotopy Colimits

The additive telescope map is not intrinsically triangulated, so
`Limits/Sequential` owns `Limits.Sequential.telescopeMap`, its component and
naturality formulas, and the finite-prefix models.  The pretriangulated layer
starts only with the invariant predicate `HomotopyColimit.IsOf K X` in
`Pretriangulated/HomotopyColimit/Definition`.

When a proof needs chosen telescope data, import `Presentation.Definition` directly; the
`Presentation` aggregate also exports construction, morphism, transport, and uniqueness
leaves. A
`HomotopyColimit.Presentation K X` stores only the sequential legs, the
connecting map into the shift of the original coproduct, and the
distinguishedness witness.  It provides both the ordinary `Cocone K` and the
standard `Triangle` view.  Compatible presentation maps compose and convert
to `TriangleMorphism` through `Presentation.Hom.triangleMorphism`, so
downstream triangulated arguments do not rebuild coproduct maps or shifted
commutative squares. `Presentation.HomWithIso` is the reusable owner when the
diagram map need not itself be an isomorphism but the induced object map is;
its identity, composition, cocone, and triangle computations are exported by
the narrow `Presentation/Morphism/Iso` leaves.

Both currying directions of `HomotopyColimit.IsOf` use mathlib's
`ObjectProperty.IsClosedUnderIsomorphisms` interface. Object and diagram
transport retain explicit coproduct data, while `Presentation.DiagramIso.Selected`
selects the ambient coproduct only for consumers that already have a
`HasCoproduct` instance.

`RepresentedHom` owns the inverse towers, presentation cone, derived-limit
short complex, and naturality in both the target and the presentation. The
generic `Homological` layer maps a presentation cocone through an arbitrary
homological functor. Its comparison morphism asks only for the particular
colimit `HasColimit (K ⋙ H)`; exactness results separately request preservation
of the explicit coproduct. The selected-coproduct specialization refers to
the same `Presentation.imageComparison` data owner. `Subsequence` reuses
`Presentation.HomWithIso` and the neutral sequential reindexing API, so it does
not duplicate coproduct, cocone, or triangle maps.

## Brown Representability

`Pretriangulated/BrownRepresentability` owns the theorem-level interface for
the Brown criterion.  `BrownRepresentability.IsSet S` records precisely the
two reusable hypotheses: detection of nonzero objects and componentwise
factorization through countable coproducts of members of `S`.  The main theorem
returns a representing object for a contravariant homological functor that
sends the required direct sums to products; its `_isRepresentable` companion
is the `Type`-valued form used by adjoint-functor criteria.  The recursive
telescope construction proving the criterion deliberately remains absent from
the public API.

## Triangle Zero Cones, Completion, and Endomorphism Calculus

Mathlib's zero-third-object theorems apply to one distinguished triangle.
`Pretriangulated/Triangle/Zero` adds the fixed-morphism formulations that
downstream arguments use without choosing a cone: an isomorphism is equivalent
to every distinguished completion having zero third object, and to the
distinguishedness of the canonical zero-cone triangle. Mathlib also owns the
general comparison of distinguished triangles along an isomorphism of first
arrows. `Pretriangulated/Triangle/Completion` gives the fixed-morphism
specialization that downstream completion arguments actually need:
`Triangle.existsIsoOfSameMor₁` has identity first and second components,
without exposing a synthetic source-level wrapper. The independent leaf
`Pretriangulated/Triangle/Endomorphism` owns the two endomorphism calculations
for one distinguished triangle: the vanishing middle composite and compatible
outer-idempotent lifting. This separation keeps ordinary completion comparison
free of idempotent-completeness dependencies, while allowing idempotent
arguments to import only their narrow calculus.

## Distinguished Three-by-Three Diagrams

`Pretriangulated/ThreeByThree` is the neutral owner of the three-by-three
lemma. `ThreeByThree sq` stores the five new vertices, the internal arrows,
six distinguishedness witnesses, the central and shifted boundary squares, and
the signed lower-right compatibility over a canonical `CommSq`. It exposes the
six row/column `Triangle` views and all four adjacent comparison
`TriangleMorphism`s, with component computations. The construction theorem is
separate: `ThreeByThree.nonempty_of_commSq` requires `IsTriangulated`, while
the data and view APIs need only a pretriangulated category. This split lets a
downstream construction consume an already chosen diagram without carrying an
octahedron choice or re-proving its triangle compatibility.

## Coproducts of Triangles

Mathlib owns `productTriangle` and its product fan.  The dual construction
requires a separate third-map presentation because it naturally lands in the
shift of the coproduct of the first objects.  The narrow leaf
`Pretriangulated/Triangle/Coproduct` owns this explicit construction, its
triangle-level `ι`/`desc` maps and cofan universal property, and the
pretriangulated distinguishedness theorem.  It has no dependency on a Chapter
13 source module; consumers should import it directly when they form infinite
coproducts of triangles.

## Binary Biproducts of Triangles

Mathlib's `binaryBiproductTriangle` is the split distinguished triangle on a
pair of objects. `Pretriangulated/Triangle/Biproduct` instead owns the
objectwise binary biproduct of arbitrary triangles. Its `inl`, `inr`, `fst`,
`snd`, `lift`, and `desc` API follows `Limits.biprod`, while `bicone` and
`isBilimit` expose the universal property without installing an ambient
instance for `Triangle D`. `Biproduct/Map` separately owns the componentwise
map and its inclusion/projection naturality. `biproductTriangle.distinguished_iff`
is the finite binary statement needed by Lemma 13.4.10.

## Special and Co-special Triangles

Mathlib owns the Hom exactness API for distinguished triangles. The neutral
leaf `Pretriangulated/Triangle/Special` records the weaker reusable property
of an arbitrary triangle having all shifted covariant Hom exact sequences:

```text
Triangle.IsSpecial
  -> covariant exactness, factorization, zero-composite, and transport API
Triangle.IsCoSpecial
  -> contravariant exactness, factorization, zero-composite, and transport API
```

`IsCoSpecial` is the canonical opposite-category view of `IsSpecial`, not a
second unrelated data structure. Both properties are stable under shifts and
rotations through canonical instances. The bridges from distinguishedness are
ordinary theorems, so importing this leaf never makes typeclass search depend
on a proof that a particular triangle is distinguished. The five-lemma-style
isomorphism criteria are owned at the triangle-property level and therefore
remain usable before a class of distinguished triangles has been chosen.

## Fixed-Endpoint Extensions

The fixed-endpoint extension API is intentionally split by dependency and use case:

```text
Basic
  -> Isomorphism
    -> Yoneda
      -> Yoneda/Quotient
    -> PullPush
      -> BaerSum
      -> Ext
        -> Yoneda/Ext
      -> Classification
```

`Basic` owns concrete short-exact data. `Yoneda` owns positive-degree exact composable rows with
fixed endpoints and the endpoint-fixed ladder relation. `Yoneda/Quotient` owns the explicit
degree-lowering quotient row, its descended cokernel map, and the removed head short exact
sequence. `PullPush` and `BaerSum` retain concrete middle objects, while `Ext` exposes their
canonical degree-one classes. `Yoneda/Ext` recursively compares all positive Yoneda degrees with
canonical `Ext`, including successor computation, surjectivity, and equivalence detection.
`Classification` is the only leaf that transports the additive group structure from `Ext B A 1`
to `ExtensionClass A B`.

## 2026-07-31: Category owner and instance cleanup

The category-theoretic facade now follows the same owner-first rule used by the fibre APIs.
`Pseudofunctor.StrongTrans.categoryStructOwner` and `homCategoryOwner` are the shared scoped
owners for strong-transformation categories.  Transport, bilimit, pseudo-pullback, and
costructured-arrow leaves import this owner directly; repeated local registrations of
`StrongTrans.categoryStruct` or `StrongTrans.homCategory` were removed.  Explicit category
arguments that genuinely fix a heterogeneous universe use `homCategoryOwner`, so downstream
coherence code does not depend on an implementation instance name.

The locally induced two-fibre-product property layer is owned by
`LocallyInduced.TwoFibreProduct.Projections.Has` and
`LocallyInduced.TwoFibreProduct.Projections.IsDetected`.  The old
`HasBasedPseudoPullbackProjections` and `IsDetectedByBasedPseudoPullbackProjections` names have
been removed rather than retained as aliases.  Projection closure instances are named
`homProperty.projections` and `homProperty.isDetected`; the selected hom-property assumptions
are therefore inferred without rebuilding a local `letI` at every consumer.

For the adjunction action on pseudofunctors, the canonical owner paths are
`Pseudofunctor.mapAdjunctions.{object,pointwiseAdjunction,hom,hom₂,hom.functor}`
together with `mapAdjunctions.mapId.iso` and `mapAdjunctions.mapComp.iso`; the assembled action
uses `mapAdjunctions.{obj,map,map₂,mapFunctor,mapId,mapComp}`, with comparison readouts at
`mapId.{hom,inv}.app.{τl,τr}` and `mapComp.{hom,inv}.app.{τl,τr}`. The lower-level construction
is separately owned by `Pseudofunctor.mapAdj.{object,hom,hom₂,hom.functor,mapIdIso,mapCompIso}`
in the `Mapping` leaf; the assembled pseudofunctor and its computation API live in `Action` below
`mapAdj.{obj,map,map₂,mapFunctor,mapId,mapComp,id,comp}`.  These are direct declarations, not
compatibility aliases.  The same layered convention is used by the bilimit and pseudo-pullback
`apexEquivalence` APIs and by representable-presheaf `fiberedEquivalence.unit` and
`fiberedEquivalence.counit`.

The pointwise adjunction/equivalence leaves use the same owner-first vocabulary:
`PointwiseAdjunction.mapAdj.{app,naturality}` and `mapAdj.modification`, while
`PointwiseEquivalence.{app,inverse,unitIso,counitIso,toEquivalence}` own their component,
mate, coherence, and round-trip readouts.  This keeps the public segments short without
duplicating the chosen component data.

The second category pass also checked parameter direction and construction boundaries.  Shape
parameters that cannot be inferred from a component are explicit on `constMapFunctor` and
`constDiagram`; endpoint objects are inferred from the arrow or component.  The `constMap₂`
naturality equation is private construction data rather than a public wrapper, while
`constMap₂.{app,id,comp}` are the reusable modification API.  No new local instance, local
notation, or reverse Chap04 import was needed.

## Readable pseudopullback-cone transport

The shape-independent varying-apex morphism interface is owned by `Limits/PseudoCone/Hom`, not
the bilimit subtree. It exposes apex maps, comparison modifications and their components,
constructors, `2`-cells, and extensionality without a bilimit hypothesis. Both the readable hom
facade and diagram-transport modules import this neutral owner directly; `Bilimit/PseudoCone` is
only a compatibility aggregate.

The core readable hom API is physically split before transport is added. `Hom.Basic` exposes the
induced bicategory and apex/comparison/leg projections; `Hom.Construction` and `Hom.Computations`
separate concrete `1`-/`2`-cell constructors from their laws. `Hom.Functoriality` owns the
normalization pseudofunctor and biequivalence, and `Hom.Bilimit` alone adds the
biterminal/bilimit bridge. The unsuffixed `Hom` path is a pure aggregate, so transport consumers
can stop at the computation layer without importing normalization or biterminality.

The readable walking-cospan facade follows the same owner hierarchy as generic pseudocone
transport. `Pseudofunctor.mapPseudoPullbackCone` owns object transport and its
`pt`/`fst`/`snd`/`iso` projections; `presentation.{leftIso,rightIso,centerIso}` is the explicit
bridge to the generic pseudocone presentation. Morphism and `2`-morphism transport are owned by
`map` and `map₂`, while `mapId`, `mapComp`, and `pseudofunctor` assemble the coherence layers.
Their public computation paths end in semantic projections such as `map.apex`, `map.fstFac`,
`map₂.apex`, and `pseudofunctor.mapComp.hom.apex`; construction-only naturality and inverse laws
remain below `Implementation`.

The locally induced specialization is correspondingly owned by
`Bicategory.PseudoPullbackCone.forgetLocallyInduced`, including its `pseudofunctor` and the
bilimit-lifting theorem `forgetLocallyInduced.isBilimit`. The cospan legs remain explicit only on
the zero-value pseudofunctor owners, since no cone value is available there to recover them.
Its physical leaves are `LocallyInduced/{Basic,Computations,Bilimit}`: the first owns only the
forgetful cone and pseudofunctor, the second owns field/action/coherence readouts, and the last is
the only leaf importing the universal-property bridge. The unsuffixed path is an aggregate. This
layer introduces no local instances and depends only on ReasLib category infrastructure.

## Explicit fiber certificates and bilimit comparison directions

Mathlib's `Functor.Fiber.homMk` and `IsStronglyCartesian.domainIsoOfBaseIso` consume proof
certificates through typeclass search. ReasLib exposes ordinary-argument boundaries at
`Functor.Fiber.Hom.mk` and `Functor.IsStronglyCartesian.DomainIso.ofBaseIso`. The former is the
direct subtype constructor. The latter delegates the canonical noncomputable comparison to
Mathlib while passing both cartesianness certificates directly to its instance binders. Consumers
pass noncanonical certificates explicitly and no local instance environment is modified.

The generic bilimit-apex comparison is owned by
`PseudoCone.apexEquivalence.{homComparisonIso,invComparisonIso}`. Its readable walking-cospan
specialization adds `homFstIso`, `homSndIso`, `invFstIso`, and `invSndIso`. The terminal
`hom`/`inv` leaves always mean the two cells of one `Iso`; direction is encoded once in the owner.

## Universal lifts, diagram transport, and universe resizing

`ColaxCostructuredArrow.IsUniversal` is the shape-independent owner of universal source lifts.
Its public surface is grouped under `lift.{functor,comparisonIso,uniqueIso,id,comp}` and
`leftEquivalence`; `PseudoCone` and `PseudoPullbackCone` expose transparent specializations, so
readable shapes do not create a second choice of lift. Vertex components are obtained directly
with `Pseudofunctor.StrongTrans.isoApp`; arbitrary `componentIso` wrappers are intentionally absent.

Diagram transport is owned by `PseudoCone.mapDiagram`, with functorial data under
`mapDiagram.{comparisonIso,functor,map₂,id,comp}`. The readable `mapCospan` remains a genuine
presentation bridge, while its comparison, uniqueness, and projection views are transparent.
`toPseudoConePseudofunctor.{obj,map,map₂,mapId,mapComp,isBiequivalence}` owns normalization from
readable cospan cones to the generic representation.

Discrete fibrations are closed under composition through
`Functor.IsDiscreteFibration.comp`. The canonical object-only and object-plus-morphism universe
lifts are bundled as `Cat.objULift` and `Cat.twoULift`; their structures are supplied by the
bundled `Cat` values, not by ambient instance search. The symmetric
`Cat.{ObjULift,TwoULift}.{equiv,up,down}` API and its two `down.isDiscreteFibration` instances let
`Groupoids.base`, `sliceLift`, and `sliceLiftToSlice` compose directly. No construction file now
installs `uliftCategory` locally, and it is still deliberately not global because mathlib records
the resulting preordered-category diamond.

## Pointwise categorical pullbacks and indexed lifts

The pointwise categorical-pullback chain is functorial over two independent changes of base:

```text
u : C ⥤ D
v : E ⥤ C
L : IndexedFunctor u F H        R : IndexedFunctor u G H
A : IndexedFunctor v K F        B : IndexedFunctor v K G
A.comp L ≅ B.comp R
```

`Pullback.pseudofunctor` owns the pointwise category, `Pullback.Cone.functor` forgets an indexed
functor into it to its two legs and comparison, and `Pullback.Lift.functor` reconstructs the
indexed functor. Their universal equivalence is `Pullback.equivalence`; its data live below
`equivalence.{unitIsoApp,unitComponent,unit,counitComponent,counit}`. Pointwise reindexing and its
pseudofunctor comparisons are owned by
`Pullback.Reindex.{functor,fstIso,sndIso,mapIdIso,mapCompIso}`. Fiber, object, map, and projection
computations are grouped below those owners instead of encoded in flat names. The base-change
functor `v` is inferred from the indexed inputs whenever possible and is named explicitly only in
declarations whose result type otherwise provides no inference path.

For fibred categories, explicit cleavage data is the primary construction layer at
`Limits.CategoricalPullback.Indexed.explicit`. `Indexed.chosen` specializes it to the canonical
chosen cleavage, while `Indexed.canonical` owns only the comparison whose source is exactly the
selected fiber pseudofunctor. The low-level instance
`Functor.Cleavage.cartesianHom.comp.isHomLift` records that a chosen cartesian lift followed by a
vertical fiber morphism is the expected lift. While this instance and
`cartesianHom.isStronglyCartesian` remain proof-deferred, the non-Prop owners `cartesianFactor`
and `reindexMapHom` deliberately pin the axiom-clean witnesses obtained from the cleavage itself.
This prevents typeclass search from introducing `sorryAx` into their computational payload. Once
those public instances have axiom-clean proofs, the pins can be removed without changing the API.

## Comparison and property owners

Identity and composition comparisons follow the action layer that owns them. Ordinary inertia,
based inertia, and the relative pseudo-comma action all use the direct owners `mapIdIso` and
`mapCompIso`, with reusable component readouts below `.app`,
`.app.{hom,inv}.underlying`, and `.{hom,inv}.app`. Ordinary component commutativity and naturality
are public fine-grained laws; based objectwise naturality and verticality are exposed as
`.app.naturality` and `.app.isHomLift` so lifted transformations can reuse the same witnesses.
Downstream code therefore uses one comparison vocabulary at every layer.

The based inertia functoriality spine is intentionally split by mathematical role:
`Functoriality/Map/{Construction,Computations}` owns maps and their projections,
`NatTrans/{Construction,Computations,Whiskering}` owns local `2`-cell data, component readouts,
and horizontal coherence, and `Computations/{Action,Naturality,Comparisons}` owns the packaged
pseudofunctor facade. The aggregate paths remain thin imports. The ordinary packaged facade mirrors
the neutral inertia API with direct `.map.toFunctor`, `.map.obj.{underlying,aut}`,
`.map₂.app.underlying`, and both comparison directions at `.app` and `.app.underlying`.
The typed absolute-inertia facades for `Sets`, `Setoids`, and `Groupoids` expose direct
`map`/`map₂`/local-hom owners and separate `Computations.Action` and
`Computations.Comparisons` pseudofunctor readouts; they do not pull the section/naturality leaf
merely to expose strict or ordinary action data. This keeps domain specializations aligned with
the neutral owner while allowing a downstream statement to import only its required direct-action
or packaged-comparison layer.

Object- and hom-property instances follow the property they certify. Fibredness closure and
forgetful inequalities live below `BasedCategory.isFibered*`; cartesian-functor closure lives
below `FiberedCategoryOver.homProperty`; ordinary and heterogeneous relative representability
share the paths `homProperty.isMultiplicative`, `homProperty.BaseChange.isStable`, and
`homProperty.isClosedUnderIsomorphisms`. The latter is the bundled endpoint-uniform closure
instance, so downstream declarations use `[Q.IsClosedUnderIsomorphisms]` rather than rebuilding
`∀ X Y, (Q X Y).IsClosedUnderIsomorphisms`. Chosen-cleavage factorization laws similarly live below
`Functor.Cleavage.VerticalFactor`, while pseudo-pullback comparison verticality lives below
`PseudoPullback.ComparisonIsoApp.{Hom,Inv}`.

The retained local instances in the audited generic bicategory constructions are documented
definitional-equality pins: one for the selected hom category while assembling
`LocallyInducedBicategory`, and the category-structure/hom-category pair needed before the colax
comma bicategory instance exists. They are construction-local and would conflict with the
completed global structures if exported.
The Fibered subtree has no unexplained local instance rebuilding for canonical reusable data.
Its remaining `letI` occurrences are audited construction pins: the two cleavage factorization
owners above, the ambient fibredness witnesses used by `sliceFiberClasses`, and an adapter that
temporarily installs an explicit caller-supplied fully-faithfulness proof. These stay local either
to keep non-Prop data axiom-clean or because the witness is not canonical global data. In
particular, category resizing is carried by bundled `Cat` owners and does not mutate the ambient
instance environment.

## 2026-08-03: Hom properties and locally induced bicategories

`Bicategory.HomProperty` is the neutral predicate owner, with identity/composition closure in
`HomProperty.IsMultiplicative` and endpoint-uniform isomorphism closure in
`HomProperty.IsClosedUnderIsomorphisms`. Its `prop_of_iso`, `prop_iff_of_iso`, `prop_of_isIso`,
and `prop_iff_of_isIso` lemmas mirror mathlib's `ObjectProperty` transport API. The separate
`HomProperty.Equivalence` leaf owns
`Q.AdmissibleEquivalence`: an ambient bicategorical equivalence together with membership of both
directions. Its `mk`, `id`, `symm`, and `trans` constructors are independent of any locally induced
bicategory, so downstream developments can express closure before choosing a presentation.

`LocallyInducedBicategory.equivalenceEquiv` identifies locally induced equivalences with these
admissible ambient equivalences. The forward and inverse arrows, unit, and counit are retained
rather than reconstructed through equality transport. Construction, projection computations,
local properties, strictness, canonical factorization, and equivalence lifting live in separate
leaves; the umbrella imports each leaf explicitly and no leaf imports Chap04.

Transformation lifting is split by mathematical strength and file responsibility. The stable
`LocallyInduced/StrongTrans` path is a thin aggregate over `StrongTrans/Construction` and
`StrongTrans/Computations`; a consumer that only builds a transformation need not import the
readout theorems. `StrongTrans.lift` accepts arbitrary
source bicategories and arbitrary pseudofunctors with component-membership hypotheses.
`StrongTrans.liftStrict` specializes strict pseudofunctors and has exact lifted endpoints, while
`toId` and `fromId` expose the canonical comparison transformations for strict ambient
factorizations. Each has component and naturality readouts through `.toAmbient`; no equality proof
is converted into semantic transformation data.

The arbitrary-pseudofunctor lifts are also split at the file boundary: `FullSubbicategory.Pseudofunctor`
and `LocallyInduced.Pseudofunctor` each provide focused `Construction` and `Computations` leaves,
while their unsuffixed paths remain thin aggregates. The cartesian-inertia specialization follows
the same rule for its object-level `StrongTrans`, and the relative-inertia local action further
separates `Map`, `Map₂`, and hom-functor computations. This keeps imports aligned with the data
actually consumed by a downstream statement.

## 2026-08-03: Homotopy-category quotient and canonical transports

`Bicategory.HomotopyCategory` is the reusable homwise connected-components owner. The API is
split by responsibility: `Bicategory/Zigzag` owns composition stability, `Category` owns the
category and `mkHom`, and `Equivalence` owns
`isoOfEquivalence`, `Quotient` owns the canonical locally discrete pseudofunctor, `Map` owns
descent and functoriality, and `Universal` owns the object-level factorization equivalence. The root
`Bicategory/HomotopyCategory` is the stable aggregate for clients that need the whole surface.

Category assembly remains private. Represented-arrow elimination and computations are grouped
below `mkHom.{eq_iff_zigzag,eq_of_zigzag,eq_of_hom,id,comp,surjective,induction}`; the remaining
facades are `quotient.{obj,map,map₂,mapId,mapComp}`, `lift.{obj,mkHom,fac,unique,quotient}`, and
`map.{obj,mkHom,quotient,id,comp}`. `functorEquiv.{apply,symm_apply}` exposes the two directions of
the object-level factorization equivalence. Narrow consumers should import the leaf that owns the operation rather
than rely on the aggregate's transitive imports.

Equality transport is intentional at this boundary: a `2`-cell or comparison in a locally
discrete target is uniquely determined by equality of its endpoints. The same applies to
`componentsPresheaf.pseudofunctor`; its `map₂`, `mapId`, and `mapComp` use the named laws of
`componentsMap`, not an independently chosen isomorphism. In categorical-pullback fibers,
`Fiber.forward.iso` transports along the equality stored by the standard `Functor.Fiber` subtype
before composing with the object's structural isomorphism. These transports therefore preserve
semantic data rather than manufacture it from an unrelated proof.

## 2026-08-06: semantic induced-cell boundaries and fixed comparison readouts

The locally induced hom-category now has an explicit `Iso.toAmbient` owner. The ordinary and
pseudofunctor computation leaves use that projection for identity/composition comparisons and
for forgotten `2`-isomorphisms; the equivalence leaf follows the same rule for unit and counit
cells. The concrete constructors still read `.hom.hom` internally where they assemble an ambient
isomorphism, but that implementation detail is no longer part of the reusable computation
surface. This is the same boundary already used by the generic `InducedBicategory.Iso` API.

The relative Cartesian pseudofunctor is split into `Computations/Action`, `Computations/TwoCell`,
and `Computations/Comparison/{Identity,Composition}`. The absolute and strict packaged leaves now
have matching `TwoCell` owners. Each layer exposes the action at three useful granularities:
bundled `2`-cell, local hom-functor map, and total-category component/underlying arrow. Identity
and composition comparisons additionally expose both based-natural-transformation projections and
their objectwise components, so downstream proofs do not unfold `BasedFunctorIso.lift`.

The relative-to-absolute inertia comparison has an honest universe-changing
`toInertia.strongTrans` owner. Its target is explicitly
`(PseudoComma.fst).comp Inertia.pseudofunctor`; component, automorphism, naturality, and
underlying-arrow readouts live in a separate computation leaf. The stable forgetful and
identity-section transformations remain specialized to the common universe
`BasedCategory.{vS,max w vS}` because that is the type-correct endpoint for arbitrary base
universes, rather than an artificial polymorphic alias.

Typed absolute-inertia facades follow the same import boundary: `Fibered/Groupoids`,
`Fibered/Setoids`, and `Fibered/Sets` each own
`AbsolutePseudofunctor/Computations/Action` and `Computations/Comparisons` leaves, while the old
`Computations` path is only an aggregate. The action leaf is sufficient for object/map/`2`-cell and
strict/ordinary identity-composition laws; the comparison leaf is the only import needed for
`mapId`/`mapComp` and their semantic `toBasedNatTrans` projections. Projections are exported by
the root aggregate rather than pulled into the action leaf, so typed consumers do not import an
unrelated compatibility layer accidentally.

The three typed action spines also have direct, pseudofunctor-independent owners
`map`, `map₂`, `mapFunctor`, `mapIso`, `mapIdIso`, and `mapCompIso`. Their computations are split
into focused `Computations/{Map,TwoCell,Functoriality}` and
`Comparison/{Identity,Composition}` leaves. The packaged strict and ordinary pseudofunctors
rewrite to these owners, so downstream applications can stay at the mathematical action layer and
only import the full pseudofunctor when coherence as a bundled object is genuinely required.

Absolute transformation APIs follow the same boundary for all three typed owners. `Maps` owns
the concrete forgetful map, identity section, equivalence data, and pointwise computations;
`Naturality` owns both the direct laws
`map.comp_forget`, `identitySection.comp_map`, `map₂.whiskerRight.forget`, and
`map₂.identitySection.naturality`, and the packaged pseudofunctor laws. `StrongTrans` then imports
that semantic layer to package coherence. Thus a downstream map or `2`-cell calculation never has
to mention a pseudofunctor field solely to obtain naturality.

For locally induced and full-sub bicategories, public naturality and comparison formulas cross
the hom-category boundary through `LocallyInducedBicategory.Iso.toAmbient` or
`InducedBicategory.Iso.toAmbient`. Raw nested projections remain only in concrete data owners;
the computation layers therefore describe the mathematical ambient cell rather than its bundled
implementation. Full-sub pseudofunctor and strong-transformation construction/compute leaves use
the same boundary and keep the unsuffixed paths as thin aggregates.

The locally induced `Iso` leaf also owns `isoMk` and the ambient readouts for unitors and
associators. Their public paths are `*.toAmbient.{hom,inv}`; the construction leaf retains only
the bicategory assembly and ordinary whiskering formulas. `Morphisms` depends on construction,
and `Iso` depends on `Morphisms`, so focused consumers do not create an import cycle while still
getting a single semantic projection owner.

Fixed projection and groupoid fixed-pseudo-pullback equivalences now expose unit/counit cells via
`toBasedNatTrans`/`toNatTrans`. Unit components have underlying-identity formulas under
`unit.app.underlying.{hom,inv}`; counit components use the semantically correct pseudo-pullback
paths `counit.app.{base,fst,snd}.{hom,inv}`. The neutral diagonal-comparison unit likewise exposes
packaged forward/inverse underlying-arrow formulas. These APIs preserve the canonical neutral
`BasedFunctor` owners and add no duplicate comparison data.

The remaining cartesian inertia support follows the same focused boundary. The direct cartesian
`2`-cell action is split into `Cartesian/NatTrans/{Construction,Computations,Functoriality}`;
the construction leaf owns `map₂`, the local hom functor, and `mapIso`, while the computation leaf
owns based/total projections, components, naturality, extensionality, and whiskering. Absolute-map
comparisons are split into `Map/Absolute/Comparisons/{Identity,Composition}`, with the unsuffixed
path retained only as an aggregate. This makes the cartesian typed action parallel to the
Groupoids/Setoids/Sets owners without introducing a compatibility alias.

The packaged cartesian pseudofunctor now has the same direct local-hom readouts as the neutral
and relative facades: `mapFunctor.obj` and `mapFunctor.map` are thin equations to the canonical
`map`/`map₂` owners. Its identity and composition comparison leaves also expose the total-category
component and underlying-arrow formulas. The strict facade and the relative pseudo-comma facade
use the same naming and import boundary. These are computation bridges, not new data owners; the
generic `Pseudofunctor` laws remain the source of truth for `map₂_id`, `map₂_comp`, and whiskering.

The typed Groupoids, Setoids, and Sets absolute-pseudofunctor facades follow this boundary as
well. Each `Computations` aggregate now has a focused `TwoCell` leaf for packaged total natural
transformations, components, `isHomLift`, naturality, extensionality, and local-hom component
readouts. Comparison computations are split into `Comparison/{Identity,Composition}` and expose
both strict and ordinary directions down to underlying arrows. The typed `map`, `map₂`,
`mapFunctor`, `mapIdIso`, and `mapCompIso` declarations remain the sole concrete owners, so the
specialized facade adds discoverable equations without introducing parallel maps or aliases.

Stable-universe maps are likewise separated into `Stable/Maps/{Construction,Computations,Naturality}`;
the relative stable maps use the matching `Stable/Relative/Maps` layout. The two stable strong
transformations each have independent `StrongTrans/{Forget,IdentitySection}/{Construction,Computations}`
leaves. A downstream statement that only needs objectwise data can therefore import the computation
leaf without importing naturality or strong-transformation coherence, while direct `1`-/`2`-cell
laws remain available under the same `forget.*` and `identitySection.*` namespaces. All old public
entry paths remain thin aggregates and all moved declarations retain their mathematical names.

The typed packaged pseudofunctor facade is split one step further by role. In each of
`Groupoids`, `Setoids`, and `Sets`, `AbsolutePseudofunctor/Computations/TwoCell` owns only packaged
`map₂` projections, while `Computations/LocalAction` owns the strict/ordinary
`mapFunctor.map` total transformation, component, underlying-arrow, `isHomLift`, naturality, and
extensionality readouts. Both leaves are exported by the `Computations` aggregate; no declaration
was renamed or duplicated. This keeps each reusable leaf below 150 lines and makes a downstream
import for local-hom calculations independent of comparison computations. The Cartesian ordinary,
strict, and relative leaves expose the same local-hom facade in their existing `TwoCell` leaves;
the relative leaf remains a single cohesive pseudo-comma boundary. Chap04's discovery entry
explicitly imports the strict aggregate so strict and ordinary APIs are visible together.

The neutral relative-inertia diagonal comparison and its fixed fibred/groupoid specializations
now expose the inverse inner comparison projections under the same `obj.aut.inv.{base,fst,snd}`
namespace as the forward `obj.aut.{base,fst,snd}` projections. The inverse statements use the
canonical `PseudoPullback.comparisonIsoApp` owner, so they expose no second comparison datum and
remain usable even though `PseudoPullback.comparison` itself is only the forward morphism.

The relative fibred pseudofunctor construction layer now imports only
`Relative.ToBased.Construction`; its stable forgetful and identity-section construction leaves
follow the same boundary. The hom-category functor construction gets the named `map₂.id` and
`map₂.comp` laws directly from `Action.Construction`, so it no longer imports
`Action.Computations.Map₂` merely to fill category-law fields. Thus construction files no longer
pull in complete computation aggregates merely to access semantic owners.

The `Relative.ToBased.Computations.Comparisons` leaf follows the same rule: it depends directly on
`ToBased.Construction`, since its endpoint formulas use only the forgetful pseudofunctor and
pseudo-comma projections. The action computation aggregate remains an independent import for
object, square, and `2`-cell readouts.

The Groupoids/Setoids/Sets packaged `AbsolutePseudofunctor/Computations/Action` leaves likewise
depend on their typed `Functoriality.Construction` owners rather than importing neutral
`Functoriality.Computations.Action`. Their statements read the typed packaged action and the
neutral data owners directly; neutral projection formulas remain opt-in through the neutral
computation aggregate.

The direct Groupoids and Setoids typed action owners now place `map₂.id` and `map₂.comp` beside
the `map₂` data in their construction leaves, and their hom-category owners consume those named
laws. This matches the Sets owner and keeps the local-functor law fields from depending on
anonymous proof placeholders; the computation leaves retain the component, naturality, and
whiskering API only.

The heterogeneous cartesian absolute-inertia map now has the same computation surface as the
fixed fibred map: `map.obj`, `map.aut`, `map.hom`, `map.id`, and `map.comp` complement
`map.toBasedFunctor` and `map.toFunctor`. These formulas are stated for the neutral
`BasedCategory.inertia (BasedCategory.ofFunctor p)` carrier, so they are reusable for arbitrary
source/target categories and do not require a fixed-universe wrapper.

Construction imports are now consistently narrow in the remaining cartesian support. Stable
absolute maps depend only on pseudofunctor/map construction and cartesian forgetting; stable
relative strong-transformation constructors depend on `Stable.Relative.Maps.Construction`; the
object-level strong-transformation constructor depends on `Pseudofunctor.Composition.Identity`
instead of the full composition computation aggregate. The relative action hom-functor owner also
owns `map₂.id` and `map₂.comp` directly, so its construction no longer imports a computation leaf
just to fill category-law fields. This gives every construction leaf a one-way dependency on
semantic owners, with computations layered above it.

The inverse comparison maps for the neutral, fixed fibred, and fixed groupoid surfaces now all
expose `diagonalComparison.inverse.map.base` alongside `map.hom`. The base equation uses the
canonical `PseudoPullback.fstBaseIso` transport on both endpoints, making the three surfaces
interchangeable for downstream base-map calculations.

Absolute transformation naturality leaves now import only their typed action constructions rather
than the complete typed `Computations.TwoCell` aggregates. Typed comparison leaves follow the same
rule. Consequently a client asking only for `comp_forget`, section naturality, or a comparison owner
does not load component/extensionality computations transitively.

Neutral based inertia now has a focused `Computations` layer as well. `Computations.Maps` exposes
the object and arrow readouts of the relative and absolute forgetful maps, while
`Computations.Sections` exposes the object, automorphism, and arrow readouts of their identity
sections. These theorems project the existing neutral owners and introduce no parallel data. The
based functoriality aggregate exports the focused layer for convenience, while construction leaves
continue to depend only on `Based` or `Section`.

The relative-to-absolute comparison is split in parallel as
`ToInertia/{Construction,Computations}`. Its computation owner exposes the canonical `toFunctor`
bridge plus direct retained-object, retained-automorphism, and retained-underlying-arrow formulas;
the public equations no longer expose the implementation detail of applying an identity functor.
This keeps the neutral statement aligned with the typed cartesian `toInertia` facade.

The neutral stable-universe transformations follow the same boundary:
`Functoriality/StrongTrans/{Forget,IdentitySection}/{Construction,Computations}` now separate
coherence assembly from component readouts. Each computation leaf exposes both explicit component
and packaged naturality `hom`/`inv` underlying-identity formulas, as well as the strong-transformation
`app` and `naturality` bridges. The ordinary morphism equations remain ordinary `C`-arrows, while
the inertia comparison equations retain `RelativeInertia.hom`; no coercion-heavy wrapper is added.

## 2026-08-06: neutral projection, section, and diagonal boundaries

The neutral based inertia spine now has explicit focused owners for the remaining object-level
construction layers. `Based/{Verticality,Construction,Computations}` separates the generic
hom-lift property and canonical based-category owners from object/underlying-arrow equations.
`Section/{Construction,Computations}` does the same for identity sections, while
`Cartesian/Forget/{Construction,Computations}` isolates the cartesian forgetful owner from its
`toBasedFunctor` and object/map projections. The unsuffixed paths remain thin aggregates; moved
declarations retain their names and no compatibility aliases are introduced.

Projection and comparison data follow the same one-way dependency. `Projection/Objects/{Construction,
Computations}` owns the fixed fibred relative/absolute inertia objects and their retained
`toBasedCategory`, `total`, and `p` equations. `Square/Routes` and `Square/Comparison` each separate
construction from route/component computations, and `DiagonalComparison/RelativeDiagonal` and
`DiagonalComparison/Unit` use the corresponding split. The neutral diagonal equivalence now has
direct packaged unit underlying identities and counit `base/fst/snd` projections in both directions;
the square comparison has packaged underlying-arrow equations. These are typed readouts of the
canonical owners, not parallel comparison data.

Construction leaves in this group import only construction owners (for example
`Based.Construction` or `RelativeDiagonal.Construction`); computation leaves sit above them and
aggregates export both layers for convenience. `Square/Comparison/Construction` remains a cohesive
private-coherence owner because splitting its private assembly would force implementation details
into the public API. Focused leaves and the full `Chap04` import have been checked with
`lake env lean`; only the existing statement-stage `sorry` debt remains.

The same projection facade is now mirrored by the typed object owners in
`Groupoids/Objects`, `Setoids/Objects`, and `Sets/Objects`: each exposes
`relativeInertia.p.{obj,map}` and `inertia.p.{obj,map}` in addition to the bundled `.p` equation.
The right-hand sides are the neutral `X.p.obj` and `X.p.map (RelativeInertia.hom φ)` formulas, so a
consumer can move between generic and full-sub-bicategory specializations without changing its
rewrite vocabulary.

## 2026-08-06: fixed diagonal and typed transformation boundaries

The fixed fibred and fixed groupoid pseudo-pullback surfaces now use the same physical split for
`RelativeDiagonal`, `Comparison`, and `Inverse`: each unsuffixed path is an aggregate, each
`Construction` leaf owns only the canonical data and fibredness bridge, and each `Computations`
leaf owns the object/map projection equations. The comparison and inverse constructions depend on
the relative-diagonal construction leaf rather than on its aggregate, so owner-only imports remain
acyclic. Their public readouts cover base, first, and second projections, including the inverse
inner-comparison paths needed for transport calculations.

The typed `Groupoids`, `Setoids`, and `Sets` projection facades follow the same rule for their
relative-functoriality maps: construction, computation, and (where needed) comparison readouts are
separate leaves. In particular, the set-fibred map exposes the packaged square natural isomorphism
and its `hom`/`inv` component projections without requiring unrelated map computations. The typed
object and map APIs therefore have the same owner/readout vocabulary as the neutral layer.

Chap04 discovery now imports focused computation leaves explicitly where it uses `p.obj`, `p.map`,
comparison, or inverse readouts. This makes the import contract visible at the use site instead of
relying on a broad aggregate. All focused leaves, their aggregates, the stack set-fibred object
facade, and the complete Chap04 entry pass the lightweight `lake env lean` check; no `lake build`
was run.

The typed absolute-transformation facade is now split in the same way. In each of
`Groupoids/AbsoluteTransformations/Maps`, `Setoids/AbsoluteTransformations/Maps`, and
`Sets/AbsoluteTransformations/Maps`, `Construction` owns `forget`, `identitySection`, and the
thin-fibre equivalence where it exists; `Computations` owns `toBasedFunctor`, `toFunctor`, object
and arrow readouts, and inverse-composite equations. The corresponding `StrongTrans` paths have
the parallel split for strong-transformation owners and their component/naturality/equivalence
readouts. This makes a downstream object calculation independent of strong-transformation
coherence and keeps all three typed variants aligned.

The typed naturality leaves import only the corresponding map `Construction` leaf, and typed
strong-transformation constructions import only the neutral forget/identity-section construction
leaves. Thus neither owner layer reaches a computation aggregate through a compatibility root.

The asymmetry between the variants is intentional: setoid- and set-fibred maps expose a left
inverse/equivalence because their fibres are thin, while the groupoid-fibred map exposes only the
right inverse. Adding a groupoid equivalence would change the mathematics rather than improve
reuse. The three typed naturality modules and stack consumers compile against the focused leaves.

## 2026-08-06: stable relative transformations and equivalence ownership

The stable-universe relative transformation facades for `Groupoids`, `Setoids`, and `Sets` now
follow the same three-way boundary. `RelativeFunctoriality/Stable/Construction` owns only
`forget`, `identitySection`, and the thin-fibre equivalence data where valid. `Computations` owns
the based/total functor projections, object and arrow formulas, inverse-composite equations, and
equivalence projections. `Naturality` owns square compatibility and the set-fibred
relative-to-absolute bridges. The unsuffixed paths are aggregates, so owner-only consumers no
longer load naturality or computation theorems transitively.

The neutral `DiagonalComparison/Equivalence` path is also split into `Construction` and
`Computations`. The construction leaf owns the explicit quasi-inverse and the two canonical
`IsEquivalence` instances; the computation leaf owns its `inverse`, `unitIso`, and `counitIso`
projections. Fixed fibred and fixed groupoid equivalence constructions now import this owner leaf
directly. Likewise, typed absolute strong-transformation constructions import their absolute
pseudofunctor and map owners directly instead of routing through the naturality aggregate.

The cartesian object-lift boundary treats `forget.strongTrans.app_mem` and
`identitySection.strongTrans.app_mem` as construction witnesses: they are the preservation facts
required to build the stable locally induced transformations, rather than optional component
readouts. They therefore live beside the object-lift strong-transformation owners. The stable
forget/identity-section construction leaves import that construction directly; ambient component
and naturality equations remain in `Computations`.

These boundaries preserve every public declaration name and introduce no aliases. The focused
leaves, fixed specializations, typed aggregates, and complete Chap04 import pass the lightweight
Lean check; only statement-stage proof placeholders remain.

## 2026-08-06: two-fibre-product cells and categorical-pullback transport leaves

The generic two-fibre-product map owner follows the neutral compatible-cell model of Stacks
003O: `map₂.hom`, `map₂.base`, `map₂.fst`, `map₂.snd`, `map₂.naturality`, and `map₂.ext` are
available from the neutral locally-induced and full-subbicategory functoriality owners. The
fibred-category facade deliberately keeps an opaque `map₂` with only its stable
`map₂.base`/`fst`/`snd` reduction API, together with functor, identity, and composition readouts in
`Fibered/CategoryOver/TwoFibreProduct/Map/Computations/Action`. Consumers that need the complete
underlying or naturality API descend explicitly to the neutral owner imported by the aggregate.
This keeps ordinary equality at the explicit pseudo-pullback carrier, where the endpoints are
fixed, while the bundled pseudofunctor facade correctly retains `≍` for induced endpoint
transport. It also prevents application imports from repeatedly elaborating the complete induced
endpoint construction.

Categorical-pullback equivalence computations are now physically grouped by owner:
`Equivalences/Computations/{Base,Legs,Swap,LeftDomain,RightDomain}`. The left- and right-domain
families additionally separate `Basic`, `Computations`, and `Equivalence/{Construction,Computations,Projections}`.
The unsuffixed paths are aggregates only; no compatibility alias or duplicate data owner was
introduced. This mirrors the Stacks distinction between generic 2-fibre-product data and the
Cat-level triple model (003O/003R), and makes a downstream import of one transport family
independent of the others.
