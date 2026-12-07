# Chap04 API 重构审计（mathlib 4.32）

更新时间：2026-08-06

## 范围与目标

本审计以 `stacks_project/Chap04` 为核心，并检查直接消费其公共 API 的代表性下游文件；
只有在验证 import 边界与调用便利性所必需时才修改下游 import 或机械适配。

目标不是逐字复制 Stacks Project 的表述，而是为整个后续形式化工程建立稳定的数学 API：

- 优先复用 mathlib 4.32 的 canonical owner；
- 一个数学对象只保留一个 public data owner；
- readable facade 可以保留，但表示层 structure 应 private；
- 等价表述通过 `_iff`、constructor、projection 和 comparison API 暴露；
- notation 只在显著降低 statement 阅读成本时引入；
- 删除零复用的别名、数字后缀名字及依赖任意默认选择的公共谓词；
- STATEMENT 阶段的新 theorem/lemma 只记录精确 statement 与证明策略，proof body 为 `:= sorry`。

## statement 质量评价准则

“下游当前能否调用”只是一个验收维度，不是 statement 设计的最高原则。每个新增或保留的
public statement 都应同时通过以下五项审计：

1. **已有库复用**：先检索 mathlib 与项目中性的 canonical owner。若 statement 只是给现有
   declaration 换名、重新打包同一数据或重复一个现成 typeclass，应改为 recall、直接使用或
   thin bridge。复用程度按“直接使用 owner → 原子 bridge → 新 owner → 平行 wrapper”由好到坏。
2. **数学抽象层级**：选择能准确表达数学内容的最一般自然层级，而不是机械照搬条目所在章节。
   需要区分一般 category/bicategory 事实、基于显式 cleavage 的事实、依赖 chosen cleavage
   的 specialization、以及某个 Stacks application。一般化不能删除原文必要假设，也不能把对象
   局部条件偷偷提升为全局 typeclass。
3. **形式化翻译质量**：教材叙述保留在 label facade 和 docstring；root statement 应使用形式化
   数学的 canonical 语言，例如 `ObjectProperty`、`MorphismProperty`、`Functor.Fiber`、
   universal property、equivalence、naturality 或 coherence equation。原文的“取一个”“显然
   相容”“组成一个范畴”等措辞不能原样成为含糊的 package。
4. **领域建模一致性**：常见数学对象必须采用该领域在 mathlib 中的既有建模方式与命名习惯。
   例如 fiber 使用 `Functor.Fiber`，`Cat/C` 使用 `BasedCategory`，纤维范畴使用
   `FiberedCategoryOver`，对象/态射性质使用 `ObjectProperty` / `MorphismProperty`，弱函子使用
   `Pseudofunctor`；不得在章节内建立竞争 carrier。
5. **长期复用与粒度**：以跨章节、跨项目的长期证明为消费者。primitive data、property、
   choice specialization、constructor、projection、`_iff`/`_spec`、extensionality、
   normalization 和 composition coherence 应按数学职责拆开。避免巨型 conjunction，也避免把
   每个投影都包装成没有独立语义的别名。

采用如下层级顺序：

```text
mathlib canonical owner
  → project-neutral intrinsic/explicit-data owner
  → named chosen/default specialization
  → chapter label facade
  → application-specific construction
```

import 只能沿该方向向下依赖。中性模块必须在不导入 `Chap04` 的条件下独立编译；章节文件应尽量
只保留 source-faithful recall、专门化或 bridge。显式 choice 与默认 choice 必须分层：基础 API
接受显式 cleavage，`ChosenCleavage` 层才使用 `Cleavage.ofIsFibered`。同理，存在性 statement
可以使用 `Nonempty`，但 concrete functor、map、comparison、fiber family 等数据不能藏在
`Nonempty`、`Exists` 或公开的 `Classical.choice` 后面。

每个 statement 的最低可用面至少包含其自然的 constructor/projection 或 introduction/elimination
API；若对象带多项条件，还应提供能同时恢复这些条件的 `_spec` / `_iff`。对长期调用最关键的
normalization、naturality、identity、composition 与 extensionality 应拆成原子 theorem，而不是
要求下游反复展开实现。

## 已确认的核心 owner

| 主题 | canonical owner | 结论 |
|---|---|---|
| 子双范畴 | 一般表示为 `StrictPseudofunctor` + `StrictPseudofunctor.IsEmbedding`；特殊层使用 `ObjectProperty.FullSubbicategory` / `Bicategory.LocallyInducedBicategory` | equality-level embedding 与 locally-full/full constructors 分层；不再手写冗长 `Subbicategory` package |
| 双范畴嵌入 | `StrictPseudofunctor.IsEmbedding` | equality-level presentation；与 invariant `IsLocallyEquivalence` 区分 |
| cospan 变换 | mathlib `Limits.CatCospanTransform` | 直接复用其 `id`、`comp`、2-cell 与 coherence |
| bicategorical cospan 变换 | `Bicategory.CospanTransform`，其根 owner 为 mathlib `Pseudofunctor.StrongTrans` | 三个顶点、两条生成自然同构只是 walking-cospan facade；modification 由 `Hom.mk` 构造，以 `left_naturality` / `right_naturality` 和三分量 `ext` 读出，经 `Hom.map` 沿任意 pseudofunctor 作用，并由 `map.functor` 组织为固定 cospan 对之间的 hom functor；端点对称性由 `swap`、`Hom.swap` 与 `swap.functor` 统一拥有 |
| bundled bicategorical cospan symmetry | `Bicategory.Cospan.swap : StrictPseudofunctor (Cospan B) (Cospan B)` | object、`1`-cell、`2`-cell 均直接交换左右数据；raw bridge 位于 `swap.map.toCospanTransform` / `swap.map₂.toModification`，strict comparison 与 involution computation 位于同一 `swap` 子树 |
| 指定对象原像的 quasi-inverse | `Functor.objwiseIsoLift` / `objwiseIsoLift.compIso` / `objwiseIsoLift.equivalence` | mathlib `Functor.inv` 处理任意选择；中性 companion 保留外部指定的 `jObj` 与对象同构，并公开 object/map/component computation |
| categorical pullback map | `Limits.CategoricalPullback.map` | `CatCospanTransform` 到 pullback functor 的短入口；`mapFunctor` 保留其真实 functorial data |
| categorical pullback relative diagonal | `Limits.CategoricalPullback.diagonal`、`diagonalComparison`、`DiagonalComparison.equivalence` | `Δₚ` 只作为可选可读 notation；postcompose/toDiagonal 与所有显式逆的 assembly 保持在 canonical owner 背后 |
| bicategorical conical bilimit | project `Bicategory.PseudoCone.IsBilimit` | 本地检索确认 mathlib 4.32 尚无 generic bicategorical pseudocone/bilimit owner；项目层以 Yoneda comparison 的逐点 equivalence 定义语义，不是重复别名 |
| bicategorical pseudo-pullback cone | `Bicategory.PseudoPullbackCone` readable facade + generic `PseudoCone` semantics | 四字段 facade 降低 statement 负担；hom、2-hom 与 bilimit 语义由 generic owner 提供 |
| `Cat/C` 中的 explicit pseudo-pullback | `BasedCategory.PseudoPullback F G` | bundled based category 是唯一 public owner；raw object/hom carriers private；cospan transformation、modification 与固定 hom-category 分别由 `map`、`map₂`、`mapFunctor` 作用，`map.compProjection` 公开其固定 base 公式；对称性由显式 `swap`、`swap.quasiInverse` 与 `swap.equivalence` 拥有 |
| identity pseudo-pullback graph | `BasedCategory.PseudoPullback.graph`、`graph.quasiInverse`、同宇宙的 `graph.equivalence` | graph 的对象/态射与异宇宙准逆数据位于一般 based-category 层；`graph.{obj,map,fst,snd}`、`graph.{unitIso,counitIso}` 直接承载细粒度 readout；只有 source/target 确实落在同一 bicategory 时才打包 equivalence，property-selected 层复用 generic equivalence lift，groupoid-fibred closure 不污染构造层 |
| property-selected two-fibre product | `CategoryTheory.TwoFibreProduct` | 对任何在 explicit based pseudo-pullback 下封闭的 `ObjectProperty.FullSubbicategory`，统一提供 `apex/fst/snd/comparisonIso`、`map`、`map₂`、`mapFunctor`、`map.fstIso/sndIso`、`mapIdIso/mapCompIso/mapComparison`、`swap` 与 `cone`；Groupoids、Sets、Setoids 只提供 closure instance |
| fibred categories | `FiberedCategoryOver C` | `BasedCategory` 的 locally induced/full-sub-bicategory owner |
| split cleavage | `Functor.SplitCleavage`，primitive predicate 为 `Functor.Cleavage.IsSplit` | splitting 的 intrinsic data owner；strict reindexing functor laws 只作为派生 API |
| fibred in groupoids | `Functor.IsFibered.InGroupoids` | intrinsic 条件为 `IsFibered` 加所有 total morphism Cartesian；fiberwise groupoid 是等价 API |
| fibred in sets / setoids | `Functor.IsDiscreteFibration` / `Functor.IsFibered.InSetoids` | strict unique lifting 与 invariant faithful groupoid fibration 分层；不另包一层 data owner |
| equivalence into a discrete category | `Functor.isoClassesEquivOfIsEquivalence` / `Equivalence.isoClassesEquiv` | 一般同构类到离散 target 的等价先归入 ordinary-category owner；property 版本显式标出 mathlib quasi-inverse choice，给定 `≌` 的版本直接计算到 supplied inverse |
| fiberwise isomorphism-class presheaf | `Functor.fiberIsoClassPresheaf`；`CartesianBasedFunctor.fiberIsoClassMap`；`BasedFunctor.fiberIsoClassMap` | construction 只要求 fibredness；cartesian map 是一般函子性，target-in-groupoids 是常用自动-cartesian specialization；不把 setoid special case 误作根 owner |
| `Cat/C` 中的等价 | 固定 morphism 的 Prop/typeclass 为 `BasedFunctor.IsEquivalence`，choice API 为 `asQuasiInverse`；同 owner bundled data 为 `F.asEquivalence : X ≌ Y` | 对照 mathlib 的 `Functor.IsEquivalence` / `Functor.asEquivalence` 分层；数学 statement 若需要继续组合 equivalence，直接保留 `e : X ≌ Y`，异 universe 时仍可使用同一个 morphism property |
| representability | `FiberedCategoryOver.Groupoids.IsRepresentable` | canonical 定义为普通固定 bicategory 中 `∃ U, Nonempty (X ≌ slice U)`；`IsRepresentable.Lifted` 处理同一 saturated owner，`IsRepresentable.OverBase` 仅处理 heterogeneous boundary |
| relative representability | `FiberedCategoryOver.Groupoids.relativelyRepresentable` | 普通固定 owner 中以 `MorphismProperty`、canonical `baseChange` 与 `IsRepresentable` 定义；`relativelyRepresentable.overBase` 隔离 resizing |
| inertia / relative inertia | `Inertia C` / `RelativeInertia F`；over-base 层为 `BasedCategory.inertia` / `relativeInertia` | 一般 owner 负责自同构、intertwiner、kernel 条件及 `Cat` 上完整的 universe-changing strict pseudofunctor；based/fibred 层分别复用同一 object、`1`-cell、`2`-cell action，并公开 hom functor、iso、whiskering、forget/section `2`-naturality 与各层 pseudofunctor；`Square` 独立负责 pseudo-pullback universal property |
| bicategory homotopy `1`-category | `Bicategory.HomotopyCategory B` | homwise `π₀` 是唯一 owner；category assembly private，`mkHom`、`quotient` 与 locally-discrete descent 为 public API |
| co-Grothendieck realization | `Pseudofunctor.CoGrothendieck.realization` | strict pseudofunctor 是 public owner；prelax/core/coherence assembly private |
| colax comma bicategory | `ColaxComma F G` 的 public `Bicategory` instance | raw identity/composition/whiskering/coherence implementation private；endpoint 与 cell computation API 公开 |
| strict costructured arrows / strict slice | `Bicategory.StrictCostructuredArrow K X` / `Bicategory.StrictSlice X` | 一般 strict-pseudofunctor owner 位于中性层；`StrictSlice` 只是 identity specialization，并提供 object、1-cell、2-cell 的 constructor/ext/normalization API |
| explicit/default cleavage pseudofunctor | `Functor.Cleavage.toPseudofunctor` / `Functor.fiberPseudofunctor` | choice-free owner 与默认-choice specialization 分模块；后者只在 `ChosenCleavage` 层出现 |
| fibered morphism coherence | `CartesianBasedFunctor.Reindex.mapIso` / `FiberedCategoryOver.{strongTrans,strongTrans₂}` | universe-polymorphic explicit owner 在底层，默认 cleavage 的 strong transformation 与 modification 是可组合 specialization |
| 不同 base / fiber universe 间的 indexed functor | `Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor` | component functor、reindexing naturality、identity/composition coherence、composition、restricted-hom transport 与 fiberwise equivalence 位于同一中性 owner；不强迫两端进入同一 `Cat` universe 后伪装成 `StrongTrans` |
| categorical pullback 的 fiber base change | `Limits.CategoricalPullback.leftProjectionFiberIndexedFunctor` / `canonicalLeftProjectionFiberIndexedFunctor` | 显式 cleavage 是 intrinsic owner；chosen induced cleavage 与两端 mathlib selected cleavage 分别为 specialization 和 application boundary，change-of-cleavage 不泄漏给调用者 |
| indexed equivalence 的 descent API | `IndexedFunctor.mapHom_pullHom` / `presheafHomIso` / `isPrestack_of_isPrestack` | `pullHom` 自然性、Hom-set equivalence、Hom-presheaf natural iso、`ULift` 与 prestack transport 逐层拥有；categorical-pullback 文件只给薄 specialization |
| adjoint-factorization target fibers | `FiberedCategoryOver.AdjointFactorization.overTarget` / `targetFiber` / `fiberSource` | target leg 再组织成 fibred category，fiber object、comparison square、source restriction 与 presheaf pullback 均有中性 API |
| split and `2`-Yoneda models | `Functor.SplitCleavage` / `Functor.IsFibered.Split` / `TwoYoneda.splitToOriginal` | intrinsic split data、groupoid specialization与 `2`-Yoneda realization 分层，章节只保留标签 recall |
| dotted-arrow postcomposition | `DottedArrow.postcomposeFunctor` | object/map assembly private；public functor、projection computation 与 equivalence property 构成 facade |
| dotted-arrow factorization | `Functor.MappingPath`、`MappingPath.inclusionEquivalence`、`DottedArrow.factorRightFunctor`、`pasteFunctor`、`factorPasteNatIso`、`Factorization.fiberComparison` | mapping-path inclusion 的逆严格固定为第二投影；functor 与 natural-iso owner 公开，所有 object/map/coherence assembly private；下游只依赖投影 simp API |
| 饱和乘法系统 | `MorphismProperty.HasSaturationAxiom` / `MorphismProperty.saturation` | MS4 由性质 class 拥有；饱和化由 `ClosureOperator (MorphismProperty C)` 拥有，固定点直接写作 `saturation S = S`，不再包一层 `IsSaturated` |
| 单对象范畴与 Ore localization | `SingleObj.submonoidProperty`、`RingHom.toAdditiveFunctor`、`SingleObj.oreLocalizationFunctor_isLocalization` | submonoid/calculus 位于 monoid 层，加性结构位于 preadditive/ring 层，Ore localization 泛性质位于 localization 层；显式左右分母条件不再要求无关的 `Ring` 结构 |
| 左右分式的 Hom-colimit 公式 | `MorphismProperty.LeftFraction.Localization.homColimit.typeEquiv` / `MorphismProperty.RightFraction.Localization.homColimit.typeEquiv` | denominator category、显式分式、`ColimitType` 等价及 coprojection 计算公式位于 localization 中性层；章节 remark 只 recall |
| essentially constant diagrams | `Limits.Cocone.IsEssentiallyConstant` / `Limits.Cone.IsEssentiallyConstant`、`IsFiltered.IsEssentiallyConstant` / `IsCofiltered.IsEssentiallyConstant` | cone/cocone 的 primitive 条件、diagram property、对偶、函子保持及 canonical (co)limit 分层；不以 Ind/Pro presentation 反向定义一般概念 |
| Ind / Pro 与 essentially constant objects | mathlib `Ind`，project `Pro`，以及 `Ind.limHomEquiv` / `Pro.limHomEquiv` | `Pro` 按 `Ind Cᵒᵖ` 建模；representability criteria、sequential representatives 与 Hom-colimit presentation 各自为 leaf API |
| fiberwise equivalence criteria | `FiberedCategoryOver.faithful_iff_fiberwise` / `fullyFaithful_iff_fiberwise` / `exists_equivalence_of_fiberwise` | theorem 只需要一般 fibred categories；等价结论直接返回 `∃ e : X ≌ Y, e.hom = F`，不再由 fibred-in-groupoids 条目或 heterogeneous property 拥有 |
| preorder antisymmetrization | mathlib `Antisymmetrization` / `preordToPartOrd`，project `toAntisymmetrizationIsEquivalence` | quotient carrier 与 reflector 直接复用 mathlib；项目只补 nonempty/directed instances 及 thin-category equivalence bridge |
| walking idempotent | `Limits.WalkingIdempotent` | 采用 limits shape namespace；filtered instance、idempotent-completeness criterion、`Type` 中的 image cocone与 colimit comparison 分为原子 API |
| 离散 Grothendieck correspondence | `FiberedCategoryOver.Sets.ofPresheaf` / `Functor.fiberObjectPresheaf` / `FiberedCategoryOver.Sets.toPresheaf` | category-of-elements 与 fiber-object presheaf 是双向 owners；`ofPresheafQuasiInverse` / `toPresheafQuasiInverse` 固定命名准逆，choice independence 由任意 cleavage 的 spec 暴露 |
| pseudofunctor essential image | `Pseudofunctor.essImage` | `ObjectProperty` owner，strict-image seed 与 equivalence-closure instance 支持通用 transport |
| right internal Hom | `RightInternalHom C` | bifunctor与 `tensoringRight C ⊣₂ hom` 同一 data owner；notation `X ⟶[H]ᵣ Y` 只在 opt-in scope 中开放 |

## 下游基础设施验收

“基础设施足够”不等于所有历史应用已经机械迁移完成。中性 owner 以新 statement 是否能在不展开
表示层、不重复选择数据、也不导入 `Chap04` 的条件下表达为验收标准：

| 应用模式 | 首选入口 | 下游所需工作 | 验收 |
|---|---|---|---|
| 给定显式 cleavage 的 fiber pseudofunctor | `Functor.Cleavage.toPseudofunctor` | 传入数学上指定的 cleavage | 充分；不依赖 choice |
| 只给定 `p.IsFibered` 的默认 fiber pseudofunctor | `Functor.fiberPseudofunctor` | 导入 `ChosenCleavage.Pseudofunctor` | 充分；choice 边界在模块名中可见 |
| fibred morphism 与 reindexing 的交换 | `CartesianBasedFunctor.Reindex.{mapIso,natIso}`、`FiberedCategoryOver.Reindex.{mapIso,natIso}` | 显式层或默认-choice 层二选一 | 充分；iso、naturality、identity、composition 与 modification 已拆开 |
| categorical pullback projection 的逐 fiber 等价 | `leftProjectionFiberEquivalence`、`chosenLeftProjectionFiberEquivalence` | 显式 cleavage 或 `p.IsFibered` specialization 二选一 | 充分；forward/inverse、unit/counit、object/map computation 均有 owner |
| selected pullback fiber 与 reindexing 的交换 | `canonicalLeftProjectionRestrictionIso`、`canonicalLeftProjectionReindexSourceCartesianHom`、`canonicalLeftProjectionReindexTargetCartesianHom` | 直接使用 mathlib 的 `fiberPseudofunctor (π₁ u p)`；fiber 目标用 naturality，ambient 目标用两条 `_fac` | 充分；naturality、identity、composition、hom/inv 与 total cartesian characterization 均已具名 |
| pullback fiber 上 restricted morphism / `pullHom` | `canonicalLeftProjectionRestrictedHomEquiv`、`canonicalLeftProjectionFiberIndexedFunctor_mapHom_pullHom` | 正向用 `mapHom`，反向用 equivalence 的 `symm`，复合 restriction 用 `_pullHom` | 充分；不再安装局部 fully faithful instance，也不展开 cartesian uniqueness |
| pullback fiber 的 Hom presheaf与 prestack | `canonicalLeftProjectionPresheafHomIso`、`canonicalLeftProjectionFiber_isPrestack` | 提供 target prestack 与各 slice 上 `Over.post u` 的 continuity | 充分；pointwise equivalence、naturality、`ULift`、sheaf transport 被中性 owner 封装 |
| 固定 pseudofunctor 的 Hom-presheaf端点运算 | `presheafHomPostcomp`、`presheafHomPrecomp`、`presheafHomMapEndpoints`、`presheafHomFunctor` | 单端点计算用 pre/postcomp；同时改变两端点时用 endpoint map 或其 functor map | 充分；identity slice、elementwise apply、identity/composition、两端交换及 `mapIso = presheafHomCongrIso` 均已具名 |
| strong transformation 对 Hom-presheaf的作用 | `StrongTrans.presheafHomMap`、`presheafHomNatTrans` | 固定端点用前者；需要端点自然性时直接使用后者 | 充分；slice naturality、端点 morphism/iso、pre/postcomp、identity/composition 与 modification compatibility 分层 |
| based/fibred `2`-morphism的逐 fiber 限制 | `BasedNatTrans.fiber`、`BasedCategory.fiberFunctor`、`FiberedCategoryOver.fiberNatTrans`、`fiberHomFunctor` | based 层或 fibred owner 层二选一；沿 fiber iso transport 直接调用 `_app_transport` | 充分；component/total-arrow readout、naturality、identity/composition、iso 的 refl/symm/trans 均无需重建 |
| fiberwise isomorphism classes 的函子性 | `CartesianBasedFunctor.fiberIsoClassMap.{app,app_mk,id,comp,eq_of_iso,eq_of_hom}`；target groupoid 时的 `BasedFunctor.fiberIsoClassMap.{app,app_mk,id,comp,eq_of_hom}`；`componentsMap` | 一般情形给 cartesian functor 和可逆变换；任意 `2`-cell 的 equality 仅在 target groupoid 时使用 specialization | 充分；component、represented class、identity、composition、可逆 `2`-cell invariance 与 groupoid-target 的一般 `2`-cell invariance 都有原子 API，`componentsMap` 不再重复拥有底层数据 |
| discrete target fiber 上的同构类等价 | `Functor.isoClassesEquivOfIsEquivalence` / `Equivalence.isoClassesEquiv`；`fiberFunctorIsoClassesEquivOfIsEquivalence` / `fiberFunctorIsoClassesEquivOfEquivalence` | ordinary-category 使用通用 owner；需要指定 based/bicategorical inverse 的 fiber computation 时使用后两者 | 充分；两种方向均有 `apply` / `symm_apply`，前者不额外选择代表元，后者保持 `F.inv.fiberFunctor` / `e.inv.fiberFunctor` 的最短计算式 |
| associated sets 与其 setoid image 的逐 fiber计算 | `associatedSetsToPresheafIso`、`associatedSetsFiberEquiv`、`FiberedCategoryOver.Sets.toSetoids.fiberEquiv`、`toAssociatedSetsTargetFiberEquiv` | 使用 hom/inv component、apply/symm_apply 与 naturality；不选择同构类代表元 | 充分；straightening comparison、owner transport 与两者复合均有显式 map 和 naturality API |
| descent-data morphism 与 objectwise iso | `Pseudofunctor.DescentData.eval`、`isoApp`、`hom_isIso_iff` | 逐 component 读取 morphism/iso，或由全部 component 的 `IsIso` 推回整体 | 充分；evaluation functor、hom/inv readout 与 transition iso 两个方向的 naturality 均在中性层 |
| identity-base indexed functor 对整份 descent data 的作用 | `IndexedFunctor.mapDescentData`、`mapDescentDataHomEquiv` | 直接映射 object、overlap hom 与 descent morphism；fiberwise fully faithful/equivalence 由 typeclass 传递 | 充分；pullback law、self/cocycle law、morphism commutativity、functor laws与 hom inverse 不再由应用重建 |
| canonical descent、family pullback 与 indexed transport 的兼容 | `toDescentDataCompMapDescentDataIso`、`pullFunctorCompMapDescentDataIso`、`toDescentDataPullFunctorMapDescentData_hom_app` | 使用两个自然同构及其 hom/inv component；需要整个组合图时直接调用具名 coherence | 充分；不再逐 component 展开 `mapComp'`、`pullHom` 或重新证明 comparison hexagon |
| fibred-category morphism对 descent data 的直接作用 | `FiberedCategoryOver.descentDataFunctor`、`toDescentDataCompDescentDataFunctorIso`、`pullFunctorCompDescentDataFunctorIso` | 普通 transport 传 morphism 与 family；equivalence transport 直接传 `e : A ≌ B` | 充分；显式 cleavage owner、chosen specialization、最短 bundled 入口分层，且 `isPrestack_iff e` / `isStack_iff e` 无需先安装 morphism property instance |
| 一般 strict costructured arrow / strict slice | `StrictCostructuredArrow`、`StrictSlice` | 用 `homMk` / `hom₂Mk` 或 specialization 下的 `Hom.mk` / `Hom₂.mk` | 充分；无需 record-literal 依赖 carrier 表示 |
| cospan modification 对 explicit / selected two-fibre-product map 的作用 | `CospanTransform.Hom.mk`、`Hom.map`、`CospanTransform.map.functor`；三层统一使用 `map₂` / `mapFunctor` | 用三端 2-cell 与两条生成自然性构造 modification；generic explicit/full-subbicategory 与 locally-induced owners 提供 `map₂.{hom,base,fst,snd,naturality,ext}`，fixed `CategoryOver` facade 保留稳定的 `base/fst/snd` readouts，完整 API 由其导入的 neutral owner 提供 | 充分；各层均有 identity、vertical composition、iso、projection、identity/composition 和 target-comparison computation。应用 facade 不重复展开 induced endpoint carrier，避免冷启动 elaboration 超时 |
| based functor 的 identity-pseudo-pullback factorization | `PseudoPullback.graph`、`graph.quasiInverse`、同宇宙的 `graph.equivalence` | heterogeneous construction 层读取 `graph.{obj,map,fst,snd}` 与显式准逆；进入 fixed bicategory 后直接取得 canonical equivalence，各 property-selected 层通过 generic full-sub/locally-induced constructor 提升该 owner | 充分；construction、异宇宙 explicit data、property closure 与 fixed-owner equivalence 分层，specialization 不再复制 coherence |
| explicit pseudo-pullback 的两腿交换 | `PseudoPullback.swap`、`swap.involution.iso`、`swap.quasiInverse`、`swap.equivalence.{hom,inv,unit,counit}` | 基础层对独立的 `X/Y/S` universe 直接取得 reverse swap 与 coherence；full-subbicategory / locally-induced 层通过 generic equivalence constructor 提升该 owner | 充分；不再由每个 property owner 重建 adjointification，旧 PascalCase construction namespaces 已移除 |
| mapping-path normalization | `Functor.MappingPath.inclusionEquivalence`、`inclusionEquivalence_*` | 逆函子直接使用 `π₂ (𝟭 D) F`，counit 分量按 stored comparison 化简 | 充分；不经 `asEquivalence` 选择逆对象，也不展开 iso-comma carrier |
| relative / absolute inertia over a base | `BasedCategory.relativeInertia`、`inertia`、`RelativeInertia.forget`、`identitySection`、`toInertia` | 对任意 `BasedFunctor` 直接构造；只有需要 projection fibredness 时才进入 `FiberedCategoryOver` | 充分；neutral inertia carrier 与 over-base packaging 分层，所有 data owner 有 `obj`/`p`/`toFunctor` 读出 |
| inertia 对 invertible based square 的函子性 | `BasedCategory.RelativeInertia.map`、`BasedCategory.Inertia.map`、`BasedCategory.RelativeInertia.toInertia.naturalityIso` | 四个 based categories 可处于独立 object/hom universes；通过 computation API 读取底层 neutral map | 充分；`naturalityIso.component` 的非 Prop payload 是显式 identity arrow，`sorry` 仅附着于交换性、自然性与互逆律 |
| inertia 对 `2`-cells 的作用及整体 pseudofunctor | `CategoryTheory.Inertia.pseudofunctor`、`BasedCategory.Inertia.pseudofunctor`、`FiberedCategoryOver.Inertia.pseudofunctor`；ordinary 局部层使用 `mapNatTrans` / `homFunctor` / `mapNatIso`，based/fibred 局部层使用 `map₂` / `mapFunctor` / `mapIso` | 按 ordinary、over-base 或 cartesian-preserving 层选择 raw owner；异 universe 的 based functors 直接用 `map₂` / `mapFunctor`，固定 owner 只在需要 coherence 时进入 pseudofunctor；各层 comparison 均位于 `mapIdIso.*` / `mapCompIso.*` | 充分；component 为原 natural transformation 在 underlying object 的分量，identity、vertical composition、左右 whiskering与 object/`1`-cell/`2`-cell computation 均具名；各层正面暴露真实 universe 提升，伪函子只保留结构桥 |
| relative-inertia 的 `2`-pullback universal property | `BasedCategory.RelativeInertia.Square.{cone,cone.isBilimit}` | 这是固定 `BasedCategory` universe 的 bilimit specialization；需要独立 source/target universes 时先使用中性 `PseudoPullbackCone`/comparison owner，当前没有伪造的 resize theorem | 同宇宙下充分；`cone.{pt,fst,snd,iso}` 均有命名 normalization theorem，不需展开 cone record。异 universe bridge 是明确 residual，而不是缺失的 source semantics |
| adjoint factorization target leg 的逐 fiber 构造 | `AdjointFactorization.targetFiber`、`fiberSource` | 给定 `F`、目标对象 `y`，按需复合或拉回 presheaf | 充分；fiber carrier 复用 `Functor.Fiber`，不另建竞争模型 |
| split fibred category 与 groupoid strictification | `Functor.SplitCleavage`、`Functor.IsFibered.existsSplitModel`、`Functor.IsFibered.InGroupoids.existsSplitModel`、`TwoYoneda.splitToOriginal.isEquivalence` | saturated fixed owner 直接消费 `X ≌ Y`；只有 strictification 确实升 universe 时使用 `...OverBase` | 充分；intrinsic split data、canonical equivalence 与 resizing boundary 分层，章节标签不是依赖入口 |
| dotted-arrow 的 postcomposition / factorization | `DottedArrow.postcomposeFunctor`、`factorRightFunctor`、`factorPasteNatIso` | 只读取 functor、natural iso 和 projection simp API | 充分；不暴露 assembly |
| 饱和化与 localization 中的分式计算 | `MorphismProperty.saturation`、`LeftFraction.Localization.homColimit.typeEquiv`、`RightFraction.Localization.homColimit.typeEquiv` | 直接使用 closure operator、membership iff、分式 spec 与 coprojection 公式 | 充分；无需导入 Chap04 或自行商掉分式关系 |
| monoid/ring 的单对象范畴 localization | `SingleObj.submonoidProperty`、左右 calculus `_iff_*DenominatorConditions`、`numeratorHom.toFunctor`、`Localization.equivalenceFromModel` | 用 monoid-level Ore 条件取得 calculus；ring 应用仅额外调用 `RingHom.toAdditiveFunctor` | 充分；复用 mathlib 的 `OreSet`、`OreLocalization` 与 generic localization model，不建立平行 localization owner |
| filtered/cofiltered essentially constant diagrams | `IsFiltered.IsEssentiallyConstant` / `IsCofiltered.IsEssentiallyConstant`、`Limits.Cocone.IsEssentiallyConstant.isColimit` / `Limits.Cone.IsEssentiallyConstant.isLimit` | 从 diagram property 取得 canonical cone/cocone，再调用 universal-property API | 充分；一般层不依赖 Ind/Pro |
| Ind/Pro 的 Hom 与 representability 判别 | `Ind.limHomEquiv`、`Pro.limHomEquiv`、两个 `isEssentiallyConstant_iff_exists_*` | 按需导入 `Ind.EssentiallyConstant` 或 `Pro.Basic` | 充分；与 source remark 解耦 |
| sequential pro-object 的普通 Hom 表示 | `Pro.SequentialHom`、`refine`、`toHom_refine`、`toHom_eq_iff` | 使用 monotone reindex + natural transformation，并通过 refinement API 比较代表元 | 充分；旧 richer representative package 不是 drop-in alias |
| fully faithful functor 的指定 quasi-inverse | `Functor.objwiseIsoLift`、`objwiseIsoLift.compIso`、`objwiseIsoLift.equivalence` | 传入 `jObj` 与 `X ≅ F.obj (jObj X)`，使用 computation lemmas 读取结果 | 充分；不会退化为 mathlib 任意选择的 `Functor.inv` |
| preorder-indexed system 的 partial-order replacement | `toAntisymmetrization_mono.functor.asEquivalence` | 直接复合或用 `Final` / `Initial` API transport (co)limits | 充分；不需要重新构造 quotient functor |
| idempotent splitting 与显式 `Type` colimit | `Limits.WalkingIdempotent`、`imageColimitCocone`、`colimitIsoImage` | 以 walking shape 表述一般判据，以 image cocone 读取 concrete realization | 充分；carrier/map 与 universal-property proof debt 分离 |

因此，后续新应用应直接导入最小中性 leaf module。旧文件若仍使用
`FibredCategoryOver` / `FibredCategoryMor`、orphan `.olean`、章节路径或对 full-subcategory
projection 的 definitional equality 假设，应视为 consumer migration debt。只有当一个新应用仍需
重复构造 carrier、functor map、choice、comparison 或 coherence statement 时，才说明 owner
本身仍不充分；不能仅为保持旧 record literal 或旧 namespace 可编译而增加兼容 wrapper。

## notation 决策

保留：

- `F ⊡ G`：mathlib categorical pullback 的既有 notation，明确保留两个 defining functor；
- `Δₚ H`：在 `CategoryTheory.Limits.CategoricalPullback` 的 opt-in scope 中表示 canonical relative diagonal `C ⥤ H ⊡ H`；它反复出现在 4.31.13–4.31.14 的 statement 与交换图中，显著降低阅读负担。
- `F ⊡₂ G`：在 `CategoryTheory.TwoFibreProduct` scope 中统一表示 property-selected full subbicategory 的 `TwoFibreProduct.apex F G`；在 `CategoryTheory.FiberedCategoryOver` scope 中表示额外限制 1-态射保持 strongly cartesian arrows 的 locally-induced apex。两个 scope 明确区分数学层级。
- `X ⟶[H]ᵣ Y`：仅在 `CategoryTheory.RightInternalHom` scope 中表示 owner `H` 的 right internal Hom；末尾 `ᵣ` 避免与 mathlib 左定向 `X ⟶[C] Y` 混淆。

不增加：

- `baseChange F G` 的额外 infix：会隐藏 slice leg 与 projection 方向，并与 `⊡₂` 竞争；
- `slice U` 的符号别名：`slice U`、`Over U` 与 representable presheaf 应保持可区分；
- item-local 的 relative inertia 符号，以及 `Δₚ` 之外的第二套 relative-diagonal 符号：当前复用密度不足以抵消新语法成本。

## 已完成的删除与迁移

1. 删除旧 `Subbicategory`、`BicategoricalTwoCommutativeSquare`、`IsTwoFibreProduct` 以及数字后缀 hom constructor；不保留兼容层。
2. `CategoricalPullback.map (CatCospanTransform.ofIso ...)` 取代 item-local `two_fibre_product_map`。
3. `PseudoCone.facApp` 是通用的组件级投影；`PseudoPullbackCone.fstFac`、`sndFac` 作为其
   两个 walking-cospan 专化保留，因为 transport/lift 下游确实直接消费它们。只有在
   `IsLocallyGroupoid` 下才提供 `facAppIso`、`fstIso`、`sndIso`；这些都是薄投影，不引入第二个
   morphism carrier 或平行 data owner。
4. `BasedCategory.PseudoPullback.Obj/Hom` 改为 private；public construction/observation API 为 `mk`、`homMk`、`baseObj`、`fiberObj`、`fstObj`、`sndObj`、`comparison`、`baseMap`、`fstMap`、`sndMap`、`comm`、`hom_ext`。
5. 删除 `DottedArrowPasting.middleProjection`；统一使用 `DottedArrow.Factorization.projection (outerSquare ...)`。
6. 删除 `LocallyEssentiallySurjectiveOnObjects`：它不属于原始 Definition 4.33.9、Chap04 零使用，并写死非 canonical 的默认 cleavage。
7. 删除多层 `toBasedFunctorIso` alias；低层统一使用 `(toBased.mapFunctor X Y).mapIso e`，只保留确有下游价值的 total-functor iso。
8. owner projection 不再依赖 reducible full-subcategory 的 field notation；必要处显式使用 `FiberedCategoryOver.Groupoids/Setoids` 的 owner projection。
9. 删除 Groupoids、Sets、Setoids 三套平行的 `twoFibreProduct/fst/snd/map/swap/comparisonIso`；统一迁移到 `CategoryTheory.TwoFibreProduct`，三者只实现各自的 explicit pseudo-pullback closure theorem。
10. `Remark_4_41_3` 中 `TwoYoneda.splitToOriginal` 的对象、态射与 underlying-functor assembly（包括 `splitToOriginalObj`、`splitToOriginalMap`、`splitToOriginalUnderlying` 及相应 law helper）均为 private；这一 comparison 的公开面只有最终 `splitToOriginal` 与 `[simp] splitToOriginal_obj`、`splitToOriginal_map`。其中 map 的 slice identity transport 复用中性的 `Over.mapIdentityToIdentity`，其 identity/composition API 位于 `Comma/Over/Map`，不再在 TwoYoneda 内重复手写 `Over.homMk` triangle。
11. split cleavage 已迁移到 intrinsic owner `Functor.SplitCleavage`；`Functor.Cleavage.IsSplit` 只把 lift-level identity/composition 作为 primitive data，`map_id`、`map_comp` 降为派生 theorem。
12. `Inertia C` 统一拥有自同构对象与 intertwiner category；`RelativeInertia F` 通过 structure extension 和 induced category 只增加 `F.mapAut = 1` 的 kernel 条件，不再复制相对版本的 hom carrier 或 category laws。两层均公开 `homMk`、`hom`、`hom.naturality`、`hom_ext`、`hom_id`、`hom_comp`；`forget`、`identitySection`、`map` 在一般层构造，相对层只补 kernel-preservation 数据。
13. `Example_4_37_1` 的 co-Grothendieck realization 已收敛为 public `mapBased`、`mapOver`、`map₂App`、`map₂Based`、`map₂Over`、两个 hom functor 与 `realization`；只有 prelax/core 和 strict/coherence assembly 保持 private。新增 `[simp] realization.{obj,map,map₂}` 作为 canonical computation API。
14. `Lemma_4_39_6` 以 `Bicategory.HomotopyCategory` 表示 homwise connected components (`π₀`)；raw `CategoryStruct` 与 unit/associativity laws private。通用 composition stability 独立位于 `Bicategory/Zigzag`，公开面按 `Category/Equivalence/Quotient/Map/Universal` 分层：`mkHom` 表示代表元，计算与消去 API 位于 `mkHom.{eq_iff_zigzag,eq_of_zigzag,eq_of_hom,id,comp,surjective,induction}`；`quotient` 给出 locally discrete projection，`lift` 统一 pseudofunctor 到 locally discrete target 的下降，`map` 给出 homotopy category 的 functoriality，`functorEquiv` 表达 object-level factorization equivalence；setoid components 随后复用这一 owner。
15. `Definition_4_31_2/Comma.lean` 的 raw comma identity/composition、hom-category、whiskering、associator/unitor 与 coherence laws 已全部放入 private core；public constructor/facade 保留 `hom₂Mk`、`isoMk`、bicategory instance、`fst`、`snd`、`comparison`、`lift`。公开 `[simp]` API 覆盖 identity/composition、vertical composition、左右 whiskering、unitor 与 associator 的两个 endpoint；`id_cell` 公开且可 simp，完整七段 pasting `comp_cell` 有意不标 simp。四个重复的 `fstMap₂_*` / `sndMap₂_*` wrapper 已删除。
16. `Lemma_4_44_2` 的 `DottedArrow` category identity/composition 与 postcomposition object/map assembly 已 private。公开面为 category instance、`id_hom`、`comp_hom`、`Bicategory.PseudoPullbackCone.postcompose`、`postcomposeFunctor`、`postcomposeFunctor_obj_arrow`、`postcomposeFunctor_map_hom` 及 `postcomposeFunctor_isEquivalence`。
17. `Lemma_4_44_3` 已完成 mapping-path/dotted-arrow factorization API 收敛：`inclusion`、`factorRightFunctor`、`pasteFunctor`、`fiberComparison` 的 object/map/law assembly 全部 private；旧点态 `factorPasteIso` 完全删除，以 public natural isomorphism `factorPasteNatIso` 取代；20 条 public `[simp]` 投影定理形成唯一 computation facade。
18. 双范畴终对象术语已统一为标准 `Bicategory.IsBiterminal`；旧 `IsFinal` 名称和 bridge 全部删除，相关 bilimit/pseudo-pullback 消费者完成迁移。
19. `Lemma_4_36_3` 的主 statement 已恢复原文语义：存在 cleavage 使 reindexing functor 的 identity/composition 等式严格成立；更强的 fully split lift-level 条件不再冒充原文。
20. `Lemma_4_18_1` 直接用 `S.multiplicativeClosure = W` 定义有限生成，删除零信息 `IsGeneratedBy` wrapper；`Lemma_4_18_2` 删除零消费者的 speculative preservation classes，只保留真正的 finite-connected limit/colimit owners。
21. 饱和乘法系统以 `MorphismProperty.HasSaturationAxiom` 表示 MS4；完整的饱和化是
    `MorphismProperty.saturation : ClosureOperator (MorphismProperty C)`。左右分式演算通过
    `saturation.mem_iff_two_sided` 暴露来源表述，闭性直接使用 canonical
    `ClosureOperator.IsClosed` / 等式 `saturation S = S`；旧 `IsSaturated` 与
    `saturatedClosure` 已完全删除，不保留兼容层。
22. `Lemma_4_14_10` 的 Fubini totalization 只公开 total functors、row/point inverse functors、equivalences、limit/colimit transport 与 tagged comparison；raw cocone/cone、unit/counit assembly 全部 private。
23. `BasedCategory.PseudoPullback.map` / `swap` 是 based pseudo-pullback 的统一 functorial API；14 个 raw assembly helper private，公开投影、comparison、`map_id`、`map_comp`、`swap_swap` 与 `[simp]` computation facade。
24. `Lemma_4_40_3/OverMapPullback` 的 32 个 object/map/inverse/unit/counit/triangle helper private；公开面仅为 canonical `equivalence`、`functorFstIso` 与 5 条投影 computation theorem。
25. `Remark_4_43_12` 以 `RightInternalHom` 统一拥有 bifunctor 与 `tensoringRight C ⊣₂ hom`；notation `X ⟶[H]ᵣ Y` 明示 owner。原文的第五个 map 直接使用 canonical `compTranspose`；虽然教材环境是 symmetric，这一中性构造及其 API 精确地只要求 `[BraidedCategory C]`。相同 owner 现直接提供 `id`，`uncurry_id` / `curry_ev`、`uncurry_comp` / `uncurry_tensorLeft`，以及 composition 的左右单位律、结合律和 evaluation/coevaluation naturality；因此下游可以在 Hom object 语言中归一化和组合，而不展开 `ParametrizedAdjunction` 或建立第二套 enriched-category carrier。
26. `Lemma_4_39_5` 的 generic `Functor.isoClassesToObj` 归入中性的
    `Functor.IsomorphismClasses`；setoid-fibered 部分拆为 `AssociatedSets.IsoClasses`、
    `Basic`、`Comparison`。公开 `Functor.fiberIsoClassPresheaf`、`associatedSets`、fiber equivalence、
    `toAssociatedSets` 及其 object/map/fiber quotient computation；raw
    restriction/element/total-functor assembly private，并由任意 cleavage 的
    `Functor.fiberIsoClassPresheaf.map_mk` 明示 choice independence。
27. `Lemma_4_41_1_2` 的纤维化 2-Yoneda evaluation 直接公开
    `FiberedCategoryOver.YonedaSlice.evaluation`、`.equivalence`、
    `BasedCategory.Yoneda.Identity.fiberObj`、`.QuasiInverse` 及 object/map/naturality computation；
    evaluation-to-total 与 constant-projection proof private，旧 flat names 不保留 alias。
28. `Lemma_4_42_6/ProductSlice` 只公开 `toProduct`、`fromProduct`、`equivalence` 与 11 条 projection/computation theorem；17 个 unit/counit/naturality/triangle assembly helper private。
29. `Pseudofunctor.essImage` 现有 canonical strict-image seed `obj_mem_essImage` 和 `IsClosedUnderEquivalences` 实例；通用 `ObjectProperty.prop_of_equivalence` / `prop_iff_of_equivalence` 负责 transport，不再复制专用 wrapper。
30. 38 个同时显式导入 `Mathlib.Tactic.CrossRefAttribute/StacksAttribute` 与 `StacksCheckRecall` 的文件已删除前者；`StacksCheckRecall` 自身 public re-export 两个命令依赖。Chap04 当前 267 个 tagged 文件均保留精确 plain import，重复 tactic import 与 public re-export 均为 0。
31. 删除 `Lemma_4_34_1.lean.orig`、`Lemma_4_40_3/OverMapPullback.lean.orig`、`BasedCategory/PseudoPullback.lean.orig`、`Lemma_4_42_6/DiagonalBaseChange.lean.orig` 四个未跟踪临时备份；Chap04 文本检索不再误命中旧 API。
32. `Lemma_4_38_6` 的 discrete Grothendieck correspondence 只公开 `ofPresheaf`、`fiberObjectPresheaf`、`toPresheaf` 与 source-facing equivalence instances；raw map/restriction/component/law assembly private，obj/map/app facade 与任意 cleavage 的 choice-independence spec 完整。
33. `Lemma_4_42_1` 只公开 `structuredArrow`、`toFiber`、`toFiberIsEquivalence`、`hom_iff`、`equivalence`；raw total object/map/functor-law/constant-projection assembly private，并以 5 条 pseudo-pullback projection theorem 暴露计算行为。
34. `Lemma_4_42_6/Comparison` 保留 `pullbackDown`、`map`/`mapSquare`、`target`/`targetSquare`、`fstIso`/`sndIso`/`iso` 等真正的 square-comparison owner；唯一 raw coherence `legsCompatible` private，补齐 12 条 obj/map projection facade。`DiagonalBaseChange` 迁移为显式直接 imports。
35. `Lemma_4_31_10` 只公开 `forgetMiddleTransform`、`forgetMiddle`、`insertMiddle`、`forgetMiddleEquivalence` 及投影/等价计算 facade；object/map/unit/counit/triangle assembly 全部 private。
36. `Lemma_4_31_8` 的迭代 categorical pullback 结合律以 `associator`、`inverseAssociator`、`associativity` 为唯一 owner；raw object/map/unit/counit/naturality/triangle 全部 private，并补齐嵌套投影与 equivalence computation API。
37. `Lemma_4_32_5` 只公开纤维 pullback 的双向函子、equivalence instance、`fiberEquivalence` 与 10 条对象/态射投影 facade；所有 total/fiber object-map assembly private，显式数据不依赖任意选择。
38. `Lemma_4_31_12` 只公开 diagonal model square、comparison、显式 equivalence、iterated comparison 及 14 条计算 facade；inverse/unit/counit/triangle 的 raw assembly private。
39. `Lemma_4_33_14` 以 `VerticalComma F`、`middle F`、`toSource`、`toTarget`、`inclusion` 为 factorization owner；comma object/map、commutativity、cartesian preservation 与 fully-faithful preimage assembly private，并公开投影、复合、fully faithful 与 adjunction 存在性 API。
40. `Lemma_4_31_13/Basic` 引入 canonical `CategoricalPullback.diagonal` 与 scoped notation `Δₚ`，并以 `postcompose`、`toDiagonal`、`diagonalSquareOver`、`diagonalComparison`、`DiagonalComparison.equivalence` 为唯一公开层；identity-square、显式 inverse/unit/counit/triangle assembly 不再公开，投影由命名 natural isos 暴露。 `#print axioms` 进一步确认 `diagonal`、`postcompose`、`toDiagonal` 无 `sorryAx`；square 与 equivalence 的 `sorryAx` 只来自自然性、相容性和 triangle 的 Prop proof fields。
41. `Lemma_4_31_14` 保留可复用 `leftLegTransform`、`leftLegMap`、`leftLegDiagonalIso`、`leftLegDiagonalSquare`；唯一 coherence assembly private，map/iso/square 共 14 项 facade 明示计算行为。
42. `Lemma_4_31_9` 将 invertible cell 版本 `outerProjectionOfIso` 设为 canonical owner，严格等式版本 `outerProjection` 仅以 `eqToIso` 保留原文；左 comparison assembly private，广义投影 isos 与 5 条 obj/map/iso facade 取代 strict-only wrappers。
43. `Lemma_4_31_7/CategoricalPullbackEquivalences` 将 common-base、leg、swap、left/right-domain change 分成正交的 map/congruence owners；raw object/map/unit/counit/triangle 全部 private，删除 `mkFunctor` 与零使用的 CongrBase/CongrRightDomain 投影包装，只保留真实下游所需的 `CongrLegs.inverseFstBaseIso` 与 `CongrLeftDomain.inverseFstBaseIso`。
44. `Lemma_4_19_8` 的三条 source-local underscore helper 全部移入 private `Implementation` 并改为 camelCase；equalizer descent 删除无关的 `HasSpanCocones` 假设，主 tagged theorem 的语义与签名保持不变，imports 收敛到唯一 public owner。

45. `Definition_4_31_2/Transport` 以 `StrongTrans.postcomp`、`Pseudofunctor.constCompInv`、`mapPseudoCone`、`mapPseudoPullbackCone` 与 `forgetLocallyInduced` 为 transport owners；app/naturality/projection facade 公开，全部 coherence 与 walking-cospan witness 私有。未使用的 `PseudoPullbackHom` import 已删除；唯一 public import 是签名真实暴露的 `PseudoPullback`。
46. `Definition_4_31_2/Comma` 将 `fromPUnit` 的 prelax/coherence assembly 与 terminal point/map 私有化，只保留 pseudofunctor及其计算 facade；`ColaxCostructuredArrow.homMk` / `hom₂Mk` 接受一般 comparison cell，配套 map/fac、dependent hom ext、2-hom ext 与 constructor η-laws。terminal endpoint 的 morphism 数据由 `Discrete.eqToHom (Subsingleton.elim ...)` 显式构造，未由 `sorry` witness 生成。
47. 删除两个未接入 Chap04 import 图的 untracked 平行 owner：`Definition_4_31_2/StrictSlice.lean`（357 行、26 个 `sorry`）与 `Lemma_4_40_3/Coherence.lean`（51 行、2 个 `sorry`）。前者与 Definition 4.32.1 已选择的 `BasedCategory` owner 重复，后者只是 `Over.mapId/mapComp` 的零消费者 lifted wrappers。
48. `Definition_4_31_2/Bilimit` 以一般 modification 为输入建立 generic `PseudoCone.homMk` / `hom₂Mk`，补齐 map/fac、dependent hom ext、2-hom ext 与 constructor η-laws，并将 `IsBilimit` 与 `IsBiterminal` 的等价提升为任意 diagram 的 shape-independent owner。coyoneda、terminal/evaluation、naturality、cone 与 cospan coherence assembly 均已私有化，公开面只保留 pseudolimit/cone/cospan owners 及语义计算 facade；显式 object/map 数据不由 `sorry` 选择。
49. `Definition_4_31_2/PseudoPullback` 将 cospan transform 与 cone 的 walking-cospan case split 全部下沉 private `Implementation`，公开面以 `CospanTransform.mk`、`changeCospan`、三个顶点和两个生成箭头的 projection/simp API 表达；一般锥态射的 `homMk` / `hom₂Mk` 与 map/fac/ext/η API 已直接合并进该 canonical owner，不再错误要求 comparison `Iso`。单声明 `PseudoPullbackHom.lean` 已删除，唯一消费者 `DiagonalBaseChange` 直接使用 canonical `PseudoPullbackCone.lift.hom` 及其 comparison API。
50. `Definition_4_31_2/Comma` 进一步私有化 fst、snd、Colax comparison、lift 与 PseudoComma comparison 五组 raw Prelax/coherence assembly；公开 `fst` / `snd` / `comparison` / `lift` 保持为 canonical owners，并补齐 17 条 obj/map/map₂/mapId/mapComp/app/naturality 语义计算 facade。嵌入 public docstring 的 9 段 proof strategy 已移到声明后普通注释。
51. `Definition_4_31_2/Pseudofunctor` 将 const、constMap、constDiagram、op 与 Cat.asSmall 五组 raw Prelax/comparison/coherence owners 私有化；公开保留 `const`、`constMap`、`constDiagram`、`op`，并将 universe-resizing API 分层为 `Cat.asSmall.{map₂,mapFunctor,pseudofunctor}` 与 `Pseudofunctor.asSmall.{obj,map,map₂,mapFunctor}`；单文件检查通过。
52. `Definition_4_31_2` import 图按真实公开签名重接：`Pseudofunctor` 不再偶然 re-export Comma、Yoneda、terminal、cospan、categorical pullback 或 biterminal API；`Bilimit` 直接拥有这些依赖，其中 Yoneda/terminal 因公开定义体与 inline 可见性要求保持 public；`PseudoPullback` 直接 public import categorical pullback；顶层 item 只 re-export `PseudoPullback`，而整章聚合入口显式 public import 通用 `Transport` owner，避免把 item facade 变成 umbrella，也避免该模块成为未编译的孤儿。
53. `ObjectProperty.FullSubbicategory.lift` 统一拥有严格 pseudofunctor 取值于对象性质的 factorization；`ιOfLE` 已由它派生，不再维护一套专用 object/map/map₂ assembly。
54. `LocallyInducedBicategory.lift` 统一拥有严格 pseudofunctor 取值于局部态射性质的 factorization；`ιOfLE` 及 `FiberedCategoryOver.Groupoids.toFibered` 已迁移到该 owner。旧 `liftFullSubbicategory` 已从 Chap04 完全删除，没有 compatibility alias。
55. `ObjectProperty.equivalenceClosure` 是对象性质按双范畴等价闭包的 canonical owner；`Pseudofunctor.essImage` 由 strict image 的该闭包刻画，并提供闭包固定点、最小性与 equivalence transport API。相关直接消费者均显式导入 owner 文件。
56. `Definition_4_29_2` 以 `Functor.IsEmbedding` / `StrictPseudofunctor.IsEmbedding` 表示一般 equality-level 子范畴嵌入，并提供 `_iff` 展开；`FullSubbicategory` 与 `LocallyInducedBicategory` 只承担保留全部局部 `2`-态射的特殊构造，不再被误称为一般子双范畴的唯一 owner。
57. `Definition_4_29_4` 直接 recall `Bicategory.Equivalence` 及 `≌`，保留高复用 `symm`、`trans`、`toAdjunction`；组合 unit/counit 仅在 `trans` 内显式组装，不再公开 `transUnitIso` / `transCounitIso`。`ObjectProperty.equivalenceClosure`、`Pseudofunctor.essImage` 与 `IsBiequivalence` 形成 invariant 层，旧长名 `equivalenceClosure_ofObj_eq_essImage` 已删除。
58. `Definition_4_32_1` 的 `BasedCategory.StrictIso` 只存正向严格交换等式，逆向等式由 theorem 导出；`StrictIso.toQuasiInverse` 显式组装 inverse、unit 与 counit，`sorryAx` 只进入 `IsHomLift` 等 Prop proof fields。旧名 `toBicategoricalEquivalence` 已删除，统一为 `toEquivalence`。
59. `Definition_4_33_6` 以 `Functor.Cleavage` 为 intrinsic choice owner；`reindexObj`、`cartesianHom`、`reindexMap`、`reindex` 及 coherence theorem 构成 facade，raw map/law assembly 为 private。对象/函子两种 `f⁎[χ]` 记法均保留，因为当前 parser precedence 不能依靠 functor coercion 统一两者。
60. `Definition_4_33_9` 以 `Bicategory.LocallyInducedBicategory` 表示 fibred categories：对象限制为 fibred projection，1-态射限制为保持 strongly cartesian arrows，2-态射保持 ambient full。删除当时从裸 `FiberedCategoryOver` 暗中选 `Cleavage.ofIsFibered` 后生成的旧 selected-transformation 链；choice-free indexed-category construction 必须显式依赖 `Cleavage.toPseudofunctor`，默认选择的 specialization 现由 `strongTrans` / `strongTrans₂` 明确持有。
61. `Definition_4_35_1` 保留 mathlib-style owner `Functor.IsFibered.InGroupoids`，并以 `iff_isFibered_allStronglyCartesian` 精确桥接原文“fibred 且每个 total morphism strongly cartesian”的表述；不重新建立平行 class。
62. `Definition_4_38_2` 的 strict sets 层以标准名 `Functor.IsDiscreteFibration` 保留 `HomLift` 的 varying-domain data 与严格唯一性；`Definition_4_39_2` 的 invariant setoids 层统一为 `IsFibered.InGroupoids` + `p.Faithful`，并提供 thin fibers / subsingleton automorphisms 的等价 API。`IsDiscreteFibration.toInSetoids` 位于性质 owner 文件，不再由 2-category consumer 偶然拥有。
63. `Definition_4_38_3` 直接以 `BasedCategory.isFiberedInSets.FullSubbicategory` 为唯一 sets owner，而不是嵌套 Groupoids subtype。`toBased` / `toGroupoids` 是同时作用于对象、1-态射、2-态射的结构化 forgetful facades；普通态射继续直接写 `X ⟶ Y` / `F ⟶ G`，不增加 carrier wrapper 或竞争 notation。
64. `Definition_4_29_5` 不建立本地 weak-functor wrapper：普通范畴以 `LocallyDiscrete A` 进入双范畴层，canonical owner 是 `LocallyDiscrete A ⥤ᵖ C`，source comparison cells 分别为 `mapId.inv` 与 `mapComp.hom`。严格 target 下的 ordinary-functor bridge 直接 recall `Functor.toPseudofunctor'`。
65. `Definition_4_39_3` 直接以 `BasedCategory.isFiberedInSetoids.FullSubbicategory` 为唯一 setoids owner；`toGroupoids` / `Sets.toSetoids` 是结构化 forgetful pseudofunctors。局部 groupoidality 与 hom thinness 分别保留为独立实例，后者不能误写成 strict discreteness；普通 1/2-态射不设 carrier alias。
66. `Definition_4_40_1` 将无 typeclass 消费者的单字段 `IsRepresentable` class 改为直接
    `ObjectProperty`。`isRepresentable_iff_exists_equivalence` 精确恢复原文
    `∃ U, Nonempty (X ≌ slice U)`，`isRepresentable_eq_equivalenceClosure` 把它识别为 slice
    family 严格像的等价闭包；saturated fixed owner 使用同样基于 `≌` 的
    `IsRepresentable.Lifted`，仅真正跨 owner 的 transport 使用 `IsRepresentable.OverBase`。
67. `Definition_4_35_6` 保持 `BasedCategory.isFiberedInGroupoids.FullSubbicategory` 为唯一 Groupoids owner；`toFibered` / `toBased` 与对象、态射高频 projections 均有 Chap04 消费者，属于结构化/readable facade。raw `ULift.downFunctor` fibration instance 已 private，两个只服务未来 proof strategy、当前不参与 statement elaboration 的直接 imports 已删除。
68. 全章 `Prop` 型 `abbrev` 复查后只剩 `IsFilteredModuloKernel` 与对偶 `IsCofilteredModuloKernel`：它们命名 Stacks 特有的“经 map kernel quotient 后 filtered/cofiltered”概念，并由三条件 `_iff` 暴露原文，不是 `IsTwoFibreProduct := S.IsBilimit` 一类零信息别名，因此保留。
69. `Definition_4_31_2/Comma` 删除 terminal source 上 item-local 的 `Pseudofunctor.fromPUnit`，直接复用 `Pseudofunctor.const`；通用 `Pseudofunctor.const.{obj,map,map₂,mapId,mapComp}` 计算 API 放回 pseudofunctor owner，避免每个 comma construction 重建同一 coherence。
70. canonical slice projection 的 `IsDiscreteFibration` instance 由示例文件迁移到 `Definition_4_38_2` 的性质 owner；`Definition_4_40_1` 的 slice representability 直接使用 `BasedCategory.ofFunctor (Over.forget U)`，不再局部重建同一个 instance。
71. `Lemma_4_34_1` 新增一般 `Inertia C` owner：对象是 `(X, α : Aut X)`，态射是满足 `α.hom ≫ f = f ≫ β.hom` 的 intertwiner，并提供 `forget`、`identitySection`、`map` 及计算 facade。`RelativeInertia F` 现为该 owner 的 kernel-selected induced category；旧版 2800 余行证明所暴露的重复 category/functor assembly 已压缩为通用基础设施。
72. 全章剩余 17 处 `local instance` / `letI` 已逐项复查：它们分别是 `Shrink`/smallness 的 proof-local universe witness、`IsHomLift`/`IsStronglyCartesian` 的 definitional-equality pin、局部 `IsIso` witness，或 private bicategory assembly 的中间 `CategoryStruct`。可复用的 slice discrete-fibration instance 已提升到 owner；未发现仍在多文件重复构造而应全局注册的 canonical instance。
73. `Lemma_4_34_1` 的物理模块边界已与数学层级对齐：`Inertia.lean` 只依赖一般范畴 endomorphism API，`RelativeInertia.lean` 只增加 kernel-selected induced category，`DiagonalComparison.lean` 才引入 based/fibered 与 pseudo-pullback 基础设施；顶层标签文件缩为 58 行。标签陈述中的 `FiberedCategoryOver` 也由固定 `max uC vC, vC` 泛化为独立 `w, vS`，并通过所有直接消费者。
74. 六组跨条目高频 API 已从源条目主文件抽到对应 item 的语义子模块：`RepresentablePresheaf`、`CatCommSqOver`、`CoGrothendieck`、`DiscreteFibration`、`GroupoidHom`、`PithStrict`。主文件保留教材 recall/标签陈述；下游直接导入实际 owner，不再借 `Example_*` / `Remark_*` 获得间接基础设施。
75. import visibility 已用 Lean 的 public/private 检查逐条验证：公开签名或公开数据构造所需依赖使用 `public import`，标签、未来证明策略与只在 elaboration 中使用的依赖使用普通 `import`。`Lemma_4_38_6` 所需的 discrete-fibration instance 必须公开，`Remark_4_22_5` 的 `Pro.limHomEquiv` 确实在数据体调用前项 `Ind.limHomEquiv`；两处均依据编译诊断保留精确公开边界。`Lemma_4_8_4` 已改为直接导入其陈述使用的 `h[U]` 记号模块。
76. 最终静态基线为 302 个 Lean 文件、267 个带 `@[stacks ...]` 的文件、267/267 个精确 plain `StacksCheckRecall` 导入、0 个 public `StacksCheckRecall`、0 个 `by sorry`；证明负债仍为 1653 个 `:= sorry`，本轮未改写其中任何一个。
77. `Definition_4_31_2/Transport` 已由 `stacks_project/Chap04.lean` 直接 public import；整章入口现在覆盖该通用 owner，顶层 `Definition_4_31_2` 仍保持最小 facade。
78. 六处共七行已实测无效的 `backward.isDefEq.respectTransparency` / `backward.defeqAttrib.useBackward` 开关已删除；零消费者且与通用 `TwoFibreProduct.⊡₂` 重字形的 locally-induced `⊡₂` notation 也已删除。
79. `Definition_4_33_6`、`Definition_4_35_6`、`Definition_4_38_3`、`Definition_4_39_3` 不再文件级关闭 `privateInPublic` 警告；兼容选项只标记进入公开数据闭包的 private helper 及其直接公开消费者。该选项必须同时覆盖 helper 的声明和公开引用点，canonical 但表示层专用的 `ULift.downFunctor` instance 继续保持 private。
80. 教材路径不再拥有本章新增的通用 support：categorical-pullback 等价、adjoint
    factorization、Fubini totalization、fibred-in-sets / discrete Grothendieck correspondence、
    thin groupoid / fibred-in-setoids / fibrewise components 已分别迁移到
    `ReasLib.CategoryTheory` 下的数学 owner；对应 Chap04 文件只保留精确标签 recall。
81. `Remark_4_35_8` 的 explicit pseudo-pullback comparison 已迁移到
    `CategoryTheory.Fibered.PseudoPullback.Comparison`；一般 bicategory diagonal cone 与
    fibred-groupoid diagonal 分别归属
    `CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal` 和
    `CategoryTheory.Fibered.Groupoids.Diagonal`。源标签文件保留原 import 路径和 recall。
82. Lemma 4.42.6 的 square comparison、product-slice diagonal base change 及两个方向现归属
    `CategoryTheory.Fibered.RelativelyRepresentable`。两个方向重命名为 namespace 内的原子 API
    `slices_of_diagonal` / `diagonal_of_slices`，canonical iff 为
    `diagonal_iff`；Chap04 标签文件缩为 recall，旧四个 item-local support 文件及陈旧
    `MEMORY.md` 已删除。
83. `CategoryTheory.Limits.Fubini` 中四处原本直接作为 `Cocone.ext` / `Cone.ext` 参数的
    inline `sorry` 已拆成具名 private theorem；equivalence component 的非 Prop 数据只引用
    这些 Prop owner。新中性模块扫描结果为 0 个 `:= by`、0 个 inline `sorry`、0 个
    `axiom` declaration。
84. 最新依赖基线：`CategoryTheory` 对 `Chap04` 的反向 import 为 0，Chap04 下二级 Lean
    support 文件为 0；`lake lean ReasLib/CategoryTheory.lean` 与
    `lake lean stacks_project/Chap04.lean` 均 exit 0。`#print axioms` 显示 whole-structure
    `sorryAx` 来自尚待证明的 functor law、naturality、cartesi性及 equivalence proof
    fields；载体、对象和映射均为显式定义，没有 whole-definition data placeholder。
85. cleavage API 现按数学依赖拆成四层：`Cleavage.Basic`、显式
    `Cleavage.Pseudofunctor`、universe-polymorphic
    `CartesianBasedFunctor.Reindex.mapIso`，以及默认选择的
    `ChosenCleavage.Pseudofunctor/Morphism`。`fiberPseudofunctor`、
    `strongTrans`、`strongTrans₂` 的 identity/composition/naturality/coherence
    均有原子 statement，下游无需展开 `Cleavage.ofIsFibered`。
86. `Bicategory.StrictCostructuredArrow K X` 作为一般 owner 建于
    `ColaxCostructuredArrow` 与 `LocallyInducedBicategory` 之上；`StrictSlice X` 只是
    `StrictPseudofunctor.id` 的 specialization。对象、1-cell、2-cell 均提供显式 constructor、
    projection、extensionality 与 identity/composition/whiskering normalization，不再依赖
    Chap04 下缺失源码或 orphan `.olean`。
87. adjoint factorization 的第二层 fiber API 已放入
    `CategoryTheory.Fibered.AdjointFactorization.Fiber`：`overTarget F` 明确拥有 target-leg
    fibration，`targetFiber F y`、`fiberLeft/right/comparison`、`fiberSource`、
    `sourcePullback` 与 `fiberSourcePullback` 支持 fiberwise Kan extension、homology 与 sheaf
    应用，不再由每个应用局部重建 `letI : p.IsFibered`。
88. `DottedArrow` owner、postcomposition 与 mapping-path factorization 已分别迁移到
    `CategoryTheory.Bicategory.DottedArrow.Basic/Postcompose/Factorization`。Definition 4.44.1、
    Lemma 4.44.2 与 Lemma 4.44.3 现只保留原标签 recall；中性模块对 Chap04 的反向 import 为
    0，三层均已单文件验证。
89. split fibration 与 split-in-groupoids owner 已迁移到
    `CategoryTheory.Fibered.Split` 和 `CategoryTheory.Fibered.Groupoids.Split`；
    `TwoYoneda.presheaf/splitModel/splitToOriginal` 迁移到
    `CategoryTheory.Fibered.Groupoids.TwoYoneda`。Definition 4.36.2、Definition 4.37.2 与
    Remark 4.41.3 只保留 source-facing recall；Chap08 的直接消费者改为导入中性 owner。
90. 代表性应用验证区分了 API 与旧迁移债务：`Chap08/Definition_8_2_2.lean` 直接使用
    `ChosenCleavage.Pseudofunctor` 后 exit 0；`Lemma_8_4_3` 路径目前先在
    `Lemma_8_4_3_FiberedBase.lean` 的 full-subcategory equality transport 失败，该失败早于
    `reindexMapIso` 调用，属于应用层 definitional-equality 迁移问题，不应通过恢复旧 Chap04
    wrapper 解决。
91. `HasSaturationAxiom` 已从 Definition 4.27.20 迁移到
    `CategoryTheory.MorphismProperty.SaturationAxiom`；`saturation` closure operator、
    localization recognition、two-sided fraction criterion、calculus instances、固定点和最小性
    API 位于独立 `MorphismProperty.Saturation`。Definition 4.27.20 与 Lemma 4.27.21 现只保留
    source-facing recalls，性质层不再依赖教材路径。
92. Remark 4.27.7 与 Remark 4.27.15 的左右分式 Hom-colimit 公式已分别迁移到
    `MorphismProperty.Localization.LeftFractionColimit` 与
    `RightFractionColimit`。denominator category 的 filtered/cofiltered instance、显式
    fraction maps、`ColimitType` 等价、abstract colimit equivalence 及 coprojection 计算公式
    均有细粒度 owner；右分式的 chosen representative 通过 `fractionOfHom_spec` 与
    independence theorem 封装，公开调用不检查 choice witness。
93. `faithful_iff_fiberwise`、`fullyFaithful_iff_fiberwise` 与
    `exists_equivalence_of_fiberwise` 已从 Lemma 4.35.9 的 groupoid source 文件提升到
    `CategoryTheory.Fibered.FiberwiseEquivalence`。三条 theorem 实际只需要一般
    `FiberedCategoryOver`；最后一条直接返回 `∃ e : X ≌ Y, e.hom = F`。groupoid hypothesis
    不再污染 canonical statement；固定 morphism 的 compatibility companion 使用
    `BasedFunctor.IsEquivalence`，同 owner 主 statement 仍返回 actual equivalence；
    原标签文件只保留真正属于 fibred-in-groupoids 条目的 clauses。
94. Definition 4.22.1、Definition 4.22.2 与 Lemma 4.22.3 的 essentially-constant 基础层已迁移到
    `CategoryTheory.Filtered.EssentiallyConstant.Basic/Diagram/Limits`。cone/cocone primitive
    property、filtered/cofiltered diagram property、duality、functoriality、`desc`/`lift`
    及 universal property 被按职责拆开；choice-generated maps 只通过具名 `_fac` / `_uniq`
    specification 使用。
95. Remark 4.22.4、Remark 4.22.5、Example 4.22.6 与 Remark 4.22.7 的通用部分已迁移到
    `CategoryTheory.Ind.EssentiallyConstant` 与
    `CategoryTheory.Pro.Basic/Sequential/HomColimit`。`Pro` 采用 `Ind Cᵒᵖ` 的标准对偶模型；
    Hom equivalence、representability criterion、sequential reindex representatives 与
    Hom-colimit natural-transformation presentation 是相互独立的 leaf APIs，章节文件只承担
    精确标签 recall。
96. 这批中性模块的 statement/API 探针及 `#print axioms` 审计均通过：
    `Pro.lim`、`Pro.homColimit`、`Pro.limInclusionIso` 与右分式 `fractionOfHom` 的非 Prop
    数据不依赖 `sorryAx`；其余 `sorryAx` 只经 inverse law、naturality、universal property
    或 functor-law 等 Prop fields 进入。`CategoryTheory.lean` 与 `Chap04.lean` 均 exit 0，
    中性层反向导入 Chap04 仍为 0。
97. Lemma 4.2.18 的指定对象原像构造已迁移到
    `CategoryTheory.Functor.ObjwiseIsoLift`。mathlib 的 `Functor.inv` 仍是只要求抽象
    equivalence 时的 canonical choice；新中性 owner 专门处理 source 真正额外指定的
    `jObj` 与 `X ≅ F.obj (jObj X)`。`objwiseIsoLift`、comparison iso、唯一性 statement、
    explicit equivalence 与 `IsEquivalence` recognition 分层，并补齐 object、map、component、
    forward/inverse computation API。
98. Remark 4.21.3 的非标签基础设施已迁移到
    `CategoryTheory.Filtered.Antisymmetrization`。carrier、relation、reflector 与 duality
    继续直接复用 mathlib；项目中性层只增加 representative relation spec、nonempty/directed
    instances 与 quotient functor 的 `IsEquivalence` bridge。source facade 的 11 个 clauses
    由 mathlib recall、equivalence 及标准 `Final`/`Initial` transport API 直接表达。
99. Remark 4.21.6 的 walking-idempotent construction 已迁移到
    `CategoryTheory.Limits.WalkingIdempotent`，并从过宽的 `CategoryTheory` namespace
    收敛到 mathlib walking-shape 风格的 `CategoryTheory.Limits`。`Type` 中的 image cocone、
    explicit descent、`IsColimit`、abstract colimit iso 与 injection computation 分开公开；
    regular Bool action 是独立的 concrete counterexample。
100. 本轮三个 neutral leaf 与两个 aggregate 均已轻量验证 exit 0。`#print axioms` 显示
    `WalkingIdempotent.imageDesc` 与 `regularDiagram` 不依赖 `sorryAx`；
    `objwiseIsoLift` 的 `sorryAx` 只来自 functor laws，`imageColimitCocone` 的 `sorryAx`
    只来自 naturality/universal-property fields。中性层反向导入 Chap04、source label 渗漏、
    `by sorry`、`:= by` 与真实 `axiom` 均为 0。
101. Remark 4.27.3 的通用单对象范畴基础设施已迁移到
    `CategoryTheory.MorphismProperty.SingleObj`。`submonoidProperty` 是显式 predicate owner；
    multiplicativity、左右 calculus 与 `OreSet` 的等价、以及 source-facing 的显式左右分母
    条件均为独立 statement。后两者只使用乘法，故从原先的 `Ring` 假设泛化到自然的
    `Monoid` 层，而 source facade 仍在原 ring context 中精确 recall。
102. ring hom 的加性函子 bridge 与 Ore localization 泛性质分别放入
    `CategoryTheory.Preadditive.SingleObj` 和
    `CategoryTheory.MorphismProperty.Localization.OreLocalization`。后者直接给 mathlib
    `numeratorHom.toFunctor` 注册 `Functor.IsLocalization`，并复用
    `Localization.equivalenceFromModel`；没有为 localization functor、目标范畴或等价建立
    平行 alias。Remark 4.27.3 现为 86 行、六个精确标签 clauses 的 source facade。
103. 三个新增 neutral leaf、`CategoryTheory.lean` 与 `Chap04.lean` 均轻量验证 exit 0。
    `#print axioms` 显示 `SingleObj.submonoidProperty` 不依赖任何公理；
    `RingHom.toAdditiveFunctor` 与 `oreLocalizationFunctor_isLocalization` 的 `sorryAx` 只来自
    加性证明和 localization 泛性质等 Prop 字段。中性层反向导入 Chap04、source label
    渗漏、`by sorry`、`:= by` 与真实 `axiom` 均为 0。
104. Lemma 4.35.16 的 identity-pseudo-pullback graph 已迁移到
    `CategoryTheory.Fibered.PseudoPullback.Graph`。`graph` 的 object/map payload 仍由显式
    `mk` / `homMk` 构造；新增 base/fst/snd/comparison 的四条对象读出、base/fst/snd 的三条
    态射读出，以及 `graph.fst` / `graph.snd` 两条整体归一化 API。下游不再需要展开 graph
    implementation 或依赖 private carrier 的 definitional equality。
105. `sndIdentityInGroupoids` 迁移到已有性质层
    `CategoryTheory.Fibered.Groupoids.PseudoPullback`。一般 graph 的定义与 equivalence 完全
    不要求 fibred/groupoid 假设；只有 identity-pseudo-pullback 的第二投影保持 groupoid
    fibration 属于该性质模块。Lemma 4.35.16 因而由 212 行收敛为 60 行、四个连续编号的
    source-faithful clauses。
106. `PseudoPullback.Graph`、更新后的 `Groupoids.PseudoPullback`、Lemma 4.35.16 与两个
    aggregate 均轻量验证 exit 0。公开 API 探针确认九条 computation/normalization theorem
    可直接调用；`#print axioms` 中 graph、其 equivalence instance 与 groupoid closure 的
    `sorryAx` 只经 proof-valued fields 进入，显式 object/map payload 未由 choice 或
    whole-definition `sorry` 提供。中性层反向导入 Chap04、source label 渗漏、旧
    `graph_comp_snd` / `sndIdInGroupoids` 残留与禁用 proof 形态均为 0。
107. identity fibration 的事实已从 groupoid specialization 上提到
    `CategoryTheory.Fibered.Criteria`：`Functor.IsStronglyCartesian.id` 与
    `Functor.IsFibered.id` 现在可被所有 fibred-category constructions 复用。
    `FiberedCategoryOver.toBase` 及其 cartesian-preservation theorem 由
    `Fibered.CategoryOver` 拥有，不再由编号条目临时重建 base object。
108. 4.34 的 assumption-free over-base owner 已迁移到
    `CategoryTheory.Fibered.Inertia.Based`；projection fibredness 与
    `FiberedCategoryOver` packaging 独立位于 `Fibered.Inertia.Projection`，因此仅使用
    based inertia 的下游不再传递导入 diagonal pseudo-pullback。
    `projectionIsFiberedOfCartesian` 接受异质 universe 的任意 cartesian based functor；
    self-projection、`FiberedCategoryOver.relativeInertia`、`BasedCategory.relativeInertia`
    / `inertia` 与两种 forget map 分开公开。absolute projection 的 instance 只要求自然条件
    `[X.p.IsFibered]`，无需先重包成 fibred owner；同时提供
    `FiberedCategoryOver.inertia` 及 relative/absolute 两条 `toBasedCategory` bridge。
    relative inertia 的 carrier universe 显式为 `max uX vX`，避免把 automorphism 的 hom
    universe 隐藏在偶然的默认 universe 推断中。
109. identity section、relative-to-absolute comparison、invertible square 上的 relative
    map、absolute map 及其 naturality 已迁移到 `Fibered.Inertia.Functoriality`。
    identity section 和 comparison 只要求任意 `BasedFunctor`；relative map 的四个 based
    categories 可各自处于独立 object/hom universes。每个 public data owner 均有对应的
    `toFunctor` 或 underlying-iso computation theorem；另有 map 与 forget/neutral section
    的四条自然归一化，以及 absolute `map_id` / `map_comp`。
110. `RelativeInertia.toInertia.naturalityIso` 不再以 `obj_eq := sorry` 经 `eqToIso` 生成实际箭头。
    正反 component 现由 `RelativeInertia.homMk S₂.p (𝟙 _)` 显式定义，并各自公开 underlying
    hom normalization；`sorryAx` 只附着于 intertwining、naturality、inverse laws 与
    base-verticality等 Prop 字段。对象 equality 仍作为可选 bridge 保留，但不参与 data owner。
111. relative-inertia 的 pseudo-pullback square 与 bilimit theorem 已迁移到
    `Fibered.Inertia.Square` 的一般 `BasedCategory` 层。cone apex、两条 projection 与
    comparison cell 均有 `[simp]` normalization；fibredness 不污染 universal property。
    `Lemma_4_34_1`、四个 `4_34_2_*` 文件及 `Lemma_4_34_3` 现共 207 行，只保存原标签、
    source-faithful specialization 与 canonical declaration checks，不再拥有平行实现。
112. `Basic`、`Projection`、`Functoriality`、`Square`、六个标签 facade、
    `Definition_4_34_2`、
    `CategoryTheory.lean` 与 `Chap04.lean` 均轻量验证 exit 0。公开 API 探针确认
    `obj`/`p`/`toFunctor`、naturality component 与 square projection normalization 均可从
    中性入口调用；`#print axioms` 后逐字段复核确认所有非 Prop carrier、functor、underlying
    arrow 与 cone leg 均显式定义。Chap08/Chap21 的整链消费者检查仍先被既有的
    `fiberPseudofunctor` 缺失、Topoi equality mismatch、历史 localization 名称及错误 instance
    等无关失败阻断，未观察到 4.34 API 名称或类型失败。
113. inertia 的 cartesian 性质层已迁移到
    `CategoryTheory.Fibered.Inertia.Cartesian`。raw `RelativeInertia` 层分别公开
    hom-lift detection、underlying arrow 到 inertia arrow 的 strong-cartesian lifting、
    self-inertia 上的 reflection/iff，以及 automorphism 正反箭头的 verticality；
    reflection 精确保留 `[p.IsFibered]`，没有把单向结论误泛化为无条件等价。based 层再给
    forget、identity section 与 map 的 preservation API，bundled `FiberedCategoryOver`
    层给显式 `map`、object/aut/hom computation、`map_id`、`map_comp` 及 forget/section
    naturality。
114. bundled inertia 的 universe 边界已显式建模：`inertia X` 的 total object universe 是
    `max w vS`，因此一般 `map` 可在两端同步升 universe，而 `forget : inertia X ⟶ X` 与
    `identitySection : X ⟶ inertia X` 只在 total universe 已满足 `max w vS` 的稳定截面公开。
    任意 universe 的数学内容仍由异质 `BasedCategory` 层完整提供；没有用不真实的 universe
    equality、平行 owner 或 choice wrapper 掩盖该限制。
115. inertia 的性质闭包分别位于 `Fibered.Inertia.Groupoids` 与
    `Fibered.Inertia.Setoids`：projection 的 groupoid/setoid instances、faithfulness，以及
    `forget` 为 equivalence 当且仅当原 projection fibred in setoids 的 recognition theorem
    均在中性层。`Lemma_4_35_12` 与 `Lemma_4_39_7` 已压缩为精确标签 recall，不再重证
    cartesian universal property。
116. 另外三组编号 owner 已下沉：
    `Fibered.StronglyCartesianSubcategory` 拥有 wide subcategory、projection、lift detection
    与 groupoid-fibration instance；`Bicategory.Equivalence` 拥有 equivalence 的左右
    whiskering 与合成 equivalence；`Fibered.Setoids.Components.PseudoPullback` 拥有
    components presheaf 将 bicategorical pseudo-pullback 送到 `IsPullback` 的 theorem。
    对应 4.35.3、4.35.11、4.39.8 facade 只保留 source specialization 或 canonical recall。
117. `Fibered.PseudoPullback.FstFiber` 现在以 mathlib `StructuredArrow` 为 canonical carrier，
    显式构造 `toFiber` 的 object/map payload，并公开 fst/snd/comparison 与两条 map
    computation、equivalence recognition、`hom_iff` 和 derived equivalence。4.42.1 从整套
    实现收敛为两个标签 checks；中性文件不再包含章节编号或 source-migration 叙述。
118. groupoid 与 closure infra 也已拆到自然层级：
    `InGroupoids` 增加 fibred + groupoid fibres 的 iff 和 strong-cartesian criterion，
    `InGroupoids.Pseudofunctor` 只声明已有 cleavage pseudofunctor 为 groupoid-valued，
    `Groupoids.FiberwiseEquivalence` 提供 faithful/fully-faithful/equivalence 的 fibrewise
    criteria；`Fibered.Slice` 负责沿 `Over.forget` 反射 fibred/groupoid 结构；
    `Sets.PseudoPullback` 与 `Setoids.PseudoPullback` 负责各自的 pseudo-pullback closure。
    4.33.11、4.35.2、4.35.9、4.35.13、4.38.4、4.39.4 均已成为细粒度 facade。
119. 本轮新增/迁移的 neutral leaf、十二个 Chap04 facade、`CategoryTheory.lean` 与
    `Chap04.lean` 均轻量验证 exit 0；反向导入 Chap04、真实 `axiom`、`by sorry`、`:= by`
    与 diff whitespace 错误均为 0。`#print axioms` 对 bundled inertia map/forget/section
    与 `FstFiber.toFiber` 均只报告 `propext`、`Classical.choice`、`Quot.sound` 及
    statement-stage `sorryAx`；源码逐字段复核确认 carrier、object map、morphism map 与
    underlying functor 显式，`sorryAx` 只经 cartesian preservation、functor law、naturality
    和 equivalence 等 Prop 字段进入。该检查点已确认 object/1-morphism 层应用充分；
    当时记录的 inertia 2-cell/pseudofunctor 缺口已在第 130–133 项解决。
120. categorical-pullback fiber API 已按 choice 边界拆为
    `CategoricalPullback.Cleavage/Fiber/Reindex/IndexedFunctor` 四层。显式 `p.Cleavage`
    决定 concrete reindex object、cartesian arrow、fiber functor 与 comparison iso；
    `p.IsFibered` specialization 只调用 `Cleavage.ofIsFibered`。application-facing
    `canonicalLeftProjectionFiberIndexedFunctor` 的 source 精确为
    `fiberPseudofunctor (π₁ u p)`，因此下游无需把 independently selected source cleavage
    手工改写成 induced cleavage。
121. `Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor` 是此次抽象的真正 root owner。
    它允许 source/target fibers 处于不同 universes，避免为了使用同一 bicategory 内的
    `StrongTrans` 而错误 resize；同时公开 `mapHom`、`mapHomEquiv`、identity/composition
    coherence 的正反方向、indexed-functor composition 及 fiberwise-equivalence instance。
    `CartesianBasedFunctor.Indexed.explicit.functor` 与
    `Functor.Cleavage.Indexed.comparison` 只把一般 cartesian functor 和 choice-independence
    接入该 owner。
122. canonical pullback restriction comparison 现具有两种并列的正式读出：fiber 层的
    hom/inv naturality、identity、composition 与 conjugation equations；total 层的
    `canonicalLeftProjectionReindexSourceCartesianHom` /
    `canonicalLeftProjectionReindexTargetCartesianHom` 及 `_hom_fac` / `_inv_fac`。
    后者把“两个 cartesian composites 相同”表达为具名 spec，而不是要求应用重做
    `IsCartesian.ext`、安装一串局部 `IsIso` 并展开 pullback morphism carrier。
123. descent 层进一步一般化到任意 fiberwise-equivalence indexed functor：
    `mapHom_pullHom` 处理不同两端的 restriction legs，
    `presheafHomAppEquiv` / `presheafHomIso` 封装 fully faithful hom equivalence、
    naturality conjugation 和必要的 `ULift`，`isPrestack_of_isSheaf_comp` /
    `isPrestack_of_isPrestack` 封装 sheaf 与 prestack transport。categorical-pullback
    模块中的同名长入口均为薄 specialization，不是第二套数据 owner。
124. 对 `Chap08/Lemma_8_12_2` 的只读 consumer audit 显示，旧
    `TargetFiberEquivalence`、`TargetRestriction`、`TargetPrimeSquares`、
    `PullHomConjugationPair` 与 `HomPresheafPrestack` 分别含约
    690、299、741、1004、160 行，其中高频数学内容现分别由 fiber equivalence、
    canonical restriction coherence、generic `mapHom_pullHom` 和
    `presheafHomIso`/prestack transport 拥有。本轮按用户要求没有迁移或编译这些下游文件；
    该行数只衡量未来可删除的重复 assembly，不声称机械替换已经完成。
125. 整份 descent data 的 transport 已抽象到
    `Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.mapDescentData`，其 base functor
    精确限制为 `𝟭 C`。这不是人为欠 general：任意 `u : C ⥤ D` 只控制 `u` 像中的
    restrictions，而 target `DescentData` 对 `D` 中所有 test objects/arrows 量化，因此一般
    base-change 不能无附加 density/finality 假设地映射完整 descent datum。跨 base 的正确
    中性接口仍是 `presheafHomIso` 与 prestack transport。
126. `mapDescentData` 的非 Prop payload 全部显式：component object 使用 `H.app`，
    overlap morphism 使用 `H.mapHom`，descent morphism逐 component 映射。pullback、
    self、cocycle、morphism commutativity 与 functor laws 分拆为命名 Prop statements；
    `mapDescentDataHomEquiv` 及其 inverse component/id/comp API 封装 fully faithful
    取回，fiberwise equivalence 自动产生 `Functor.IsEquivalence`。应用不再需要用
    record literal 重建整套 descent category functor。
127. canonical descent 与 transport 由 `toDescentDataCompMapDescentDataIso` 比较，
    indexing family 的 pullback 与 transport 由 `pullFunctorCompMapDescentDataIso` 比较；
    两者均公开 hom/inv component。新增
    `toDescentDataPullFunctorMapDescentData_hom_app` / `_inv_app` 进一步声明这两个比较与
    mathlib `toDescentDataCompPullFunctorIso`、`H.naturality p` 组成同一 coherent square，
    从而下游无需再次展开 `mapComp'`、逐 cover leg 消去 reindexing comparison。
128. cartesian/fibred application boundary 分为三层：
    `CartesianBasedFunctor.descentDataFunctor F χ₁ χ₂` 是 explicit-cleavage owner，
    `chosenDescentDataFunctor` 只做 selected-choice specialization，
    `FiberedCategoryOver.descentDataFunctor` 是最短 bundled 入口。三层均有
    object/overlap/map computation、canonical-descent comparison、family-pullback
    comparison 与双向 component 读出；最短入口另有 comparison-square coherence 和
    prestack/stack 的 presieve/global 四个 iff。`FiberedCategoryOver.Indexed.functor`
    也补齐 naturality hom/inv 读出，并统一以直接 `reindexMapIso F` 表述。
129. continuity 链已补 `Functor.IsContinuous.overPost`、generic
    `IndexedFunctor.isPrestack_of_isContinuous` 与 categorical-pullback specialization，
    常见调用只需 ambient `[u.IsContinuous J K]`，不再逐 `U` 证明 slice continuity。
    本轮只读检查了 Chap08 的重复形状，没有编辑或编译任何下游；所有新增/修改的中性 leaf
    均单文件轻量验证 exit 0。
130. ordinary inertia 的 `2`-cell action 已下沉到新的
    `CategoryTheory.Inertia.Functoriality`：`mapNatTrans.component` 显式以
    `η.app X.obj` 构造 intertwiner，`mapNatTrans`、`homFunctor` 与 `mapNatIso`
    分别提供 componentwise、hom-category 与 invertible `2`-cell 入口。identity、vertical
    composition、左右 whiskering、forget 与 identity section 的 `2`-naturality，以及
    object/arrow/component readout 均为命名 theorem；调用者不必展开 `Inertia.Hom`。
131. absolute inertia 已在 ordinary `Cat`、固定 base 的 `BasedCategory C` 和
    `FiberedCategoryOver C` 三层分别打包为 `StrictPseudofunctor`。三者的 target object
    universe 分别为 `max u v`、`max u₁ v₁` 与 `max w vS`，没有把“universe 稳定”当成
    隐式假设。based/fibred `map₂` 的 component 继续复用原 natural transformation 在
    underlying total object 上的箭头；fibred 层只额外验证该 `2`-cell 属于 locally-induced
    hom category。
132. `BasedCategory.inertia X` 的公开计算语义已纠正为
    `RelativeInertia X.p`，即 `X` 中投影到 base identity 的 vertical automorphisms，而不是
    全部 `Inertia X.obj`。`inertia_obj` 与 bundled `inertia_total` 现在明确暴露这一 canonical
    owner，避免下游把 absolute-over-base inertia 误当成忘掉 base 的 ordinary inertia。
    forget、identity section、map、map₂、hom functor、iso 与 pseudofunctor 由同一 owner
    逐层 lifting，不存在第二套 carrier。
133. inertia 全链的 data audit 已覆盖 ordinary `mapNatTrans` / `homFunctor`、
    based/fibred `map₂` / `mapFunctor`、各层 `pseudofunctor`，以及 relative comparison 与
    square。所有 probe 均只报告
    `propext`、`Classical.choice`、`Quot.sound` 和 statement-stage `sorryAx`；源码逐字段
    确认 object、map、natural-transformation component、based/fibred lift 与 pseudofunctor
    action 均显式，`sorryAx` 只来自 interchange、naturality、functor law、cartesian
    preservation 与 coherence 等 Prop 字段。对 Chap04 全部中性 owner 的再次扫描未发现
    新的 blocking infra 缺口；剩余项是证明债务或既有下游迁移，而非需要恢复章节 wrapper。
134. 整章聚合回归使 4.35.7、4.38.4、4.39.4 显式指向
    `CategoryTheory.TwoFibreProduct`；这保留了 groupoids/sets/setoids 的 canonical
    full-subcategory owner。fibred categories 的不同 hom restriction 则直接使用
    `LocallyInducedTwoFibreProduct` 及其 canonical closure instances，不保留平行的
    `FiberedCategoryOver.TwoFibreProduct` facade 或为消除名称冲突新增 alias。三个 leaf 与
    `Chap04.lean` 聚合入口均恢复 exit 0。
135. based inertia 的局部 `2`-cell 层已进一步解除不必要的 universe 同一化：
    `map₂.component`、`map₂`、`mapFunctor`、`mapIso` 与左右 whiskering theorem
    现在允许 source、target（以及 whiskering 的第三个 based category）各自处于独立
    object/hom universes。只有真正作为一个 bicategory morphism 的
    `BasedCategory.Inertia.pseudofunctor` 固定 source owner；这样既保留严格
    pseudofunctor packaging，又不牺牲 heterogeneous `BasedFunctor` API 原有的一般性。
136. bicategorical cospan 的 `2`-cell 层已补回 canonical `StrongTrans` owner：
    `CospanTransform.Hom.mk` 从 left/right/base 三个 component 与两条生成自然性方程
    构造 modification，`left_naturality` / `right_naturality` 从任意 modification
    取回两条生成方程，三分量 `ext` 避免再次枚举 walking-cospan 顶点。
    `Hom.map` 逐 component 使用 `P.map₂`，`mapFunctor` 则把固定 source/target cospan 间的
    transformation category 映到像 cospan 间。`Hom.id` / `Hom.comp`、对应 component
    simp 和 `mapIso` 只是对 mathlib modification category 的薄桥，不建立平行
    `2`-cell structure。
137. explicit `BasedCategory.PseudoPullback` 已完整作用于 cospan modification。
    `map₂.component` 的 base component 显式为 identity，fst/snd component 显式为原 modification
    的 left/right component；`map₂`、`map.homFunctor`、`map.iso`
    及 `map₂.{base,fst,snd,id,comp}` 计算定理均由同一 owner 给出。
    `map₂.{fstCommutes,sndCommutes}` 进一步表达 projection comparison iso 的
    `2`-naturality，应用不再手工拼接 modification 的两条生成方程。
138. locally-induced 与 property-selected full-subbicategory 两层只对上一条 explicit
    `BasedCategory.PseudoPullback.map₂` 做性质 lift：前者附加 strongly-cartesian preservation，后者使用
    `InducedBicategory.mkHom₂`。两层均公开 `Forget.{CospanTransform,CospanModification}`、
    `map₂`、`map.homFunctor`、`map.iso`、`map.fstIso/sndIso` 与
    `map₂.{fstCommutes,sndCommutes}`；Groupoids/Sets/Setoids 不需要各自复制一套
    `2`-cell API。
139. 本轮 data audit 对 generic `Hom.mk` / `Hom.map` / `mapFunctor`、explicit based
    `map₂` / `map.homFunctor` 以及两个 property lift 的 direct owners 执行了
    `#print axioms`。结果均为 `propext`、`Classical.choice`、`Quot.sound`、
    statement-stage `sorryAx`；逐字段检查确认 vertex/component/functor action 显式，
    `sorryAx` 只经 modification naturality、verticality、functor law 与 projection
    coherence 等 Prop 字段进入。两个 Chap04 facade 仅增加 canonical `#check`，没有恢复
    chapter-local wrapper。
140. 高频 equivalence API 已统一为“owner + forward/inverse + unit/counit readout”：
    categorical-pullback left projection、diagonal comparison、ordinary/groupoid
    `2`-Yoneda evaluation、split-to-original 与 representable-elements-over-base 均可从
    命名 owner 直接读取所选数据，不再要求下游展开 `asEquivalence` 或重复投影嵌套结构。
141. `Functor.MappingPath.inclusion` 不再只有 proposition-level
    `IsEquivalence`。其中逆函子数学上规范地等于 `π₂ (𝟭 D) F`，故基础层现显式拥有
    `inclusionUnitIso`、`inclusionCounitIso`、`inclusionEquivalence` 及 object/morphism
    component API；`inclusionIsEquivalence` 注册为实例。这里没有从 essential
    surjectivity 选择逆对象。
142. identity-pseudo-pullback graph 与 swap 的 equivalence owner 已下沉到
    `BasedCategory.PseudoPullback`。graph 保留真实 universe 分层：任意 universe 使用
    `graph.quasiInverse`，只有总范畴 universe 已稳定为 `max w (max u v)` 时提供
    `graph.equivalence`；swap 在基础层提供 reverse swap、unit/counit 与实例。
    `TwoFibreProduct` 和 `LocallyInducedTwoFibreProduct` 现只 lift 这些基础 owners，
    并补齐 swap 的四个 ambient cell readout。
143. 本轮重新区分了 explicit-data 与 choice-data。mapping-path、graph、swap 的 inverse
    都是数学上指定的，因此 owner 下沉；Yoneda evaluation、representable-elements 的
    inverse 当前来自命名 `IsEquivalence.asEquivalence` 边界，故只把选择封装并提供
    readout，不宣称其计算性。bilimit comparison、dotted-arrow postcomposition 等从泛性质
    得到的逆仍保持 property-first API，没有机械制造虚假的 canonical inverse。
144. 新增 data owners 的 `#print axioms` 均报告
    `propext`、`Classical.choice`、`Quot.sound` 与 statement-stage `sorryAx`。逐字段审计确认
    mapping-path 的 inverse/object/map、pseudo-pullback graph/swap 的 inverse 与 comparison
    components 均显式；`sorryAx` 只经 functor law、naturality、commutativity、triangle 与
    induced-property proof fields 进入。所有本轮相关 leaf 与中性聚合入口
    `ReasLib/CategoryTheory.lean` 均以 `lake lean <file>` exit 0；最小 leaf import 的
    consumer probe 也可直接解析新增 owner 与四类 readout。
145. `ColaxCostructuredArrow.postcompose` 的固定 diagram pseudofunctor `K` 已改为
    显式 owner 参数，即 `postcompose K f`。`f : X ⟶ Y` 本身不能唯一决定两端
    costructured-arrow bicategory，故由调用点反复强塞 `(K := K)` 是错误的 API 推断边界；
    显式 owner 既消除了 private helper 的参数补丁，也与相邻 target-hom pseudofunctor 的
    调用形状一致。
146. `PseudoCone` 的 postcomposition 已从 pointwise modification map 扩展为完整中性
    opposite-hom action：`postcomposeModificationPseudofunctor E F` 的源为
    `LocallyDiscrete ((Pseudofunctor.StrongTrans E F)ᵒᵖ)`，并公开 strong-transformation
    组件、naturality、identity/composition comparison 及 object/component/apex-cell
    computation API。固定 pseudocone 的 `postcomposeTransformationFunctor` 保留为该
    一般构造的易用 slice，而不是平行的独立基础设施。
147. `Bicategory.Equivalence`、`Comma.Basic`、`Comma.Projection` 与
    `Pseudofunctor.Naturality.Evaluation` 已按 data/basic/computation 或
    endpoint/comparison/lift 职责拆为直接可导入的中性叶模块；旧根文件只保留兼容聚合。
    这使下游可以只依赖所需计算层，且完整 owner 与其计算定理位于相邻、可预测的路径。
148. `InducedBicategory` 的一般 equivalence/lift API 与
    `ObjectProperty.FullSubbicategory` 的对象性质 facade 已分离；后者不再承担一般
    induced-bicategory 的语义。`FullSubbicategory` 进一步按 basic、equivalence、lift
    与 computation/local-property 层组织，`ι`、`lift`、`ιOfLE` 的 object/map/map₂/
    comparison readout 均有直接 owner，旧根入口只作兼容聚合。
149. `LocallyInducedBicategory` 现把 ambient coherence、`ι`/`lift`/`ιOfLE` 的计算、
    local-full/local-faithful 与 forgetful factorization 分到独立叶模块。下游可直接取
    map/map₂、identity/composition comparison、forget 的 map₂Iso 和 lift/factorization
    等式，而无需展开 induced hom carrier 或重建局部 fully-faithful instance。
150. `Pseudofunctor.Naturality.Precomposition` 与 `Postcomposition` 已采用镜像目录：
    strong transformation、modification、hom、pseudofunctor basic 和 action/comparison/
    hom computations 分层。严格的 precomposition comparison 以 identity formula
    暴露；非严格 postcomposition 则逐点公开固定 pseudofunctor 的 mapId/mapComp
    component，避免把两者错误地伪装为同一计算行为。
151. `PointwiseAdjunction` 与 `PointwiseEquivalence` 分成 basic、component/action、
    inverse、assembled equivalence 等中性叶模块，并补齐 mate、inverse naturality、
    unit/counit 的逐点 readout。`MapAdjunctions`、cospan equivalence 和 pseudocone
    transport 均已改为直接 import 所需叶模块；顶层 `Naturality` 只保留便利聚合。
152. 对 `Naturality` 的反向 import 审计已将 bilimit lift、pseudopullback bilimit、
    pseudocone transport 与 bundled cospan projection 收窄到 `StrongTrans`、
    postcomposition-constant、evaluation 或 precomposition 的精确 owner；一个无用依赖
    被删除。Bicategory 内宽 `Naturality` 入口现仅由 `Naturality.lean` 与
    `Limits/Transport.lean` 两个兼容聚合模块保留，普通 API 文件不再以传递导入掩盖依赖。
153. `Pseudofunctor.mapAdjunctions` 已改为 `mapAdjunctions B D`。这里 `B`、`D` 原先只出现
    在返回类型，不能由 source term 推断；将它们作为位置显式环境参数后，所有 object/map/
    map₂、identity/composition comparison readout 都以同一 owner 形状出现。该规则与
    `postcompose K f`、evaluation 的 `D`、pre/postcomposition 的 `K` 及 constant
    construction 的 `J` 一致，避免 public API 依赖结果类型反推或调用点的命名参数补丁。
154. `Sites/Descent/HomPresheaf` 已拆为 `Basic`、endpoint `Actions`、`Conjugation`、
    `Functoriality` 和 `StrongTrans` 五个中性叶，旧根文件仅作兼容聚合。直接消费者
    `Sites/Descent/IndexedFunctor` 仍可经聚合入口通过轻量检查；只需 endpoint map、
    endpoint iso 或 strong-transformation action 的新应用则可导入最小叶。各层同时保留
    object/map、identity/composition、iso hom/inv 与 naturality computation API，因而不会
    把模块拆分变成下游重新展开 data/coherence 的负担。
155. `CategoryTheory` 源码的反向文本审计现无 `Chap04`、章节 label 或编号条目引用；
    原先仅出现在注释中的章节中心叙述已改为 canonical owner / mathematical-layer 叙述。
    这不改变 declaration 依赖图，但保证中性支持层在命名与文档上也可独立于某一教材章节复用。
156. `FullSubbicategory` 拆分后，`FiberedCategoryOver`、`Groupoids`、`InSets` 与 `Setoids`
    的直接 dependency audit 补齐了各自真正使用的 leaf：`FullSubbicategory.Basic` 用于
    fibred object carrier，`Lift.Basic` 用于 `ιOfLE` 的 property implication，
    `Equivalence` 用于 `equivalenceMk`。此前缺失这些 import 会在先前 owner 名称处产生大量
    误导性的 universe、Quiver、unit/counit 级联错误；补齐后 `CategoryOver`、
    `Groupoids`、`InSets`、`Setoids`、representability 与 groupoid/setoid inertia
    strong-transformation 叶均恢复 `lake lean` 通过。没有添加 compatibility alias 或弱化
    statement。
157. `Sites/Descent/IndexedFunctor/DescentData` 已从 592 行 owner 拆为六个按使用方向的
    中性叶：`Basic`（对象/态射 transport）、`Functoriality`（identity/composition/
    modification action）、`FullyFaithful`（hom equivalence 与 equivalence）、`Canonical`、
    `PullFunctor`、`Properties`（prestack/stack transfer）。每个叶为 56--171 行，旧根文件
    保持兼容聚合，所有原声明名、source 语义和直接 consumer import 均不变。下游可以只取
    对应 computation/naturality 层，不必为了一个 pullback comparison 或 property transport
    导入整个 descent-data implementation。
158. `Fibered/BasedCategory` 已按基础 carrier、over-base iso、fiber restriction、
    equivalence basic/bicategorical/fiber、natural iso 与 natural transformation 拆为八个叶，
    旧根文件只保留 compatibility aggregate。特别是原先位于该目录、但仅依赖 ordinary
    categories 和 projection functors 的 `Functor.OverIso` 已提升为中性 owner
    `CategoryTheory/Functor/OverIso`；旧路径继续 public import 它。这样 pseudo-slice 的
    over-base `1`-cell 不再错误依赖 fibred-category infrastructure。
159. `Functor.OverIso` 的实际使用点改为直接 import 中性 owner。收窄 import 同时暴露三个
    历史传递依赖：pseudo-pullback induced construction、bundled cospan equivalence、
    locally-induced two-fibre-product closure 分别缺少 `FullSubbicategory.Basic` 或
    `Naturality.Equivalence` 的直接 import；缺口已在真正使用 declaration 的 support owner
    处补齐，而没有把宽 `BasedCategory` import 加回去。
160. `Limits/Fubini` 已拆为 cocone/cone 各自的 `Totalization` 与 `Equivalence`，再由
    `Colimits` / `Limits` 读取 universal-property、curry 与 comparison API。compatibility
    aggregate 为 46 行；每个叶不超过 187 行，因而一个下游仅使用 cone totalization 时无需
    导入对偶或 universal-property 层。
161. `Fibered/Groupoids` 已拆为 `Basic`、`Hom`、`Equivalence`、`Base`。quasi-inverse 与
    bicategorical-equivalence bridge 从原先混入 base projection 的尾部移到 `Equivalence`，
    `Base` 只负责 universe-resized base object 与 projection readout。依赖方向为
    `Basic → Hom → Equivalence` 及 `Basic → Hom → Base`。
162. `CategoricalPullback/Fiber` 已拆为 choice-explicit `Forward`、choice-free `Reverse`、
    `Equivalence` 与 `Chosen` facade。reverse embedding 只导入 mathlib categorical-pullback
    / fiber API；unit/counit/triangle 在显式 equivalence 层，`Cleavage.ofIsFibered` 只出现在
    最外的 selected facade。这保留 concrete data owner，同时明确了 choice boundary。
163. `CartesianBasedFunctor/IndexedFunctor` 已拆为 explicit `Basic`、selected `Chosen`、
    change-of-cleavage `Comparison`，以及 `FiberedCategoryOver` 的 action/naturality/
    equivalence 三层。descent-data 与 pseudo-pullback reindexing 可以只导入所需 action 或
    `2`-cell layer；旧入口保持 compatibility aggregate，声明名和 namespace 不变。
164. `CategoricalPullback/Reindex` 现分为 explicit 与 selected-cleavage 两层。前者拥有两个
    cartesian composite、objectwise/natural reindexing iso、conjugation formula 与
    identity/composition coherence；后者仅实例化 `Cleavage.ofIsFibered`。这避免 chosen
    infrastructure 泄漏到一般 reindexing comparison 的 public surface。
165. 又一批不可由输入项推断的环境已显式化：`Cospan.inclusion B`、
    `projectionDiagram B` 及其 vertex projections、`ColaxComma.comparison F G`、
    `PseudoComma.comparison F G`。这与 `postcompose K f`、`mapAdjunctions B D` 的原则相同：
    只有结果类型携带的 ambient bicategory/pseudofunctor 不应要求下游反复写命名隐参。
    所有受改 cospan/comma 聚合入口均已轻量验证。
166. `CategoricalPullback/Reindex/Explicit` 继续按实际消费面拆为
    `Construction`（205 行的 cartesian composites、ambient iso 与 objectwise iso）、
    `Naturality`（137 行的 natural iso 与两个 conjugation/readout 公式）和
    `Coherence`（93 行的 identity/composition boundary）；`Basic` 与原 `Explicit` 都保留为
    无 declaration 的 compatibility aggregate。这样下游若只需 concrete comparison，不必导入
    naturality 或 coherence；若需 reindex transport，则可只导入 `Naturality`。
167. `Fibered/CategoryOver` 已拆为 `Basic`（owner、objects、`ofFunctor`，123 行）、
    `Fiber`（fiber restriction、`2`-cell action、cartesian readout，237 行）和
    `Equivalence`（underlying/total/fiber isomorphism API，198 行）。原根文件为 12 行兼容
    aggregate，依赖方向为 `Basic → Fiber → Equivalence`，不需要 consumer migration。
168. 总入口编译暴露的剩余问题均是 direct-owner gap，而不是 statement drift：
    bilimit family equivalence 直接导入 `Pseudofunctor.mapEquivalence` 与
    `ObjectProperty.IsClosedUnderEquivalences`；fixed inertia equivalence 直接导入各自
    `LocallyInduced` / `FullSubbicategory` equivalence owner；locally induced two-fibre-product
    的 forget、pith、coherence 与 bundled pseudofunctor 分别直接导入 cospan map coherence、
    generic pith、bundled hom/modification conversion 的实际 owner。每处只补公开签名真正使用的
    leaf，避免恢复宽 aggregate import。
169. `FiberedCategoryOver.Inertia.strictPseudofunctor` 不再假定
    `FiberedCategoryOver C` 是 `Bicategory.Strict`。它改为以
    `StrictPseudofunctorCore` 记录 `mapIdComp`、`mapCompId`、左右结合 transport 以及
    unitor/associator `2`-cell coherence；因此 strict map action 仍被保留，而 locally induced
    bicategory 的非平凡 coherence 也有准确的命名 owner，不新增虚假的 typeclass instance。
170. `ColaxCostructuredArrow.postcompose` 的固定 pseudofunctor 已正式成为位置显式参数：
    `postcompose K f`。所有 public computation、modification 与 pseudofunctor-action API 随之
    统一为同一调用形状，消除了 private helper 和下游调用处的 `(K := K)` 推断补丁。
171. 2026-07-27 的轻量验证覆盖上述新 leaf、`CategoryOver` / `Reindex` compatibility
    aggregates、`postcompose` basic leaf，以及 `ReasLib/CategoryTheory.lean` 总入口；全部
    `lake lean <file>` exit 0，仅有 STATEMENT 阶段预期的 `sorry` warnings。按边界没有运行
    Chap04 以外的下游迁移或 `lake build`。
172. `Pseudofunctor.GroupoidValuedOn` 现在是任意源 bicategory `B` 上的通用 owner，表达
    `B ⥤ᵖ Cat` 的逐点 groupoid 性质和相应 replete full subbicategory；原
    `GroupoidValued C` 保留为 `LocallyDiscrete Cᵒᵖ` 的标准 specialization。这样
    co-Grothendieck construction 不再把 ordinary-base presentation 误当作一般数学的根定义。
173. `Fibered.CoGrothendieck` 已按职责拆为 `Basic`、`Map2`、`Realization`、`Presheaf` 四个
    叶，旧入口只是 compatibility aggregate。fibered realization、based/over map 与 `2`-cell
    action 均仍有明确 owner；presheaf special case 只依赖所需的 realization 层。
174. `CategoricalPullback.IndexedFunctor` 已拆出 choice-free `Explicit`、`Chosen` facade 与
    `Canonical.Basic` / `Coherence` / `Hom`。三个 presentation 都有 `mapHom` 到 total-arrow
    的读取公式；一般 `IndexedFunctor.mapHomEquiv` 继续是唯一 hom-equivalence owner，避免为
    特例再造等价 wrapper。
175. `ChosenCleavage.Morphism` 的 reindex calculus、composition、naturality、strong
    transformation、owner iso、modification 与 hom-functor 已分叶。新增
    `strongTransHom` 将 `strongTrans` / `strongTrans₂` 组装成标准 hom-category functor；
    `.obj/.map/.map.id/.map.comp` 给出直接 computation API。
176. `Fibered.PseudoPullback` 的 explicit basic owner 分为 `Construction`、`Computations`、
    `Naturality`，并将 comparison 与 natural-transformation action 分为更小叶。private
    carrier 和 category assembly 仍留在 construction owner，公开 API 以 `mk` / `homMk`、
    projection computation、eta/ext、naturality、`map₂`、hom-functor 和 comparison 为中心，
    不泄露第二套表示。
177. 同类环境参数审计确认 `postcompose K f`、`postcomposeCellStrongTrans K η`、
    `postcomposePseudofunctor K X Y` 已正确显式；`PseudoCostructuredArrow.ι` 改为 `ι K X`，
    universe-resized identity fibration 的零输入 owner 改为
    `FiberedCategoryOver.Groupoids.base C` / `baseSection C`。只有不能由主体输入唯一恢复的固定环境
    才显式传入，内部 type-disambiguation named arguments 不作为 public API 缺陷处理。
178. 离散 Grothendieck correspondence 现在有指定准逆 owner：
    `ofPresheafQuasiInverse` 与 `toPresheafQuasiInverse` 的 inverse fields 分别定义性地
    指向命名 functor `toPresheaf` 与 `ofPresheaf`；相应的 `ofPresheafEquivalence` /
    `toPresheafEquivalence` 只将这些明确数据转为标准 `≌`。raw comparison iso 保留在
    quasi-inverse，因 `Equivalence` 的 unit 由标准 adjointification 调整，避免混淆两种语义。
179. 一般范畴论的 `Functor.isoClassesToObj`、
    `Functor.isoClassesEquivOfIsEquivalence` 与 `Equivalence.isoClassesEquiv` 现在同置于
    `Functor.IsomorphismClasses`：前者保留 mathlib `Functor.inv` 的明确 choice boundary，后者以
    `e.inverse` 给出定义性 inverse；双射 projection 也在同一中性 owner。fiberwise
    isomorphism-class infrastructure 则按数学所有权分层：
    `Fibered.FiberIsoClassPresheaf.Basic` 构造一般 fibred projection 的 presheaf，
    `Cartesian` 提供 cartesian map、component、identity/composition 与 `2`-cell invariance，
    `GroupoidTarget` 为 target-in-groupoids 的 ordinary based functor 提供便利入口；
    `Fibered.Setoids.Equivalence` 单独拥有 setoid recognition criterion。两端总范畴必须共享
    `Cat` 所需的 hom universe 是 Lean 编码的真实边界，异 universe 情形须使用未来的显式 lift bridge，
    不在此处隐式插入 `ULift`。
180. `AssociatedSets` 现在只拥有 category-of-elements specialization 与 comparison：
    `Basic` 给出 `associatedSetsToPresheafIso` 及 hom/inv component，
    `Setoids.ToSetoidsFiber` 给出 owner transport 的自然性，
    `toAssociatedSetsTargetFiberEquiv` 给出 apply/symm_apply/naturality；`Comparison` 的公开
    statement 使用 `toFunctor` / `fiberFunctor` 而非泄露 `toBasedFunctor`。`Components` 直接特化
    中性 groupoid-target map，不再平行拥有 `componentsApp`。旧 `AssociatedSets.IsoClasses` 保留为
    compatibility import；不选择 fiber representative，因而没有伪装成计算性逆函子的 global choice。
    对显式 `BasedFunctor.IsEquivalence` 或 `e : X ≌ Y` 且 target 为 discrete fibration 的场景，
    `fiberFunctorIsoClassesEquivOfIsEquivalence` / `fiberFunctorIsoClassesEquivOfEquivalence`
    进一步给出完整 fiber equivalence：正向是 canonical `isoClassesToObj`，反向显式为
    `F.inv` / `e.inv` 的 fiber image class，而非从 bijectivity 重新选择逆函数。它们不是平行
    general owner，而是保留 `F.inv.fiberFunctor` / `e.inv.fiberFunctor` 化简行为的专用 wrapper。
181. 本轮 `#print axioms` 覆盖 `Functor.fiberIsoClassPresheaf`、Cartesian/groupoid-target map、
    `FiberedCategoryOver.Sets.toSetoids.fiberEquiv`、associated-sets 的两个 fiber equivalence、`componentsMap`、
    `Functor.isoClassesEquivOfIsEquivalence`、`Equivalence.isoClassesEquiv`、两个
    `fiberFunctorIsoClassesEquiv`、`Groupoids.base` / `baseSection` 与 `postcompose`。结果均仅为 `propext`、
    `Classical.choice`、`Quot.sound` 与 statement-stage `sorryAx`；逐字段复核确认
    `sorryAx` 只经 functor/naturality/coherence/owner-law 等 Prop 字段进入，未替代任何 object、
    map、component 或 inverse 函数数据。
182. inertia 的再次 consumer-oriented 审计确认 `2`-cell action 的 data owner 本已完整，缺口只在
    一般 `FiberedCategoryOver.Inertia` 的读取层。`Cartesian/Pseudofunctor/Strict` 现在只提供
    `strictPseudofunctor.{toPseudofunctor,obj,mapFunctor,map,map₂,mapId,mapComp}` 桥；可复用的
    component 读取位于 `FiberedCategoryOver.Inertia.map₂.{hom,app,naturality}`，ordinary
    pseudofunctor projection 位于 `pseudofunctor.{map,map₂,mapFunctor,mapId,mapComp}`。stable
    owner 直接公开 `pseudofunctor.{forget,identitySection}.naturality₂`，作为
    strong-transformation 所需的 `2`-naturality 接口。Groupoids aggregate 的 hom-category
    入口是 `Inertia.mapFunctor`，不是另造的 `homFunctor`；也没有伪造跨 `max w vS` 的 bundled
    forget/section。
183. `CartesianBasedFunctor.fiberIsoClassMap.eq_of_iso` 与其
    `eq_of_iso_app` companion 现位于
    一般 cartesian owner：可逆 based natural transformation 已足以把每个 fiber image 识别为同一
    isomorphism class，不应错误附加 target-in-groupoids 假设。既有 `eq_of_hom` 则保留在
    groupoid-target specialization，恰好表达“任意 vertical component 自动可逆”的额外结论。
184. `MorphismProperty.RightFraction.mapQ` 现将一般 `RightFraction.map` 专门化到 canonical
    localization `W.Q`，并提供分母等式、ordinary hom 与 right-calculus equality criterion 的
    原子 API。`mapQ` 本身不要求 calculus-of-fractions；只有 equality iff 带
    `W.HasRightCalculusOfFractions`，避免把 Chap04 与后续 localization 使用者重复书写
    `φ.map W.Q W.Q_inverts`。
185. `Fibered.PseudoPullback.FstFiber` 已补齐群胚纤维中 structured-arrow comparison 的
    `homIso`、forward projection、inverse-formula iff 及从该公式构造 hom 的入口。该 API 只要求
    target projection `pY` fibred in groupoids，准确反映可逆性来自 `A.hom` 的 target fiber，
    不错误附加 source projection `pX` 的群胚假设。
186. `Fibered.Setoids.Components` 现在对 bicategorical consumer 直接公开
    `componentsPresheaf.pseudofunctor` 与 `components.pseudofunctor` 的
    object/map/map₂/mapId/mapComp 五个核心 computation 字段。下游不再展开 pseudofunctor composite、
    `LocallyDiscrete` transport 或 discrete Grothendieck construction；普通 homotopy-category
    descent API 仍保持原有 owner。同期复核 `postcompose K f` 链：只有无法由主体输入确定的
    fixed pseudofunctor `K` 是位置显式参数，`map`/`fac`/`map₂` 等底层投影中的 named `K`
    仍只是必要的内部类型消歧，并非 public API 缺陷。
187. `Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor` 的全局 composition functor 也按同一
    原则收敛：`postcomp u F T` 显式固定无法由 `T` 恢复的 source reindexing data，`precomp v L H`
    显式固定无法由 `H` 恢复的 target data，`compFunctor u F G v L` 则显式给出它没有活动
    indexed-functor 输入可供推断的五项 base data。`postcompHom`、`precompHom` 与 `compHom`
    仍由其活动 indexed modification 推断环境，避免把可恢复参数机械暴露；associativity
    coherence consumer 已同步改为位置调用，仓库中不再有旧的 named forced-argument 调用。
188. `Example 4.32.4` 的 two-arrow groupoid cospan 已由
    `BasedCategory.PseudoPullback.TwoArrowCounterexample` 中性 owner 持有：ordinary
    pullback point、over-base pseudo-pullback point、离散性、cardinality 与 inequivalence 都是
    同一可复用 regression fixture 的原子 API。Chap04 只保留七条 `0H2D` labeled recall。
    此 fixture 是诊断 iso-comma 与 based pseudo-pullback 差异的具体例子，不错误泛化为第二套
    generic pullback API，也不塞入窄 `PseudoPullback` aggregate。
189. `Example 4.35.5` 的有限 lift 反例已收敛到
    `Functor.IsFibered.InGroupoids.Counterexample`。共同 walking composable-pair base、
    missing-lift projection 与 competing-lifts projection 分别在 `Basic`、`NoLift`、`TwoLifts`
    小叶；每个 projection 都公开 groupoid-fibre instance、命名 lift/non-lift facts 与
    `notInGroupoids`。Chap04 留下六条 `02C4` source check 和两个总反例结论的 check。
190. 弱 filteredness 下的两个负向比较结论现归
    `Filtered.ColimitComparisons.Counterexamples`：pairwise common successors 不足以使
    `Type`-valued binary-product colimit comparison bijective，commuting span cocones 也不足以
    使 `AddCommGrpCat`-valued colimit map 保持 injective。它们都是源文本本来就在断言的
    existence theorem，故可以保持 existential 而不隐藏额外 concrete data；Chap04 的
    `09WQ` / `09WT` 条目改为 faithful recall。
191. `Definition 4.29.2` 现直接导入 `Bicategory.LocalProperties`，使
    `Pseudofunctor.IsLocallyFullyFaithful` 的 companion recall 指向其实际中性 owner。
    `Lemma 4.35.7`、`Lemma 4.38.4` 与 `Lemma 4.39.4` 则直接导入
    `TwoFibreProduct.FullSubbicategory` 的 `Functoriality.Map` / `Bilimit` leaves：群胚、sets
    与 setoids 三个 carrier 都是由 object property 选出的 full subbicategory，故其 apex、
    cospan-modification action 与 bilimit 均应统一使用 `CategoryTheory.TwoFibreProduct`；其
    direct downstream entry points 是 `map₂`、`map.homFunctor`、
    `map.fstIso/sndIso`、`mapIdIso`、`mapCompIso`、`mapComparison.iso` 和
    `CospanTransform.forget` 与 `CospanModification.forget`；
    而不是依赖已删除的 fibred facade 或偶然的传递 import。整章
    `Chap04.lean` 已以该直接依赖形状通过轻量检查。

## 已完成的 owner 收敛

### 1. Split cleavage 的 primitive law（已解决）

旧 `Functor.Cleavage.IsSplit` 只存 reindexing functor 的 `map_id` / `map_comp` 等式，不能排除用 vertical automorphism 扭曲 chosen lift。现 owner 已改为四条 lift-level primitive laws：

- identity reindex object 等于原对象；
- 对齐该 object equality 后，chosen cartesian arrow 等于 identity；
- composite reindex object 等于 iterated reindex object；
- 对齐 object equality 后，chosen cartesian arrow 等于两个 chosen arrows 的复合。

四条 primitive law 的准确名字为：

- `reindexObj_id`：identity reindex object 等于原 fiber object；
- `cartesianHom_id`：沿前一 object equality transport 后，chosen cartesian arrow 等于 identity；
- `reindexObj_comp`：composite reindex object 等于 successive reindex object；
- `cartesianHom_comp`：沿前一 object equality transport 后，chosen composite lift 等于两个 chosen arrows 的复合。

`Functor.SplitCleavage` 是 actual choice 的 data owner，`Functor.IsFibered.Split` 只记录其存在性；`IsSplit.map_id` / `IsSplit.map_comp` 是派生 theorem，`iff_existsCoGrothendieckModel` 是 source-facing recognition API。因此 owner 与原始 Definition 4.36.2 的 strict co-Grothendieck model 对齐，又不把某个 presentation 当 primitive data。

### 2. Inertia / relative inertia 表示层（已解决）

一般 owner `Inertia C` 的对象字段为 `obj : C`、`aut : Aut obj`，态射 owner `Inertia.Hom` 显式存 underlying arrow 与 intertwining equation。公开 facade 使用 `X ⟶ Y`、`homMk`、`hom`、`hom.naturality`、`hom_ext`、`hom_id`、`hom_comp`；`forget`、`identitySection` 与 `map` 是与任何具体 Stacks item 无关的通用操作。

`RelativeInertia F` extends `Inertia S`，只增加 `F.mapAut obj aut = 1`。其 category 由 `InducedCategory` 从 `Inertia S` 继承，因而不再复制 intertwiner 与 category laws；`toInertiaFunctor` 明示 forget-kernel 层。`mapAut_hom` 是 group-level kernel 条件到 ordinary-arrow calculations 的 bridge，relative `identitySection` 与 `map` 只负责新增的 kernel proof。这样既保留 `.obj` / `.aut` 的 source-facing 可读性，也把可跨项目复用的自由环/inertia 数学放在正确层级。

对 based object `X → C`，所谓 absolute inertia 的数学 owner 是
`RelativeInertia X.p`：对象是 `X` 中的 vertical automorphism，而不是忘掉 base 后
`Inertia X.obj` 的全部 automorphism。`BasedCategory.inertia_obj` 与
`FiberedCategoryOver.Inertia.inertia_total` 均直接暴露此前者，ordinary inertia 则继续作为
独立、真正 base-free 的 owner。

函子性也按同一层级完整闭合。ordinary 层以 `mapNatTrans.component` / `mapNatTrans` 明示
natural transformation 对 intertwiner 的作用；based 与 fibred 层只增加 verticality 和
strong-cartesian-preservation packaging。ordinary 层提供 `homFunctor` / `mapNatIso`，
based/fibred 层提供 `mapFunctor` / `mapIso`；三层均有 identity、
vertical composition、左右 whiskering与 component readout，并最终组装为真实
universe-changing `StrictPseudofunctor`。forget 与 identity section 的 `1`-cell 等式和
`2`-naturality 分开公开，因此下游可在需要时只消费最细粒度等式，不必经 pseudofunctor
内部 core 或 dependent record 展开。

### 3. Property-selected two-fibre product（已解决）

完整对称 API 只在 `CategoryTheory.TwoFibreProduct` 定义一次。Groupoids、Sets、Setoids 的差异被精确压缩为 object-property closure instance。Fibred categories 的 hom 是保持 strongly cartesian arrows 的 locally-induced hom，故直接使用 `LocallyInducedTwoFibreProduct` 在 `isFibered` 与 `FiberedCategoryOver.homProperty` 上的 specialization，而不是复制一套 `FiberedCategoryOver.TwoFibreProduct` facade。

### 4. Lemma 4.44.3 mapping-path factorization（已解决）

四层 functor assembly 均已隐藏在各自最小的 private implementation section：

- `Functor.MappingPath.inclusion` 只公开 functor；`inclusionObj`、`inclusionMap`、commutativity 与 functor-law helper 均 private。
- `DottedArrow.factorRightFunctor` 只公开 factor functor；左右 comparison iso、factored object/map 与 law helper 均 private。
- `DottedArrow.pasteFunctor` 只公开 pasting functor；pasted right iso、object/map、commutativity 与 functor-law helper 均 private。
- `DottedArrow.Factorization.fiberComparison` 只公开 fiber comparison functor；total/fiber object、total/fiber map、hom-lift witness 与 functor-law helper 均 private。

旧 `factorPasteIso` 是逐对象 comparison，无法单独表达 morphism compatibility，现已完全删除。替代者
`factorPasteNatIso` 是从 constant functor at `d` 到
`pasteFunctor sq d ⋙ factorRightFunctor sq` 的自然同构；其 component、inverse 与
naturality assembly private，公开 API 直接携带需要的 functorial coherence。

公开 computation facade 共 20 条 `[simp]` theorem，按 owner 分组如下：

- inclusion（5）：`inclusion_obj_fst`、`inclusion_obj_snd`、`inclusion_obj_iso`、`inclusion_map_fst`、`inclusion_map_snd`；
- right factor（4）：`factorRightFunctor_obj_arrow`、`factorRightFunctor_obj_left`、`factorRightFunctor_obj_right`、`factorRightFunctor_map_hom`；
- pasting（4）：`pasteFunctor_obj_arrow`、`pasteFunctor_obj_left`、`pasteFunctor_obj_right`、`pasteFunctor_map_hom`；
- natural comparison（2）：`factorPasteNatIso_hom_app_hom`、`factorPasteNatIso_inv_app_hom`；
- fiber comparison（5）：`fiberComparison_obj_fst`、`fiberComparison_obj_snd`、`fiberComparison_obj_iso`、`fiberComparison_map_fst`、`fiberComparison_map_snd`。

这样下游 statement/proof 只读取 functor、自然同构及其数学投影，不再依赖任一表示层 constructor。

### 5. 固定 owner 内的等价语言（已解决）

`BasedFunctor.IsEquivalence F` 是固定 based functor 的 Prop/typeclass 层，语义为 based
quasi-inverse data 的存在性；它与 mathlib 的 `Functor.IsEquivalence F` 承担同样的
property/inference 职责。`F.asQuasiInverse` 非计算地选择 heterogeneous inverse、unit 与
counit；当 source/target 位于同一 owner 时，`F.asEquivalence : X ≌ Y` 再将这些数据包装为
canonical bicategorical equivalence，并提供 `[simp]` 的 hom/inv 投影。

这一恢复并不改变主 statement 的层级：只要数学内容讨论两个 object 的等价并需要继续使用
composition、unit/counit 或 transport，仍直接量化 `e : X ≌ Y`。`IsEquivalence` 用于固定
morphism 的 typeclass inference、recognition theorem 和 heterogeneous universe 情形；
不能把它定义为底层 `F.toFunctor.IsEquivalence`，因为普通 total-category essential
surjectivity只把对象送到 base 上同构的位置，并不自动产生严格 over-base 的 inverse。

这一原则已贯彻到 `Lemma_4_33_8` 的 fibredness invariance、一般与 groupoid 的 fiberwise
equivalence criteria、identity-pseudo-pullback graph、relative inertia comparison、
groupoid-fibration factorization、split strictification 与 `TwoYoneda.splitToOriginal`。
相应 API 直接返回 equivalence，或返回 `∃ e : X ≌ Y, e.hom = F` 以保留指定 forward
`1`-morphism；因此下游可继续使用 `e.symm`、`e.trans`、unit/counit、whiskering、
`ObjectProperty.IsClosedUnderEquivalences` 及其他 bicategory API，而无需先从 property
重新选择 equivalence data。
`BasedFunctor.isEquivalence_iff_exists_equivalence` 连接 property 与 fixed-owner data；
`FiberedCategoryOver.Groupoids.asEquivalence` 对 full-subbicategory morphism 提供同样的
直接选择接口。
`CartesianBasedFunctor.ofEquivalence`、`FiberedCategoryOver.Indexed.functor e.hom`、
`descentDataFunctor a e.hom` 以及 `isPrestack_iff e` / `isStack_iff e` 已把同一分层延伸到
indexed/descent application API；对应 `..._of_isEquivalence` 是固定 morphism 的
property companion。equivalence 的 forward/inverse based functor 另有 named instances，
在确实需要时可直接由 typeclass search 调用。异质 factorization 支撑层使用
`BasedCategory.FactorizationOverTarget.existsComparison`、
`BasedCategory.FactorizationOverTarget.existsStrictComparison` 等 owner 名称；真正返回
群胚化中间对象等价的 fixed-owner facade 使用
`FiberedCategoryOver.Groupoids.Factorization.existsComparison`。

### 6. Representability 的 canonical / lifted / boundary 分层（已解决）

最常用的 `FiberedCategoryOver.Groupoids.IsRepresentable` 重新落在普通固定 bicategory
`FiberedCategoryOver.Groupoids C` 上，定义语义直接是
`∃ U : C, Nonempty (X ≌ slice U)`。这使 source-facing statement、setoid criterion、
total-equivalence transport、slice absolutization、two-fibre-product criterion 和
`relativelyRepresentable` 都不再暴露 `.{u, v, 0, 0}` 一类 universe bookkeeping。

真正需要 saturated owner 时使用 `sliceLift U` 与 `IsRepresentable.Lifted`，仍然得到同一
bicategory 内的标准 equivalence；只有 source/target universes 无法对齐时才使用
`IsRepresentable.OverBase`。三层之间有具名 `_iff` bridge、equivalence-closure instance、
slice constructor、setoid projections/constructor 与 total-equivalence transport。
`relativelyRepresentable` 同样以 canonical `baseChange` 和 `IsRepresentable` 定义。中性
`baseChange.overBase` 拥有固定 `Over U` base 的 heterogeneous slice pullback 数据；
`relativelyRepresentable.overBase` 只拥有这一 boundary 上的 property 与 closure API。

### 7. Hom-presheaf 的 endpoint functoriality（已解决）

`CategoryTheory/Sites/Descent/HomPresheaf.lean` 现在只作为兼容聚合入口；
`Pseudofunctor.presheafHom` 的中性 application API 已按使用方向拆为五个可独立导入的叶：
`HomPresheaf.Basic`、`HomPresheaf.Endpoint.Actions`、
`HomPresheaf.Endpoint.Conjugation`、`HomPresheaf.Endpoint.Functoriality` 与
`HomPresheaf.StrongTrans`。这避免只需一个 endpoint map 或一个 conjugation iso 的应用承担
完整 strong-transformation API 的依赖与名称空间负担。它们不复制 mathlib 的 Hom-presheaf
carrier，而是在其上补齐三个层次：

- 单端点层：`presheafHomPostcomp` / `presheafHomPrecomp`，带 slice component、
  elementwise apply、identity-slice、identity/composition 及两端交换公式；
- 双端点层：`presheafHomMapEndpoints` 与
  `presheafHomFunctor :
  (F.obj U)ᵒᵖ × F.obj U ⥤ ((Over U)ᵒᵖ ⥤ Type _)`，其建模与
  `CategoryTheory.Functor.hom` 一致；普通 morphism 而非仅 iso 才是 primitive action；
- iso 层：`presheafHomCongrIso` 是 endpoint functor 的 `mapIso`，并有 hom/inv、
  identity-slice、refl/symm/trans 与 pre/postcomp factorization。

对 strong transformation，`presheafHomMap` 保留最常用的固定端点入口，
`presheafHomNatTrans` 则把它提升为对两个端点自然的 transformation。其 API 同时覆盖
slice naturality、任意 endpoint morphism、endpoint iso、pre/postcomp、strong-transformation
identity/composition 及 modification square。这样 Chap08 不再需要分别为普通比较、forced
comparison 和 plus construction 重建同一批 `TypeCat.ofHom` naturality proofs。

所有 carrier、component function、functor map、iso hom/inv 与 transformation component
均为显式定义；`sorryAx` 只会经 naturality、functor laws 与 coherence 等 Prop 字段进入。

### 8. Fiber restriction 的 hom-category 与 `2`-cell API（已解决）

最一般 owner 位于 `Fibered/BasedCategory.lean`：
`BasedNatTrans.fiber` 显式限制一个 based natural transformation，
`BasedCategory.fiberFunctor` 将该操作打包为 hom-category functor，
`BasedNatIso.fiber` 直接由 `mapIso` 构造。新增 component/underlying-arrow readout、
naturality、沿 source-fiber iso 的 conjugation transport，以及 iso 的
refl/symm/trans 公式。

`FiberedCategoryOver` 层只提供同一数学的 owner-facing facade：
`fiberNatTrans`、`fiberHomFunctor` 与由后者 `mapIso` 得到的 `fiberFunctorIso`。
chosen-cleavage 层再补 `strongTrans` / `strongTrans₂` 的 identity、composition
及 reindexing compatibility。因而下游的三个常见步骤——限制 `2`-cell、沿 fiber iso
搬运 component、沿 base morphism reindex——分别有直接 API，不再需要手工打包 vertical
arrow 或重证自然性。`BasedNatIso.fiber`、`fiberFunctorIso`、`toBasedFunctorIso` 与
locally-induced owner 的 `FiberedCategoryOver.isoOfBasedFunctorIso` 均为显式可计算的普通
`def`；Sets/Setoids/Groupoids 这三个 induced owner 则直接复用
`Bicategory.InducedBicategory.isoMk` 及其 `IsoMk.{Hom,Inv}.hom` 读出。这些 map/iso lift
不含 choice，因此不再用 `noncomputable` 掩盖其数据来源。

### 9. Descent-data hom-category 的读取层（已解决）

`CategoryTheory/Sites/Descent/Basic.lean` 以 mathlib
`Pseudofunctor.DescentData` 为唯一 carrier，补充 `eval`、`isoApp`、
`isIso_hom`、`hom_isIso_of_components` / `hom_isIso_iff`，以及 transition iso 的
refl/symm/trans 和 hom/inv naturality。它避免了 application 文件重复构造 objectwise
isomorphism或通过 `isoMk` 手动回装 componentwise `IsIso`。

本轮已经把 `Chap08/Lemma_8_8_1/FiberTransport.lean` 的 fiber/Hom-presheaf iso data、
`Lemma_8_8_3/Prelude.lean` 的 component iso 与 fiber `2`-cell component，以及
`Definition_8_2_2.lean` / `Lemma_8_2_3.lean` 的部分通用 Hom-presheaf逻辑改接中性 owner。
按当前任务边界没有运行 Chap08 下游编译；其余章节 helper 的删除或薄化仍属于 consumer
migration，而不是 support 缺口。

### 10. costructured-arrow postcomposition 的环境参数与 leaf layout（已解决）

`ColaxCostructuredArrow.postcompose` 的固定 pseudofunctor 现在按
`postcompose K f` 显式传入，而不是让调用点反复写 `(K := K)`。这是必要的 API 边界：
`f : X ⟶ Y` 本身不能确定源、目标 costructured-arrow bicategory 所依赖的 `K`。同一规则已用于
`postcomposeStructuralFunctor Y S`、`postcomposeCellStrongTrans K η`、
`postcomposeCellMapId K f`、`postcomposeCellMapComp K η` 与
`postcomposePseudofunctor K X Y` 等固定环境的 public owner。

对象/`1`-cell/`2`-cell 的 action、pseudofunctor computation、modification action 及其
functoriality 仍分别位于 `Postcompose/Basic`、`Postcompose/Pseudofunctor/Computations` 和
`Postcompose/Pseudofunctor/Modification/*` 的小叶中。因而下游可以只导入所需层，并通过
`postcompose_obj`、`postcompose_map`、`postcompose_map₂`、identity/composition comparison
以及 modification 的 component/naturality readout 进行化简，不需要展开 target-hom
postcomposition 或隐式猜测 `K`。

### 11. 本轮下游 computation、quotient 与 pseudo-comma API（已解决）

本轮补齐的是可直接消除下游 record 展开的接口，而不是把 Chap04 的表述复制到新的
namespace：

- `Functor.IsFilteredModuloKernel.map` / `iff_comp_of_faithful` 以及其 cofiltered 对偶，
  将“模 kernel 的 (co)filteredness”稳定在 quotient-category 的 canonical owner 上。任意
  postcomposition 可直接传递该性质，faithful postcomposition 则有精确的双向 bridge；下游
  不再重证 eventual equality 的三个组成条件。
- `Limits.Cocone.homColimitComparison_ι(_app)` 与其 `Cone` 对偶公开 canonical
  Hom-colimit comparison 在每个 stage 和每个 presheaf component 的计算式。因而
  essentially-constant / representability 应用可用 `[simp]` 读取 cocone leg，而不必展开
  `colimit.desc`。
- `ObjectProperty.IsCardinalFilteredGenerator.filteredColimitRestrictionAsEquivalence`
  将既有 `Functor.IsEquivalence` 诚实地包装为标准 `≌`。inverse 的选择明确只发生在这个
  noncomputable boundary；通常消费者可直接使用 `hom`、`inv`、unit 和 counit，而无需各自
  调用 `Functor.asEquivalence`。
- `Pro.SequentialHom` 现在拥有 concrete `id`、`comp` 及 `toHom_id`、`toHom_comp`，并把
  common-refinement relation 的单位/结合律和 `Quotient ... ≃ ProHom` 公开为
  `quotientToHom`、`quotientFromHom`、`quotientEquiv`。monotone reindex 与 level maps 始终
  是显式 data；反向选取只封装在 private `representative`，公开 quotient map 由两个 inverse
  specification theorem 约束。它覆盖普通 sequential Pro Hom 的代表元演算，但不伪称等同于
  历史 richer `SequentialProObjectMorphismRep`。
- `DottedArrow.Factorization.fiberComparisonCategoriesAreIsomorphic` 已升至一般
  factorization-fibre owner，提供 `Cat.of ... ≅ Cat.of ...` 的严格同构；Chap04 只保留 recall。
  因而任何相同 dotted-arrow factorization 可复用这一强结论，不再把 4.44.3 的 object-specific
  断言作为 owner。
- `BasedCategory.RelativeInertia.PseudoComma` 现完整覆盖 pseudo-comma domain 的
  object/`1`-cell/`2`-cell action：`map`、`map₂`、`homFunctor`、identity/composition
  comparison 及 component readout 由 `Functoriality.Relative` 所有，单独的
  `Functoriality.Relative.Pseudofunctor` 只打包 coherence 为
  `pseudofunctor C`。这补上此前 relative inertia 仅有点态 action、尚未能作为完整
  pseudofunctor 使用的缺口；所有 arrow 与 comparison component 都是显式 data，
  `sorryAx` 只经 verticality、naturality、functor law 与 coherence 的 Prop 字段进入。
- 再次审计 costructured-arrow target-hom pseudofunctor 后确认
  `postcompose` 已以 `variable (K) in` 定义为 `postcompose K f`，private
  `Implementation.targetHomMap` 也以位置参数 `K` 调用它。剩余 `(K := K)` 仅用于内部
  `ColaxCostructuredArrow.map` 等 dependent projection 的类型消歧，不是 public API 强迫
  调用点提供环境参数的问题。

### 12. 本轮 monoidal、fraction 与 fibred equivalence API（已解决）

- `RightInternalHom` 保持为 chosen right internal-Hom 的唯一 owner，并补齐 explicit
  `id`、`uncurry_id`、`curry_ev`、composition / left-tensor 的 uncurrying normal forms、两个
  unit law、associativity 及 evaluation/coevaluation naturality。下游可在同一 owner 内进行
  enriched-style 计算，不必再建第二个 enriched-category wrapper；`id` 的非 Prop 数据经
  `#print axioms` 确认不依赖 `sorryAx`。
- 左分式与右分式的 Hom-colimit equivalence 现在都有 coprojection computation。特别是
  `LeftFraction.Localization.homColimit.equiv.apply_ι` 的目标保持为一般 quotient owner
  `Hom.mk`，不把仅 canonical-localization 所需的 left-calculus 假设错误加入该层；在有 calculus
  时已有 `homColimit.iso.hom_ι` 提供到 `Q W` 的对应 readout。
- 显式 `BasedCategory.PseudoPullback` 以及 based、fibred、setoid-fibred、groupoid-fibred
  inertia 分别公开 `mapEquivalence` 与 hom/inv/unit/counit readout，均只是其 canonical
  pseudofunctor `mapEquivalence` 的 target-owner facade。representability 同时有
  `IsRepresentable.ofEquivalence` / lifted companion、over-base transport，以及 slice morphism
  `overMap` / pullback 的 identity-composition API。这样应用不必反复展开 bicategorical
  equivalence 或手工转写 slice associativity。

这些声明按现有数学 owner 放在 `Monoidal/RightInternalHom`、
`MorphismProperty/Localization/*FractionColimit`、`Fibered/*` 的相应小叶；广泛入口继续由
既有 aggregate 提供，避免将 application-specific recall 或多个领域混入单一大文件。

### 13. 本轮 bicategory、Pro 与指定 inverse 的计算接口（已解决）

- `LocallyInducedBicategory.liftPseudofunctor` 是从 induced bicategory 到 locally induced
  bicategory 的通用 lift，保留原 pseudofunctor 的 object/map/map₂ 与 identity/composition
  comparison；`InducedBicategory.toInduced` 和 `PseudoComma.map` 则给出 pseudo comma 的
  合适 specialization。后者公开端点、structural cell、cellIso 正反向及 mapId/mapComp 的
  endpoint readout，因此下游不必退回到 colax comma 或展开 local-full-subcategory data。
- `PseudoPullbackCone.postcompose` 已成为通用 pseudo-pullback leaf，而不是 dotted-arrow
  私有 helper；dotted-arrow right factorization 进一步拆为 basic、pasting、fibre comparison
  与 groupoid-fibration leaves。`factorRightFunctor`、`fiberComparison` 的 object/map formulas
  和 `projectionInGroupoids` / `fiberComparisonIsEquivalence` 都可由相应 owner 直接复用。
- `Pro.homColimit.map` 为 represented Pro morphism 给出 Hom-colimit transformation 的
  contravariant action 及 identity/composition law，`natTransEquivLimit_π_apply` 读取其 identity
  class evaluation；`SequentialHom` 的 quotient equivalence 也补齐 representative class 与
  selected inverse 的 readout。代表元选择仍只封装在 private choice boundary。
- `Cocone` / `Cone.homColimitComparison_naturality` 让 Hom-colimit comparison 可沿 cone
  morphism 直接重写。左分式同时有 `homToColimitType_mk` 和
  `homColimit.equivTo` / `.apply_ι`，后者把 canonical left-fraction quotient 运输到任意
  localization model，正好与已有 right-fraction general-model API 对称。
- `Functor.objwiseIsoLift` 新增 inverse comparison component 及 induced equivalence counit
  的 hom/inv readout。`Functor.QuasiInverse`、`Functor.OverIso` 与 `CategoricalPullback`
  equivalence transport 经审计已具备 explicit-data、choice boundary 和完整 transport
  computation，不再额外创建 alias 或平行 `2`-cell carrier。

## 当前剩余风险

- STATEMENT 阶段仍有大量 `:= sorry`；这些只能位于证明、自然性、函子律与 coherence 等 Prop 负债，不能进入 concrete carrier、map、comparison、cleavage 或 equivalence 的非 Prop 数据。每个保留项必须附忠实证明策略。
- Chap08 仍有应用层迁移债务：部分文件使用旧 `FibredCategoryOver`/`FibredCategoryMor`
  拼写、依赖 orphan `.olean`，或在 full-subcategory projection 与 ambient projection 之间
  假设了过强的 definitional equality。应逐个改用中性 constructor/spec API，不能恢复章节兼容
  wrapper。当前文本扫描还确认 Chap08 的若干文件仍调用旧
  `BasedFunctor.HasQuasiInverse.ofComponents` / `.comp`；后续迁移应分别改用
  `BasedFunctor.IsEquivalence.mk'` / `.comp`，并在需要显式数据时调用
  `asQuasiInverse` 或同 owner 的 `asEquivalence`，不能恢复旧 alias。特别是
  `Chap08/Lemma_8_8_5/InertiaCartesian.lean` 仍在旧 owner 上局部重证
  hom-lift detection、strong-cartesian reflection/lifting、automorphism verticality 与 map
  preservation；本轮中性 inertia API 已覆盖这些数学事实，但旧/新 bundled owner 的迁移尚未做。
- `Chap08/Lemma_8_8_3/Prelude.lean` 与
  `Lemma_8_8_1/ForcedComparisonComponents.lean` 仍保留旧
  `presheafHomPostcompMap` / `presheafHomPrecompMap` 及 specialized naturality proofs；
  plus-construction 深层文件也仍有局部 `presheafHomCongrIso`。中性
  `HomPresheaf` owner 已覆盖其数学内容，后续应机械迁移消费者后删除这些章节 helper，
  不能把它们反向并入 support 层。
- fibred inertia 的 bundled `forget` / `identitySection` 只在 total universe 已稳定为
  `max w vS` 时能与 universe-changing pseudofunctor 的对象落在同一 bicategory 中；这是
  类型论边界，不是缺少 functoriality。任意 universe 下的 object、`1`-cell、`2`-cell 与
  forget/section `2`-naturality 均已在 based 层提供，后续不得用不真实的 universe equality
  增加貌似更一般的 bundled wrapper。
- Chap12/Chap15 仍消费历史名字 `SequentialProObjectMorphismRep`；当前可见源码没有该 owner，
  且其调用面还包含 `map`、`idRep`、`compRep` 与 `IsProIsomorphism`，明显比新
  `Pro.SequentialHom` 的“普通 Hom 代表元”职责更宽。它需要另行恢复数学语义、确定中性 owner
  并迁移整组消费者；不能用一个 alias 或章节 facade 假装两者等价。
- `StrictSlice` 的 canonical hom carrier 是 locally induced full subcategory；旧 record literal
  `{ hom := ..., comm := ... }` 应迁移到 `StrictSlice.Hom.mk` / `Hom₂.mk`。这是一项有意的
  representation-boundary 收敛，而不是缺失 public data。
- 新的 choice-specialized 与 target-fiber API 已覆盖常见应用入口，但其 coherence、strictness、
  cartesian-preservation 和 equivalence 仍是 Prop proof debt；实现证明时必须继续用
  `#print axioms` 确认非 Prop map/object 数据没有被 `sorryAx` 整体替代。
- 离散 Grothendieck correspondence 已有固定 inverse 的 `Functor.QuasiInverse` 和标准 `≌`。
  但 `≌` 的 unit 经过 `Equivalence.adjointifyη`，与原始 comparison iso 不必相等；需要原始
  component/naturality 的消费者应使用 `ofPresheafQuasiInverse` /
  `toPresheafQuasiInverse`，而不是错误地把 `Equivalence.unitIso` 当作未调整的 comparison。
- `FiberedCategoryOver.Setoids.toAssociatedSets` 现已公开 explicit object/map/fiber quotient
  computation、presheaf comparison、target-fiber apply/symm_apply/naturality，但其全局逆仍需要代表元选择。保留
  `toAssociatedSets.isEquivalence` 及 quotient-level API 作为诚实的 choice boundary；
  只有未来真的指定 representatives 时，才应增加带 spec 与 independence 的 choice-specialized
  inverse owner。

### `Definition_4_31_2` 有序迁移链（已完成）

该链已按真实依赖顺序完成并串行回归：

1. `Comma.lean`：一般 comparison modification、hom/2-hom facade 与 raw assembly 私有化完成。
2. `Pseudofunctor.lean`：五组 canonical pseudofunctor 的 Prelax/coherence assembly 私有化完成。
3. `Bilimit.lean`：generic `PseudoCone` hom/2-hom/bilimit owner 与 cone/cospan facade 完成。
4. `PseudoPullback.lean`：readable hom/2-hom API 合并，walking-cospan raw assembly 私有化完成。
5. `Lemma_4_42_6/DiagonalBaseChange.lean`：唯一旧 hom constructor 消费者迁移完成。
6. `PseudoPullbackHom.lean`：内容并入 canonical owner 后删除；无兼容层。
7. `Bilimit.lean`：最后两个 `cospanObj` / `cospanMap` helpers 私有化完成。
8. imports：各模块改为直接拥有其公开签名依赖；顶层 item 不再 umbrella re-export `Transport`，整章聚合入口则显式导入它以保证 reachability。

## 并行化边界

| 工作包 | 文件范围 | 前置依赖 | 是否可并行 | 冲突说明 |
|---|---|---|---|---|
| A. locally induced / full subbicategory | `Definition_4_29_2/*` 与 `Definition_4_29_2.lean` | 无 Chap04 内前置 | 包内串行 | 多文件共同定义同一 bicategory instance 与 forgetful pseudofunctor，禁止并发改同一 owner |
| B. generic pseudo-pullback | `Definition_4_31_2/*` | A owner 冻结 | 可与 D、G 并行 | 依赖链按 `Comma.lean` → `Pseudofunctor.lean` → `Bilimit.lean` → `PseudoPullback.lean` → `Transport.lean` 串行；旧 `PseudoPullbackHom.lean` 已删除 |
| C. categorical pullback lemmas | `Lemma_4_31_6`–`Lemma_4_31_14` | B 与 mathlib cospan API 冻结 | 不同 leaf 文件可并行 | 修改 `CategoricalPullback.map` / `CatCospanTransform.ofIso` 时所有 leaf 暂停 |
| D. based/fibred foundations | `Definition_4_32_1`, `Definition_4_33_6`, `Definition_4_33_9`, `BasedCategory/PseudoPullback.lean` | A；部分依赖 B | cleavage lane 与 based-pullback lane 可并行 | `Definition_4_33_9` 是大量后续文件的 owner，迁移时应独占 |
| E. relative inertia | `Lemma_4_34_1`, `4_34_2_*`, `Lemma_4_34_3` | D owner 冻结；`Lemma_4_34_1` facade 已冻结 | 可与 F、G 并行 | 后续只按 public category-hom facade 处理消费者；不得重新公开 raw hom carrier |
| F. groupoids / sets / setoids / representability | `Definition_4_35_1`, `Definition_4_35_6`, `Definition_4_38_2`, `Definition_4_39_2`, `Definition_4_40_1`, `Definition_4_42_3` | D，部分依赖 E | owner chain 串行，leaf lemmas 可并行 | 顺序为 InGroupoids → Groupoids owner → InSets/InSetoids → representability → relative representability |
| G. split fibration | `Definition_4_36_2`, `Lemma_4_36_3`, `Lemma_4_36_4`, `Definition_4_37_2`, `Remark_4_41_3` | `Definition_4_33_6`；`IsSplit` primitive fields 已冻结 | 可与 E 并行 | `Example_4_37_1` realization 与 `Remark_4_41_3` 的 `splitToOriginal` facade 已收敛；后续 consumer 不得依赖 private assembly |
| H. monoidal / dotted-arrow items | `Definition_4_43_*`, `Lemma_4_43_*`, `Definition_4_44_*`, `Lemma_4_44_*` | 基本独立于 D–G；`Lemma_4_44_2` / `Lemma_4_44_3` facade 已冻结 | statement/API lane 已完成；proof leaf 可独立并行 | 后续不得重新公开 factor/paste/fiber assembly；若修改 `factorPasteNatIso` 或 20 条 computation API，所有 dotted-arrow consumers 暂停并由单 worker 回归 |
| I. import / doc / zero-use audit | Chap04 leaf files | 对应 owner 已冻结 | 可多 worker 并行 | 267 个 tagged file 的 `StacksCheckRecall` visibility 已完成；每个 worker仍须独占 target file，聚合检查由单一 coordinator 执行 |

推荐最大并行度为 3：一个 owner worker、一个独立 leaf/consumer worker、一个只读 audit/compile worker。共同 owner 尚未冻结时，不应仅凭“文件不同”并发修改其消费者。

## 导入与静态 hygiene

- 带 `@[stacks ...]` 标签的文件共 267 个；267/267 均在直接依赖点使用精确的 plain `import StacksCheckRecall`，`public import StacksCheckRecall` 为 0，因此标签命令不会被 Chap04 重新导出。
- 声明级扫描未发现真实 `axiom` declaration。三处字符串命中均在注释中：`Definition_4_2_1.lean` 的两处用于解释 category laws，`Definition_4_31_2/Comma.lean` 的一处说明 axiom audit；都不是 Lean 命令。
- 未发现 `by sorry`；现有 proof debt 均采用 STATEMENT-stage 允许的 `:= sorry`。
- 未发现带 ASCII 数字或行号后缀的 declaration name；`map₂`、`id₂` 等具有数学语义的 Unicode 下标不属于 generated numeric name。
- 未发现 forbidden scaffold owner（`...Data`、`...Package`、`...Description`、`...Identification`、`...Wrapper`、`...Recall`）、public statement surface 中的 `show ... from`、显式 `↥` / `↑` coercion，或 public binder 的 leading underscore。
- 对所有非局部 `backward.privateInPublic` 设置逐文件反向编译审计：没有可直接删除的开关；其中 `outerProjectionTransform`、`leftLegDiagonalIso`、`CartesianBasedFunctor.Reindex.mapIso` 与 `BasedCategory.PseudoPullback.graph` 的开关已从文件/长尾作用域收紧到各自命名 implementation section，其余设置已经位于独立 construction section，或服务同一基础 owner 中分布的多组私有装配。
- import 反向测试移除了 `CartesianBasedFunctor.lean` 的五条重复 mathlib import、无关的 `Definition_4_29_2` 再导出及全部未使用 open；真正使用 locally-induced owner 的顶层 `Definition_4_33_9` 改为直接 public import。该改动进一步暴露并修正了三处历史上的偶然传递依赖：透明的 `base` / `baseSection` 使 `Category.ULift` 必须 public，两个 Lemma 4.42.6 方向模块的公开假设使 `HasPullback` 必须直接 public。
- 去注释 token 审计并编译验证后，删除 9 个文件中的 14 个未使用 universe 名；最终未使用 universe、缺失 declaration docstring、Chap04 聚合入口不可达模块均为 0。

## 检查基线

- 2026-07-25 本轮直接验证的中性模块为
  `Bicategory/Pseudofunctor/Naturality.lean`、
  `Bicategory/Pseudofunctor/IndexedFunctor.lean`、
  `Fibered/BasedCategory.lean`、`Fibered/CategoryOver.lean`、
  `Fibered/ChosenCleavage/Morphism.lean`、
  `Fibered/CartesianBasedFunctor/IndexedFunctor.lean`、
  `Fibered/CartesianBasedFunctor/DescentData.lean`、
  `Sites/Descent/Basic.lean`、`Sites/Descent/HomPresheaf.lean`、
  `Sites/Descent/IndexedFunctor.lean`、
  `Sites/Descent/IndexedFunctor/DescentData.lean` 与
  `Sites/Descent/CategoricalPullback.lean`；公共聚合入口
  `ReasLib/CategoryTheory.lean` 也 exit 0。所有检查只有 STATEMENT 阶段预期的
  `sorry` warnings。按本轮要求没有运行任何 Chap08 下游检查。
- 当前 canonical-equivalence / representability 链已逐文件恢复绿灯：
  `Fibered/BasedCategory.lean`、`Fibered/Equivalence.lean`、`Fibered/Groupoids.lean`、
  `Fibered/FiberwiseEquivalence.lean`、`Fibered/Groupoids/FiberwiseEquivalence.lean`、
  `Fibered/CartesianBasedFunctor/Basic.lean`、`IndexedFunctor.lean`、`DescentData.lean`、
  `Fibered/Representable.lean`、`Representable/Transport.lean`、`Setoids.lean`、`Slice.lean`、
  `SliceMorphisms.lean`、`Fibered/RelativelyRepresentable.lean`、`TwoFibreProduct.lean`、
  `Transport.lean`、`Fibered/YonedaEvaluation.lean`、`Fibered/Groupoids/Diagonal.lean`、
  `RelativelyRepresentable/Comparison.lean`、`DiagonalBaseChange.lean`、
  `DiagonalCriterion.lean`、`Criteria.lean`、`FiberPair.lean`、
  `Fibered/Inertia/Projection.lean` 与 `Inertia/Groupoids.lean`
  均以 `lake lean <file>` exit 0。对应 Lemma 4.33.8、Lemma 4.34.1、Lemma 4.35.9、
  Lemma 4.35.16、Lemma 4.35.17、Lemma 4.36.4、Lemma 4.37.3、Definition 4.40.1、
  Lemma 4.40.2、Definition 4.42.3 与 Lemma 4.42.4–4.42.6 facade 也 exit 0；核心批次
  的一次并行回归共 28/28 个目标通过。此前 relative-representability 链在
  `YonedaEvaluation` 的 selected-cartesian instance 以及三个 unqualified
  `TwoFibreProduct` owner 上的失败均已修正；当前仍不据此声称整库通过，也没有迁移
  Chap08 等历史下游。
- 此前 aggregate 绿灯时覆盖的 inertia/closure/fibrewise 批次包括
  `Fibered.Inertia.Cartesian/Groupoids/Setoids`、
  `Fibered.StronglyCartesianSubcategory`、`Fibered.InGroupoids.Pseudofunctor`、
  `Fibered.Groupoids.FiberwiseEquivalence`、`Fibered.Slice`、
  `Fibered.PseudoPullback.FstFiber`、`Fibered.Sets.PseudoPullback`、
  `Fibered.Setoids.PseudoPullback` 与 `Fibered.Setoids.Components.PseudoPullback`；
  当时由两个聚合回归覆盖，相关 source facade 在该历史聚合输出中逐项成功。
- 新增或迁移的 `ChosenCleavage.Pseudofunctor`、`ChosenCleavage.Morphism`、
  `Bicategory.StrictSlice`、`AdjointFactorization.Fiber`、
  `DottedArrow.Basic/Postcompose/Factorization`、`Fibered.Split`、
  `Fibered.Groupoids.Split/TwoYoneda`、`MorphismProperty.SaturationAxiom/Saturation`、
  `MorphismProperty.Localization.LeftFractionColimit/RightFractionColimit`、
  `Fibered.FiberwiseEquivalence`、`Filtered.EssentiallyConstant.Basic/Diagram/Limits`、
  `Ind.EssentiallyConstant`、`Pro.Basic/Sequential/HomColimit`、
  `Functor.ObjwiseIsoLift`、`Filtered.Antisymmetrization` 与
  `Limits.WalkingIdempotent`、`MorphismProperty.SingleObj`、
  `MorphismProperty.Localization.OreLocalization`、`Preadditive.SingleObj`、
  `Fibered.PseudoPullback.Graph` 与更新后的 `Fibered.Groupoids.PseudoPullback`
  以及 `Fibered.Inertia.Based/Projection/Functoriality/Square`
  均已单文件验证 exit 0。
- 独立类型推导探针确认 explicit/default cleavage、reindexing natural iso、strong
  transformation、strict-slice constructor、target fiber presheaf pullback、`2`-Yoneda
  comparison、dotted-arrow factor functor、saturation membership、左右分式 colimit equivalence、
  一般 fiberwise equivalence、essentially-constant universal property、Ind/Pro Hom equivalence、
  sequential refinement equality、Pro Hom-colimit natural transformations、指定 objectwise lift
  的 map formula、antisymmetrization equivalence 与 walking-idempotent colimit comparison
  以及 monoid-level 左右分母条件、Ore localization functor 与 ring-hom additive functor
  以及 identity-pseudo-pullback graph 的九条 computation/normalization API
  以及 based inertia 的 `obj`/`p`/`toFunctor`、显式 naturality component 和 square
  apex/fst/snd/iso normalization API
  均可从公开入口直接调用。
- `#print axioms` 对关键 data owner 的结果包含 `propext`、`Classical.choice`、`Quot.sound`
  及 statement 阶段的 `sorryAx`；源码复核确认 `sorryAx` 只经 functor law、naturality、
  cartesian、strictness、commuting-triangle 与 equivalence 等 Prop 字段进入，carrier、
  object map、morphism map、comparison functor 与 chosen datum 均有显式定义。最新探针另确认
  `WalkingIdempotent.imageDesc`、`regularDiagram` 与 `SingleObj.submonoidProperty` 无
  `sorryAx`；`PseudoPullback.graph` 的 `sorryAx` 仅经显式 object/map 上附着的 Prop proof
  fields 进入；based inertia map、naturality iso 与 pseudo-pullback square 的 source
  inspection 同样确认 underlying functor、identity comparison arrows 与 cone legs 均为显式
  payload，`sorryAx` 只经 proof-valued fields 进入。
- 最新 axiom probe 进一步覆盖 `FiberedCategoryOver.Inertia.map`、`forget`、
  `identitySection` 与 `BasedCategory.PseudoPullback.FstFiber.toFiber`；四者的非 Prop
  object/map payload 均为显式 assembly，报告的 `sorryAx` 分别来自
  strongly-cartesian preservation、functor laws 与 equivalence/coherence proof fields。
- 最新 inertia axiom probe 还覆盖 ordinary 的 `mapNatTrans` / `homFunctor`、based 与 fibred
  的 `map₂` / `mapFunctor`，以及各层 `pseudofunctor`、
  `BasedCategory.RelativeInertia.toInertia.naturalityIso` 与
  `BasedCategory.RelativeInertia.Square.cone`。所有报告均为
  `propext`、`Classical.choice`、`Quot.sound`、`sorryAx`；component arrow 与全部
  pseudofunctor action 均显式，`sorryAx` 仅经 naturality、verticality、cartesian
  preservation、whiskering 与 coherence 等 Prop 字段进入。
- 最新 cospan-modification axiom probe 覆盖 generic
  `CospanTransform.Hom.mk` / `Hom.map` / `mapFunctor`、explicit based
  `PseudoPullback.map₂` / `map.homFunctor`，以及 locally-induced /
  full-subbicategory 两层的 `map₂` / `map.homFunctor`。报告同为 `propext`、`Classical.choice`、
  `Quot.sound`、`sorryAx`；三端 component、pseudofunctor action、induced 2-cell 与
  functor object/map 数据均显式，`sorryAx` 只经 modification naturality、verticality、
  functor law、property preservation 与 projection coherence 等 Prop 字段进入。
- 本轮 axiom probe 覆盖 generic `mapDescentDataObj`、`mapDescentData`、
  `toDescentDataCompMapDescentDataIso`、`pullFunctorCompMapDescentDataIso` 及 bundled
  `FiberedCategoryOver.Indexed.functor`、`descentDataFunctor` 和两个 comparison iso；报告均为
  `propext`、`Classical.choice`、`Quot.sound`、`sorryAx`。源码逐字段复核确认 component
  objects、overlap maps、morphism maps 与 iso components 显式；`sorryAx` 仅经 descent
  laws、functor laws、naturality、coherence 与 inverse laws 等 Prop 字段进入。
- 最新 axiom probe 还覆盖 `presheafHomPostcomp`、`presheafHomPrecomp`、
  `presheafHomMapEndpoints`、`presheafHomFunctor`、`presheafHomCongrIso`、
  `StrongTrans.presheafHomMap` / `presheafHomNatTrans`，以及 based/fibred owners
  `BasedNatTrans.fiber`、`BasedCategory.fiberFunctor`、`BasedNatIso.fiber`、
  `FiberedCategoryOver.fiberNatTrans`、`fiberHomFunctor`、`fiberFunctorIso`；报告同为
  `propext`、`Classical.choice`、`Quot.sound`、`sorryAx`。各 functor/NatTrans/iso 的
  object、map、component、hom 与 inv 数据均显式，`sorryAx` 只经 naturality、functor
  laws、coherence 与 inverse laws 等 Prop 字段进入；临时 `#print axioms` 探针已全部移除。
- 2026-07-26 的 equivalence-owner probe 另覆盖
  `Functor.MappingPath.inclusionEquivalence`、
  `BasedCategory.PseudoPullback.graph.equivalence` /
  `BasedCategory.PseudoPullback.swap.equivalence`、两层 lifted swap、ordinary/groupoid Yoneda evaluation 及
  representable-elements-over-base equivalence。基础 graph/swap/mapping-path 的 inverse
  与 component 数据显式；Yoneda/representable owners 的 inverse 明确停留在命名 choice
  boundary。相关 11 个中性文件逐一 `lake lean` exit 0。
- 中性 `CategoryTheory` 模块反向导入 `Chap04` 为 0，Chap04 下二级 Lean support 文件为 0；
  新中性模块中的真实 `axiom`、`by sorry`、`:= by` 均为 0，`git diff --check` 通过。
- 本轮完整 inertia 链、`4_34_2_3` facade、三个修正后的 two-fibre-product facade、
  `CategoryTheory.lean` 与 `Chap04.lean` 均以 `lake lean <file>` exit 0；只有
  STATEMENT 阶段预期的 `sorry` warnings。按用户边界没有运行 Chap08 或其他下游编译。
- 本轮新增的 bicategorical cospan、explicit based pseudo-pullback、
  locally-induced two-fibre-product、property-selected two-fibre-product 四个中性 leaf
  及 `Definition_4_31_2`、`Lemma_4_35_7` 两个 facade 均以 `lake lean <file>` exit 0；
  聚合入口沿用相同轻量检查，且仍未运行 Chap08 或其他下游编译。
- 代表性消费者 `Chap08/Definition_8_2_2.lean` 使用中性 chosen-cleavage API 后 exit 0。
  `Lemma_8_4_3` 路径仍先在 `Lemma_8_4_3_FiberedBase.lean` 的 full-subcategory equality
  transport 失败，位置早于新 `reindexMapIso` 调用；这是已记录的 consumer migration debt。
- 直接导入新 4.35 facade 的 `Chap08/Lemma_8_5_2.lean` 回归仍先在既有
  `Chap08/Definition_8_4_1.lean` 失败：缺少历史
  `Functor.fiberPseudofunctor`、`FiberedCategoryOver.strongTrans` 与
  `FibredCategoryMor.descentFunctor`。失败位置早于本轮 fibrewise/groupoid API 的使用，
  属于已记录的旧 owner 迁移债务，而非新 facade 的名称或类型回归。
- `Chap12/Definition_12_31_2.lean` 在历史 owner
  `SequentialProObjectMorphismRep` 处失败；该 richer API 不是 `Pro.SequentialHom` 的同义词，
  已记录为独立 consumer/owner reconciliation debt，本轮不增加虚假 compatibility alias。
- 先前 `Comma.lean`、`Pseudofunctor.lean`、`Bilimit.lean`、`PseudoPullback.lean`、
  `Transport.lean`、顶层 `Definition_4_31_2.lean` 与直接消费者
  `DiagonalBaseChange.lean` 的单文件验证仍由整章聚合回归覆盖。
- 2026-07-28 本轮新增/整理的 `Filtered/ModuloKernel.lean`、
  `Filtered/EssentiallyConstant/Representability.lean`、
  `ObjectProperty/FilteredColimitRestriction.lean`、`Pro/Sequential.lean`、
  `DottedArrow/Factorization/RightFactor/FiberComparison.lean` 与
  `Fibered/Inertia/Functoriality/Relative(/Pseudofunctor).lean` 均经直接或聚合
  `lake lean <file>` 检查；`CategoryTheory.lean` 和 `Chap04.lean` 均 exit 0。
  `Postcompose/Pseudofunctor/Basic.lean` 与其 target-hom modification leaf 也再次
  单文件通过。`git diff --check` 通过，相关新增中性 source 未发现 `by sorry`、`:= by`
  或真实 `axiom`；按本轮边界仍未运行 Chap08 或其他下游检查。
- 禁止使用 `lake build`。

## 2026-07-28：固定 base owner 与下沉 computation API

- `Bicategory.HomotopyCategory.quotient B` 现在显式接收其 ambient bicategory，并提供
  `quotient.{obj,map,map₂,mapId,mapComp}`。对任意 locally discrete target 的下沉由
  `lift.{obj,mkHom,fac,unique,quotient}` 拥有；一般 pseudofunctor 在 homotopy category
  上的 functoriality 由 `map.{obj,mkHom,quotient,id,comp}` 拥有，object-level factorization 则由
  `functorEquiv.{apply,symm_apply}` 暴露，避免下游展开 quotient 或 `Quotient.liftOn`。
- 离散 Grothendieck correspondence 的所有无值输入固定-base owner 统一采用位置参数
  `C`：`ofPresheaf C`、`toPresheaf C`、两侧 comparison、指定 quasi-inverse 和
  `Equivalence`。含 `F`、`X`、态射等实际值输入的 API 仍保持由输入推断 base，避免
  无意义的显式参数扩散。
- setoid fibrewise components 同样采用
  `componentsPresheaf.pseudofunctor C`、`componentsPresheaf C`、
  `components.pseudofunctor C`、`components C`；其 consumer-facing computation surface
  覆盖 represented object、represented map、`2`-cell、identity 与 composition
  comparison。`componentsPresheaf.obj` 补足了此前缺失的对象侧快捷化简。
- readable pseudo-pullback cones 的 normalization owner 现有
  `toPseudoConePseudofunctor_{obj,map,map₂,mapId,mapComp}`，locally induced 的 cone
  forgetful pseudofunctor 现明确写为 `forgetLocallyInduced.pseudofunctor f g`。bundled
  cospan inclusion 的 strict unit/composition comparison 也有可直接重写的 API；后者保留
  strictness 所给的 `eqToIso ((inclusion B).map_comp ψ φ)`，而不错误地伪装为 raw
  `Iso.refl`。
- 这些 owner 都置于既有 `CategoryTheory/Bicategory/HomotopyCategory`、
  `Fibered/DiscreteFibration/PresheafEquivalence` 与 `Fibered/Setoids` 分层中；没有把
  通用基础设施放回 Chap04 façade，也没有新增兼容 alias。

## 2026-07-28：functor-bicategory 与 fibre transport 的下游接口

- functor bicategory 上的固定环境 owner 采用同一条边界规则：
  `Pseudofunctor.precomp D K` 显式给出不能由 `K` 恢复的共同 target，
  `Pseudofunctor.postcomp A K` 显式给出不能由 `K` 恢复的共同 source。所有 action、hom、
  comparison 与 pseudocone transport 的调用都迁移到位置参数，避免 private implementation
  和下游调用点反复写 named implicit pins。
- indexed-functor coherence 的零值 natural isomorphism 现在是
  `idCompNatIso u F G` 与 `compIdNatIso u F G`。source `2`-cell evaluation 另公开
  `evaluationMap₂_naturality`，使 downstream 可以直接重写 modification square，而不展开
  `evaluationMap₂` 的 record field。
- `Cospan.projectionDiagram B` 通过上述 canonical evaluation/precomposition owner 构造，
  并公开 vertex、arrow、`2`-cell、unit/composition comparison 及 component naturality 的
  formulas。它是 walking-cospan projections 的唯一中性 owner，不再让 pseudo-pullback
  consumers 重建这一 diagram。
- cleavage 层把 `reindexMap` 补成真正可计算的 fiber functor action，具有
  `reindexMap.{id,comp}` 以及 identity/composition/transport reindex isomorphism
  的 `.hom.app` / `.inv.app` API。chosen-cleavage 的
  `strongTransHom X Y`、cartesian-based 的
  `Indexed.homFunctor X Y`、descent 的 `Descent.Hom.functor A B a` 都显式给出零值
  owner 的固定 endpoints，并提供 map 的 modification、fiber component、underlying total
  component、identity 与 composition readout。
- 这些 additions 分别留在 `Bicategory/Pseudofunctor/Naturality`、
  `Bicategory/Limits/Cospan/Bundled/Projection`、`Fibered/Cleavage`、
  `Fibered/ChosenCleavage` 与 `Fibered/CartesianBasedFunctor` 的既有小叶中。聚合
  `CategoryTheory.lean` 和 `Chap04.lean` 均已 `lake lean` exit 0；没有运行下游章节。

## 2026-07-28：fraction model、postcomposition 与 Yoneda 的 concrete 下游接口

- `ColaxCostructuredArrow.postcompose` 保持 `postcompose K f`：固定
  pseudofunctor `K` 不能由 `f` 恢复，故是显式位置参数；所有内部 target-hom action 已消除
  `(K := K)` 式的强制 pin。`postcomposePseudofunctor` 另补
  `map_op_app` 与 `map_op_naturality`，让 client 直接读取 target `2`-cell action 的 component
  和 strong naturality，而不是改写回 private opposite implementation。
- Colax/Pseudo comma 的 `map_fst`、`map_snd` 位于 `Comma/Map` 两个对应 leaf，和 mathlib
  `Comma.map_fst` / `map_snd` 同层；它们保留 strict endpoint projection，而非构造冗余
  pseudonatural wrapper。DottedArrow 的 object、triangle、pasting、fiber-comparison 与
  equivalence API 也独立复核为足够，未加重复声明。
- left/right fraction colimit 都有 concrete `ColimitType` readout。左侧新增
  `homColimit.typeEquivTo L W X Y` 和 coprojection、fraction representative、inverse 三条
  computation theorem；它经已有 left-fraction quotient 与 localization comparison 构造，
  因而没有仿右侧引入不必要的 chosen fraction。右侧的 arbitrary-localization readout 仍使用
  命名 `fractionOfHom` 及其 specification，choice boundary 清晰。
- ordinary/lifted representability 已有 total-equivalence 的双向 transport，relative
  representability 及其 over-base 版本都有 equivalence endpoint；`InGroupoids.Pullback`
  补齐 `fst_isStronglyCartesian`，与既有 `snd_isStronglyCartesian` 对称。现有
  categorical/pseudo-pullback map、projection、comparison、modification 与 indexed
  pseudofunctor calculation 链经静态复核已足以覆盖 Chap04 的高频用途。
- `Ind.limInclusionMap` 及其 identity/composition/component readout 公开了 presented
  ind-morphism 的 Yoneda-colimit realization；`Pro.SequentialHom` 的 refine/id/comp 公开
  reindex 和 level-map computation。Filtered essentially-constant 与 modulo-kernel 的
  choice boundary、universal property 和 dual API 已足够，不增加包装。
- bicategorical covariant representables 现在有 `precomp₂`、`precomposing₂` 和完整
  `Bicategory.coyoneda : Bᵒᵖ ⥤ᵖ B ⥤ᵖ Cat`，与 mathlib 的 `yoneda` 对偶。fibered/groupoid
  Yoneda 的 unit/counit naturality 带 `[reassoc]`，slice-to-identity 亦有 identity 与
  naturality readout；identity evaluation、chosen quasi-inverse、slice restriction 的 owner
  划分保持原有中性模块。
- 本轮针对新增源的静态扫描未见真实 `axiom`、`:= by` 或 `by sorry`。`LeftFractionColimit.lean`
  与 `Fibered/InGroupoids/Pullback.lean` 的轻量检查已通过；其他多个 target 在共享 Lake cache
  的大量并行进程下长期等待，已仅停止本轮自身的重复检查，待负载恢复后串行复跑。没有运行
  `lake build` 或下游章节检查。

## 2026-07-28：inertia `2`-cell 与 co-Grothendieck local action

- based inertia 的完整 pseudofunctor 数据并不缺少 `2`-cell action：
  `BasedCategory.Inertia.map₂` 与 `BasedCategory.Inertia.mapFunctor` 已是 source owner，
  `BasedCategory.Inertia.pseudofunctor` 直接以它们组装。ordinary `CategoryTheory.Inertia`
  则使用 `mapNatTrans` / `homFunctor`；relative pseudo-comma 版本及 Cartesian、Groupoids、
  Setoids 的 stable owner 都沿各自 action 给出 whiskering 与 coherence，故不应另造平行的
  `2`-cell wrapper。
- 真正的 consumer 缺口位于 based pseudofunctor 的 forgetful transport。它现在集中在
  `Fibered/Inertia/Functoriality/Computations`：
  `BasedCategory.Inertia.pseudofunctor.forget.naturality` 与
  `.naturality₂` 保留 `Pseudofunctor.id` action 和必要的 `eqToHom` transport，正好可作为
  downstream `StrongTrans` coherence 的重写接口，而非丢失 strictness 信息的 raw equality。
- groupoid-valued co-Grothendieck realization 此前有 object、map 与 `map₂` readout，却没有 public
  hom-category action。`CoGrothendieck.Map2` 现在给出 `map₂Over.{id,comp}`；
  `CoGrothendieck.Realization` 以同一 raw action 构造唯一的 `realizationHomFunctor`，并公开
  `realization.mapFunctor`、其 object/map computation 及 strict `realization.map.{id,comp}`。
  因此 client 无须展开 private `StrictPseudofunctorCore` 或重建 functor law。
- 这些声明留在既有 `CoGrothendieck/Map2` 与 `CoGrothendieck/Realization` 两个小叶中，分别承载
  raw modification algebra 和 realization owner；文件规模为 191 行与 245 行，没有把无关的
  pseudofunctor infrastructure 汇入 Chap04 façade。`CoGrothendieck` 的 `Basic`、`Map2`、
  `Computations`、`Realization` 和 aggregate 已分别通过 `lake lean`；本轮新增源的静态扫描未见
  真实 `axiom`、`:= by` 或 `by sorry`。

## 2026-07-28：bundled boundary 与 aggregate surface

- co-Grothendieck 的 client 不应了解 induced bicategory 的 `.hom` 实现细节。`toFibered.p`、
  `mapOver.{toBasedFunctor,toFunctor}` 将 bundled realization 的 base 与 functor boundary
  明确暴露；既有 raw `CoGrothendieck.map` object/map computation 仍是唯一的具体 formula owner，
  所以没有重复一层逐对象包装。
- `CategoricalPullback/Equivalences/Computations` 改为直接依赖 `Base`、`Legs`、`Swap`、
  `LeftDomain`、`RightDomain`，再由 `Equivalences` aggregate re-export。于是专题入口本身就带有
  base、legs、swap 与两个 domain transport 的 computation API，且消除了此前 leaf 反向 import
  parent aggregate 的分层问题。两文件均已通过 `lake lean`。
- `RightInternalHom` 的 canonical `uncurry_compTranspose` 只要求 braiding，使 Chap04
  的 composition-transpose recall 能直接消去 currying，而不重展定义；该小叶已通过 `lake lean`。
- 总 `CategoryTheory.lean` 的 import-closure 检查曾构建到本轮的 `CoGrothendieck`、
  `Inertia.Functoriality`、`CategoricalPullback.Equivalences` 与 postcomposition 模块，并暴露
  `Bicategory/Coyoneda.lean` 的独立 owner/scope 问题。该 leaf 现已修复并通过单叶检查；没有运行
  下游章节或完整 `lake build`。

## 2026-07-28：covariant Yoneda repair 与 universal-map computation reachability

- `Bicategory/Coyoneda` 中的 object-level representable core 与总 Yoneda embedding 原先复用了
  同名 private owner，导致隐私名称冲突；前者现统一为 `coyoneda₀Prelax` 与
  `coyoneda₀Map₂...`。文件同时显式开启 mathlib 的
  `CategoryTheory.Pseudofunctor.StrongTrans` scoped bicategory，并把 identity/composition
  comparison 的 naturality 写成两个私有 proof-law owner。因而 public `coyoneda₀`、`precomp₂`、
  `precomposing₂`、`coyoneda` 的 concrete action 不变，却不再依赖默认 tactic 隐式填充 coherence。
  `Coyoneda.lean` 已通过 `lake lean`。
- `PseudoPullback.MapCospan.Functoriality` 原有 identity、composition、projection 和 cell
  computation leaves 没有由任何标准上游入口完整导出。新增中性 aggregate
  `MapCospan/Functoriality/Computations`，仅 re-export 这些已有 owner；更高层
  `Bicategory/Limits/Transport` public-import 它，使 downstream transport client 可直接获得
  `mapCospan.id.iso` / `mapCospan.comp.iso` 的完整 projection 与 cell readout，而不需要知道 leaf
  路径或重建 pasting。aggregate 与 `Transport` 已通过 `lake lean`。
- 对 Chap04 高频 consumer 的复核没有发现应再新增的 chapter-facing wrapper：chosen-cleavage
  reindexing、cospan/pseudo-pullback modification、inertia、co-Grothendieck 和 right internal
  Hom 已各自有中性 owner。后续仅对真正需要三维/局部 opposite 语义的 target-action 做单独抽象，
  不以不正确的普通 pseudofunctor 包装它们。

## 2026-07-28：pseudo-comma leg transport 与 computation aggregates

- `PseudoComma.changeLegs` 现在是两个 pseudo comma leg 的中性 owner：对
  `α : F' ⟶ F` 左反变、对 `β : G ⟶ G'` 右协变。object、map、map₂、identity/composition
  comparison、pseudofunctor assembly 与 endpoint computation 分别放在
  `Comma/Pseudo/ChangeLegs` 的小叶中；下游可以只导入 data、assembly 或 computations。
  这取代了为每个 comma specialization 重复粘贴 endpoint-preserving transport 的做法。
- common target diagram 的 transport 不能由任意 StrongTrans 给出：左 leg 需要反向分量，右 leg
  需要正向分量。`PseudoComma.changeTarget F G (e : H ≌ K)` 因此只接受 equivalence，并使用
  `e.inv.precomp F` 与 `e.hom.precomp G`；它提供 object/map 和 `fst`/`snd` projection readout。
  该限制保留了数学上的方差，避免把不存在的 arbitrary-target map transformation 伪装为 API。
- `Transport.PseudoCone.Postcompose.Functoriality.Computations` 统一导出 universal
  diagram-map identity/composition 的逐顶点 formulas。`Bicategory.Limits.Transport` 直接导出它，
  所以标准 transport client 不再需要知道 `Identity/Components` 与
  `Composition/Components` 的深路径。
- `Cospan.Bundled.Map.Functoriality.Computations` 相应聚合 bundled cospan mapping 的
  identity/composition strong-transformation readout；`Bicategory.Limits.Cospan` 作为
  convenience entry point 直接导出它。两项都只改变 reachability，不新建重复的数学 owner。
- `ColaxCostructuredArrow.postcompose K f` 的 fixed-hom target-cell action 已由
  `postcomposePseudofunctor` 正确表达在 opposite hom-category 上。若要跨 target objects、
  `1`-cells 与 `2`-cells 打包为单一 action，需要 bicategory 的局部 `2`-cell dual `Cᶜᵒ`；
  当前 mathlib 没有此 canonical owner。普通 `Cᵒᵖ` 会同时反转 `1`-cells，语义不符，故明确
  不引入错误的全局 pseudofunctor 包装。
- `PseudoComma.ChangeLegs.Target`、`Comma`、`Cospan` 与 `Transport` 的 focused
  `lake lean` 检查均通过；随后 `lake lean CategoryTheory.lean` 的完整 import closure 也以
  exit 0 通过。没有运行 Chap04 的下游章节检查，也没有运行 `lake build`。

## 2026-07-28：ambient 参数边界与伪函子复合 coherence

- 无法由其他值参数唯一恢复的 ambient index 统一成为位置显式参数：
  `Pseudofunctor.mapPseudoPullbackCone.pseudofunctor f g H` 显式给出 source cospan 的两条腿；
  `PseudoPullbackCone.changeCospan.transformation.functor S f' g'` 及其 iso 版显式给出 target
  cospan 的两条腿；零值 bundled-cospan identity comparison 写为 `Cospan.mapIdentity B`。
  每项的 computation/bridge 调用均已随之迁移，因而 client 不再依赖预期类型或反复写
  `(f' := f')`、`(g' := g')`、`(B := B)` 之类的强制 pin。含有足以恢复 index 的实际
  cospan/cone/transformation 输入仍维持隐式推断，避免无意义地扩大参数表。
- 普通 `Pseudofunctor.comp` 的两种三重括号在 object、map、map₂ 上定义相同，但
  `mapId`/`mapComp` coherence record fields 不定义相等。因此中性 owner 不是 strict equality，
  而是 `Pseudofunctor.compAssoc`、`idComp`、`compId` 三个 `≌`。它们由 identity-component
  `StrongTrans` 和 canonical unitor naturality 具体组装；`Composition/Computations` 给出
  forward strong transformation、component、source-map naturality 和 inverse component 的
  直接 readout，避免 downstream 展开 pointwise-equivalence assembly。
- 这些 declarations 置于
  `Bicategory/Pseudofunctor/Composition/{Associativity,Identity,Computations}`，小的
  `Pseudofunctor.Composition` aggregate 是 canonical import；`Constructions` 作为宽兼容入口
  re-export 它，顶层 `CategoryTheory.lean` 也直接可见。相应 concrete data 是恒等
  `1`-morphism、unitors 与既有 `PointwiseEquivalence` owner；新 `sorryAx` 只来自
  StrongTrans law/coherence 与 computation propositions，而非 component 或 inverse data。
- 审计同时区分了尚未补的真正缺口：generic `PseudoComma.map` 没有参数
  pseudofunctor 的 sequential-action comparison，且因左右 leg 方差不能伪装成任意 target
  StrongTrans action；它目前仅有 equivalence-only 的 `changeTarget`。functor-bicategory 的
  连续 `precomp`/`postcomp` 以及 `ColaxCostructuredArrow.postcompose K` 的 target-
  `1`-morphism 连续作用也仍需专门的 action-level comparison。后两者可以复用本节的
  `compAssoc`/unitors；最后一项仍不能伪造为完整 global target pseudofunctor，因为局部
  `2`-cell opposite 尚无正确的 canonical owner。bundled cospan、pseudocone 与
  pseudo-pullback universal-map 已各有 identity/composition comparison，不重复建设。

## 2026-07-28：functor-bicategory 连续作用 coherence 与 explicit owner 收尾

- `Pseudofunctor.Precomposition` 现在提供
  `precompComposition D H K` 与 `precompIdentity B D`。前者方向为 direct action
  `precomp D (H.comp K)` 到 successive action
  `(precomp D K).comp (precomp D H)`，逐对象正是 `Pseudofunctor.compAssoc H K F`；
  后者逐对象为 `Pseudofunctor.idComp F`。由于 `precomp` 的 canonical owner 是
  `StrictPseudofunctor`，只有在 `StrongTrans` 与 `≌` 的边界使用必要的
  `.toPseudofunctor` projection，未制造 strict-equality wrapper。
- 对偶的 `Pseudofunctor.Postcomposition` 提供
  `postcompComposition A K L` 与 `postcompIdentity A B`。前者以
  `(Pseudofunctor.compAssoc F K L).symm` 从 direct action 到 successive action，后者以
  `Pseudofunctor.compId F` 从 identity action 到恒等作用；两者都包含真正的
  `StrongTrans` naturality，而非只有 objectwise equivalence。
- 两侧都把 factor-level naturality、forward/inverse strong-transformation component、
  pointwise equivalence 与 `≌` 分开命名，并按
  `Naturality/{Precomposition,Postcomposition}/Functoriality/{Composition,Identity}` 和
  `Computations/{Composition,Identity}` 放置。相应 `Functoriality.lean`、
  `Precomposition.lean`、`Postcomposition.lean` 和 `Naturality.lean` 聚合导出它们，普通
  consumer 不必知道深层 leaf 路径，focused consumer 也不必引入整棵 Naturality 树。
- explicit-owner 复核确认 `ColaxCostructuredArrow.postcompose` 的正确 public shape 是
  `postcompose K f`，而 private target-hom action 使用 `Implementation.targetHomMap K η`；不存在
  `postcompose (K := ...)` 的 forced-pin 调用。相同判据还覆盖
  `mapPseudoPullbackCone.pseudofunctor f g H`、`Cospan.mapIdentity B` 等不能从其他 public
  value 参数恢复 ambient index 的 owner。依赖输入本身足以恢复 index 的 projection API 保持
  推断，避免把实现细节扩散到所有调用点。
- 新 generic Composition、pre/postcomposition aggregates、关键 explicit-owner leaves 和
  顶层 `CategoryTheory.lean` 均已由本轮 `lake lean` exit 0 检查；没有运行 `lake build` 或
  Chap04 下游迁移检查。仍然真实未建模的是
  `ColaxCostructuredArrow.postcompose K` 沿 target `1`-morphism 的连续作用，以及需要局部
  `2`-cell opposite 的全局 target action；它们不能由这里的 functor-bicategory coherence
  伪装替代。

## 2026-07-28：BasedCategory action/equivalence 与 target-1-cell coherence 收尾

- `BasedCategory.precomposition Z F` 与 `BasedCategory.postcomposition X G` 现在都把无法由
  其余输入恢复的 consumer domain 作为位置显式参数。两者分别有 identity/composition
  computation，并在 `Equivalence/{Precomposition,Postcomposition}` 提供显式
  `QuasiInverse` 入口、`IsEquivalence` 入口和可由 typeclass search 使用的
  `Functor.IsEquivalence` instance。下游在改变 source 或 target 的 based-functor
  hom-category 时不必重建 quasi-inverse、unit 或 counit。
- `ColaxCostructuredArrow.postcompose K f` 的目标 `1`-morphism 连续作用已按真实方差补为
  pairwise coherence，而不是伪造为不存在的全局 target pseudofunctor：
  `postcomposeComposition K f g` 与 `postcomposeIdentity K X` 给出 direct action 到
  successive/identity action 的 pointwise equivalence。identity 的 `X` 与主 action 的 `K`
  都是位置显式参数，因为它们不能从其他 public 参数恢复。
- 该 pairwise action 的 `Component`、`Equivalence`、`Naturality`、`Basic`、`Computations`
  分叶放在 `CostructuredArrow/Postcompose/Pseudofunctor/Functoriality`。composition 与
  identity 均公开 forward `StrongTrans`、整体 `.hom`、component、source-map naturality、
  实际 unit/counit 的 readout；`mkOfAdjointifyUnit` 对 unit 的标准化不再被错误描述为只补
  Prop proof field。仍不增加 inverse-naturality wrapper，因为 generic pointwise-equivalence
  API 也不把它作为基本消费面。
- `Definition_4_32_1` 不再重复拥有 `toBase`、fiber action、over-identity constructor、
  quasi-inverse data、equivalence property 或 total/fiberwise transport proof。它直接导入
  `CategoryTheory.Fibered.BasedCategory`，保留 `CategoryOver` 与教材术语
  `EquivalenceOverBase` / `IsEquivalenceOverBase` 的 thin bridge。为保持历史 source proof
  的计算方向，中性 `QuasiInverse` 同时提供默认的 counit-preserving `toEquivalence` 与
  unit-preserving `toEquivalencePreservingUnit`；后者只由旧教材 spelling 选择，避免悄然
  改变 `toEquivalence.unit` / `.counit` 的语义。
- focused `lake lean` 已通过 `BasedCategory/Equivalence/Bicategorical.lean`、
  `Chap04/Definition_4_32_1.lean`、costructured-arrow 的 composition/identity equivalence、
  functoriality computations 与 `Postcompose/Pseudofunctor.lean`。未运行 `lake build`；历史
  下游文件的全量机械迁移仍明确不在本轮验收范围内。

## 2026-07-30：data safety、canonical owners 与整章回归

- 四处把 Prop 证明债务误当 concrete data 的边界已修正：`FiniteNonempty` 不再用默认
  `sorry` 字段生成选定对象；sequential pro-system 以 `quotientToHom_bijective` 暴露商到
  Hom 的性质而不从 `sorry` 选择逆；filtered-colimit restriction 不再选择未证明的等价；
  saturated multiplicative system 的反向推论由 theorem 表达，不再注册成可能循环的 instance。
  `CommonSuccessor`、`FiniteInitialFinalReduction` 与 fraction `CommSqLift` 则保持
  `Nonempty`/存在性接口，因为原数学内容本来就是存在命题；没有为了“可计算”而制造任意
  public choice datum。
- slice 上 discrete-fibration fiber 的通用 API 已归入
  `CategoryTheory.Fibered.DiscreteFibration.Over`，dotted-arrow 与相关 root aggregate 直接导出
  中性 owner。Chap08、Chap14 等代表性消费者改为直接 import ReasLib leaf，不再经 Chap04
  取得基础设施；`ReasLib` 中对 `stacks_project.Chap*` 的反向 import 扫描为 0。
- monoidal 可逆对象统一由
  `MonoidalCategory.isInvertibleObject : ObjectProperty C` 拥有，配套 `_iff`、inverse、tensor、
  unit、iso transport、functor map 与 instances。ringed site/space 的 Picard API 只 specialization
  该 property；旧平行 owner 已删除，Chap18/Chap31 消费者均改用 canonical predicate。
- `Bicategory.IsBiterminal` 现同时提供 `ObjectProperty`、equivalence transport、
  `isBiterminal_iff_existsUnique_hom₂` 与任意两个 biterminal objects 的 nonempty equivalence。
  fraction equality 增加 pairwise comparison API；right-fraction finite-limit specialization 独立成
  leaf。它们分别服务通用 bicategory 与 localization 下游，而不是留在标签文件的巨型 statement。
- universe-independent 层新增 `Functor.asSmall` / `asSmallMap` / `asSmallMapIso`，以及
  `CatCommSqOver.resize`、`Resized.IsBilimit`、comparison-is-equivalence criterion 和同宇宙 bridge。
  四个新增 concrete data owners 的 `#print axioms` 仅报告 `propext`、`Classical.choice`、
  `Quot.sound`，不含 `sorryAx`；statement-stage `sorryAx` 只留在 Prop-valued law/criterion。
- weak filtered API 已按 owner namespace 改名为
  `HasSpanCocones.existsCommonSuccessor`、`toHasCommonSuccessors`，以及
  `ConnectedComponents.component.hasSpanCocones`、`isEmpty_or_nonempty_components`、
  `componentIsFiltered` / `componentIsFilteredOfPostcomposition`。旧 snake_case 名称扫描为 0，
  Chap04 recalls 与 Chap10 的直接引用已迁移。
- source facade 已补齐 typed recalls，并把关键 ReasLib owners 标注到完整 source label：覆盖 Pro、
  Sequential、EssentiallyConstant、ObjwiseIsoLift、Embedding、StronglyCartesian、Criteria、
  Composition、AdjointFactorization、TwoYoneda、Adjunction、inertia、relative representability、
  representable elements、invertible/Picard 等。Chap04 当前 266/266 个 Lean 主文件均含
  `@[stacks]`；真实 `axiom`、`:= by sorry` 与 ReasLib 反向章节依赖均为 0。
- import visibility 的最终回归发现并修复两处真实缺口：Lemma 4.35.7 直接导入定义
  `FiberedCategoryOver.Groupoids` 的 `Groupoids.Basic`；diagonal-base-change `OverBase` 直接导入
  common-base equivalence owner，而该 owner 公开导入 `CategoryTheory.EqToHom` 以合法暴露透明
  `eqToIso` 数据。随后 `lake lean stacks_project/Chap04.lean` 完整通过（2518/2518）。
- `lake lean ReasLib/CategoryTheory.lean` 的全根检查已执行且退出 1；它成功越过本轮新增/修改的
  Pro、filtered、invertible、biterminal、resize、dotted-arrow 等 leaves，但被工作树中其他模块的
  既有错误阻塞，例如 `Preadditive/Opposite.lean` 的语法错误、
  `Abelian/CohomologicalDimension.lean` 的缺失 API、`Adjunction/Derived/Pointwise.lean` 的 private
  owner 可见性错误。根检查报告中的两个 Chap04 相邻 import 缺口已如上一项修复并分别通过；
  未并发运行或执行 `lake build`，也未为取得绿色根聚合而修改这些范围外文件。

## 2026-07-31：typed recall、owner instances 与模块边界收口

- 全章 266 个主文件的 `@[stacks]` recall 已逐项改为完整 term/type 检查。通用性质 witness
  `IsLimit`、`IsColimit`、`IsInitial`、`IsTerminal` 保持其真实 `Type` universe，不再错误写成
  `Prop`；双范畴 `Equivalence`、函子恒等 `𝟭`、categorical pullback scope 与 heterogeneous
  based morphism 均在 canonical owner 层消歧。完整 `lake lean stacks_project/Chap04.lean`
  通过（2606/2606，exit 0）。
- `FiniteInitialFinalReduction` 的 `indexCategory`、`indexFinite`、`initial`、`final` bracket
  projections 直接注册为全局 instances。下游由 `R` 自动获得 `SmallCategory R.index`、
  `FinCategory R.index`、`R.functor.Initial` 与 `R.functor.Final`；没有增加 projection wrapper，
  `Lemma_4_18_1` 也不再需要 `letI` 或手动 instance pin。
- strictification 分成 universe-polymorphic over-base owner 与 saturated same-owner
  bicategorical equivalence；普通 fibred categories 和 groupoid-fibred categories 分别以
  `Functor.IsFibered.existsSplitModel`、
  `Functor.IsFibered.InGroupoids.existsSplitModel` 为主入口。两者以及 fibrewise components
  pseudofunctor、setoid component pullback theorem 已在 ReasLib owner 处标注完整 source
  label，并由 owner-side `#check` 固定 public signature。
- `Bicategory.Equivalence`、relative-inertia comparison 与 groupoid diagonal API 重新落入各自
  namespace；relative representability 的长 declaration 名收敛到 owner namespace 下的
  `sections_iff_pairwisePullbacks`、`diag_iff_pairwisePullbacks`、`diag_tfae`。SingleObj、Pro、
  cleavage、pseudo-pullback、dotted-arrow、fibered category-over 等聚合/leaf 模块按数学职责
  拆分，Chap04 不再直接 import 项目内 catch-all `*.Basic`。
- ReasLib Lean 源对 `stacks_project.Chap*` 的反向 import 为 0；Chap04 唯一剩余 local instance
  是 `Lemma_4_26_2` 中与 owner 同步且有明确 universe/definitional-equality 说明的
  `Cardinal.fact_isRegular_aleph0`。`git diff --check` 通过；本轮只运行目标文件与整章的
  `lake lean`，未运行 `lake build`。

## 2026-07-31：ReasLib 复用边界、对偶 API 与参数收敛

- `CategoryTheory.BasedCategory.PseudoPullback.mkIso` 现在只要求 forward component 的
  `IsHomLift` instance。逆向 lift 由 `IsHomLift.inv_lift_inv` 自动推出；因此构造器、逆律和
  六个 projection computation theorem 不再把同一数学事实重复作为 `[inv_fst]`、`[inv_snd]`
  强制参数。这个接口把“给出正向兼容的三个同构”作为唯一数据入口，适合后续
  functoriality、symmetry、inertia 和 graph 的复用。
- `CategoryTheory.Functor.Fiber.isoMk` 同样只保留 forward vertical instance。这里 inverse
  morphism 是由 ambient `Iso` 的数据和 canonical lift instance 确定的，不再让调用者重建
  一个局部 `letI`；并补出 `isoMk_hom_val` 与 `isoMk_inv_val`，下游可以直接读取底层纤维态射，
  不必展开 `Fiber` 的 subtype 表示。这两处重构都保持对象层面的数学含义不变，只减少了
  proof-side 参数噪声。
- `CategoryTheory.Pseudofunctor.StrongTrans` 增加 scoped 的 canonical category owner，Chap04
  递归依赖中的 28 个叶模块直接 import 该 owner；纯重复的 local category pair 已清除，只有
  为 definitional equality 服务的命名 pin 保留。这样下游可以 import 一个稳定的 ReasLib leaf，
  不需要知道某个章节文件如何拼装强变换范畴。
- `CategoryTheory.Limits.ChangeOfIndex` 补齐 `colimitPreNat`/`colimitPreNat_app`，与已有的
  `limitPreNat` 成对；comparison 的 `∃!` API 分别标记 `002K`、`002L`。`Ind` owner 暴露
  `limInclusionIso`、`yonedaInclusionIso` 及其 hom/inv 计算，替代原先只在一个 equivalence
  内部可见的局部 `let`。`Functor.Final` 则同时提供 `Final` 与 `Initial` 的 canonical
  conclusion，避免下游手写 `op` 方向转换。
- `SequentialHom` 使用命名的 `SequentialHom.setoid` 与 `SequentialHom.Quotient`。商的
  concrete carrier 不再以匿名 `_root_.Quotient (inferInstance)` 暴露，后续的
  `quotientToHom`、spec 与 bijectivity 可按 namespace 逐项导入和重用。
- 本轮新增/整理的 owner 均在定义文件尾放置 `#check`，并在有明确 Stacks 对应项时把 tag 放在
  数学 owner 而非 source wrapper 上（Horizontal、Exactness、Thin、filtered essential constancy、
  cleavage/reindex、strongly-cartesian、discrete-fibration、SingleObj/Ore 等）。没有为仅仅
  通过编译的别名制造额外 public declaration。
- 继续为高频 owner 补上直接入口检查：`Functor.QuasiInverse`、`objwiseIsoLift`、
  `Functor.IsDiscreteFibration`、`MorphismProperty.saturation` 以及纤维化 relative inertia
  的对象/投影 API。检查只固定 public signature，不引入额外参数或 proof wrapper。
- `FiberwiseEquivalence` 的 faithful/full-faithful/equivalence criteria 与选定 cleavage
  `FiberedCategoryOver.Action` 的 indexed-functor、naturality、restricted-map、identity、
  composition 入口也在 owner 文件末尾补齐 `#check`；这些检查已分别以直接 `lake env lean`
  通过，确保下游不必依赖章节 facade 才能发现签名。
- pseudo-pullback 的 object-property API 现在按性质进入
  `BasedCategory.isFiberedInSets.PseudoPullback`、
  `BasedCategory.isFiberedInSetoids.PseudoPullback` 与
  `BasedCategory.isFiberedInGroupoids.PseudoPullback`；其中 `ofCartesian`、
  `ofGroupoidTarget` 和 `isClosedUnder` 与已经简洁的 property-level `pseudoPullback`
  形成对称入口。底层 raw instance 则归入
  `BasedCategory.PseudoPullback.{Projection,Fst,Snd,Fiber}`。旧长名称已在全仓库引用中清零。

### statement 复用评级

本章 source statement 按“是否直接落到 canonical owner、是否保留原假设、下游是否能逐项消费”
评为三档：

| 等级 | 判据 | Chap04 例子 |
| --- | --- | --- |
| A：直接复用 | 结论就是 mathlib/ReasLib 的 canonical predicate、structure 或 universal API，source 只作 typed recall/bridge | `Functor.Final`、`IsExact`/`IsLeftExact`、`Groupoid.IsThin`、`NatTrans.hcomp` |
| B：薄桥接 | source 需要额外的计算方向或对偶入口，但数据字段、instance 和命名空间仍由 canonical owner 提供 | `PseudoPullback.mkIso`、`Functor.Fiber.isoMk`、`ChangeOfIndex`、`Ind`、`StrongTrans` |
| C：保留 source 语义 | 没有语义等价的现成 owner，或文本中的存在/选择边界本身是数学内容；只拆成原子 statement，不把它伪装成通用结构 | 章节中的选择性 recall、带 source-specific 假设的存在命题 |

评级时优先检查：对象与箭头方向是否一致、量词和 side condition 是否完整、class-shaped 参数是否
可由 typeclass 自动推出、concrete data 是否被 `sorry`/`Exists` 隐藏、以及 downstream 是否能从
`_spec`/`_iff`/`*_apply`/projection API 读取所需信息。若一个 statement 需要调用者重复提供由
canonical instance 唯一决定的 proof，它至少是 B-，应继续收敛；若只能通过弱化假设来套用现成定理，
则保持 source-faithful C，不把“复用”误当作语义漂移。

- 选择边界仍刻意保留：`AssociatedSets.toAssociatedSets` 的全局逆需要代表元选择，当前以存在性、
  instance 和 forward data 为 owner；没有凭 `sorry` 制造一个 public inverse datum。这符合
  “concrete data 显式、Prop proof 可延期”的库集成规则。
- 递归闭包中的内部聚合依赖已系统收窄：`Groupoids.TwoYoneda` 改用
  `BasedCategory.Basic/Fiber/Equivalence.Bicategorical`，fibered equivalence 改用对应的
  `Basic/Fiber/Equivalence` 叶，`RepresentablePresheaf.Elements` 改用
  `DiscreteFibration.PresheafEquivalence.Equivalence`；inertia、diagonal-comparison equivalence、
  graph equivalence、presheaf equivalence、pseudo-pullback construction/pseudofunctor、
  presheaf conversion、setoid closure、adjoint factorization 与 full-sub-bicategory basic
  也都改为直接导入其数据 owner。`FiberwiseEquivalence` 只依赖 `CategoryOver.Fiber`；
  `Strictification` 只依赖 `CategoryOver.Bicategory`，并把实际使用
  `Functor.toPseudofunctor'` 的 Mathlib `LocallyDiscrete` owner 显式列出；选定 cleavage 的
  `FiberedCategoryOver.Action` 也只导入 `CategoryOver.Fiber`。收窄过程中暴露的 `BasedNatIso`、
  `QuasiInverse` 和 `Pseudofunctor.mapEquivalence` 隐式依赖已回填到真正消费它们的 leaf，未
  恢复上层聚合导入；无实际用途的 `Pseudofunctor.StrongTrans` scope 同时清除。兼容性聚合
  入口仍保留给外部调用者。
- 最终静态结果：旧 `mkIso` inverse-parameter/helper 调用扫描为 0；ReasLib 的 Lean import
  对 `stacks_project.Chap*` 扫描为 0；Chap04 仅剩 `Lemma_4_26_2` 的 `Cardinal.fact_isRegular_aleph0`
  局部 instance，且有明确的 universe/definitional-equality 理由；`git diff --check` 通过。
  Chap04 的 266 个 Lean 主文件均同时具备 `module`、`StacksCheckRecall` import 与 `@[stacks]`
  标签；Sets/Setoids 旧长名称扫描也为 0。
  串行 `lake lean stacks_project/Chap04.lean` 完整通过（本轮最新依赖图为 2483/2483，exit 0）。

## 2026-07-31：CamelCase 叶名与 owner namespace 收敛

- 本轮按“每个 `_`/`.` 分段中的大写语义边界不超过 2--3 个”审计，而不是按完整限定名的
  字符总数机械缩写。`FiberedCategoryOver`、`PseudoPullbackCone`、`StronglyCartesian`、
  `RightInternalHom` 等稳定数学对象保留原名；只有重复把构造、方向、性质和表示层串在一个
  叶名中的声明才迁移。
- 有限极限/余极限 criteria 现在由 `Limits.HasFiniteLimits` 与
  `Limits.HasFiniteColimits` 拥有：`tfae`、`iff_has...`。exactness criteria 相应进入
  `leftExactFunctor`、`rightExactFunctor` namespace；filtered Type-colimit criteria 进入
  `Limits.Types.FilteredColimit`（componentwise 版本进入 `.Componentwise`），并把显式
  equalization 假设明确命名为 `_of_postcomposition`。
- strictification 的 universe boundary 不再出现在叶名 `...ModelOverBase` 中：普通和 groupoid
  版本分别按 `Functor.IsFibered[.InGroupoids].Strictification.OverBase` 与 bundled
  `FiberedCategoryOver[.Groupoids].Strictification.OverBase` 分层；同-owner bicategorical
  入口留在 `Strictification`。伪拉回、groupoid-presheaf projection、cleavage pseudofunctor
  与 2-Yoneda comparison 同样改为 `Pith.cone.*`、
  `groupoidPresheafProjection.inGroupoids`、`toPseudofunctor.isGroupoidValued`、
  `splitToOriginal.*`。
- Yoneda evaluation 的计算和选择边界分别归入
  `FiberedCategoryOver.YonedaSlice.evaluation`、`.equivalence`、
  canonical `BasedCategory.Yoneda.Identity.fiberObj`、`.QuasiInverse.functor`；slice comparison 的 quasi-inverse 入口为
  `.QuasiInverse.sliceIso`。这使 unit/counit 的 concrete `Iso` 与其 naturality/spec
  lemmas 可以按 owner 独立导入，而不保留旧 flat alias。
- 单对象 reconstruction 采用 `SingleObj.Reconstruction.toEnd`，避免 `SingleObj.End` 对
  mathlib 的 `End` 类型产生遮蔽；其 unit/counit/equivalence API 为 `unitIso`、`counitIso`、
  `equivalence`、`isEquivalence`。单对象 groupoid 的 fiber/kernel comparison 归入
  `MonoidHom.KernelFiber`，主 data owner 压缩为 `toFiber`、`toKernel`、`unitIso`、
  `counitIso`、`equivalence`。
- `Functor.objwiseIsoLift` 现在拥有 `compIso`、`existsUnique`、`equivalence`、
  `isEquivalence`；adjunction criteria 分别由 `Adjunction.Exactness` 与
  `Adjunction.FullyFaithful` 持有。filtered colimit comparisons 增加显式 concrete data owner
  `AddCommGrpCat.colimitComparison`，surjectivity theorem 不再把该 owner 重复写进叶名。
- 所有上述迁移均删除旧 alias，并同步更新 ReasLib、Chap04 以及必要的跨章 recalls；owner
  文件保留直接 `#check`，concrete comparison 另以 `#print axioms` 审计。新声明没有引入
  non-Prop `sorry`、章节反向依赖或局部 notation/instance。
- 本轮已通过的 focused checks 包括 Finite、Exactness、Filtered Colimits、components
  pullback、groupoid projection、cleavage、pith、strictification、Two-Yoneda、Yoneda
  Basic/Slice/Collapse 与 Reconstruction。Objwise、kernel-fiber、FiniteNonempty、
  ColimitComparisons 的串行检查受工作树中已有高负载 Lean workers 影响，待队列空闲后继续；
  未运行 `lake build`。

## 2026-07-31：高频计算 API 的分层直接声明

- ordinary inertia 的直接计算入口为
  `CategoryTheory.Inertia.{map,mapNatTrans,homFunctor,mapNatIso}`；component 与 naturality
  位于 `mapNatTrans.{component,app,naturality}`，identity/composition comparison 分别由
  `Id.{app,iso}` 与 `Comp.{app,iso}` 持有。`pseudofunctor.*` 只负责结构投影。
- neutral relative-inertia diagonal 的投影由 `BasedFunctor.relativeDiagonal.{obj,map}` 持有；
  comparison 根为 `BasedFunctor.RelativeInertia.diagonalComparison`，其
  `diagonalComparison.{inverse,unitIso,counitIso,quasiInverse}` 分别拥有逆函子、unit、
  counit 和显式 quasi-inverse，`diagonalComparison.isEquivalence` 是 canonical instance。不存在额外的
  `Comparison` / `RelativeDiagonal` 大写 declaration 层。
- categorical-pullback reindexing 分成 `Reindex.explicit` 与 `Reindex.chosen` 两条边界，
  并在 `Cartesian`、`Comparison`、`Id`、`Comp` 子命名空间中提供 component/factorization/
  naturality API；这使显式 cleavage 与默认选择不会混在一个长名中。
- selected fiber strong-transformation hom API 现在由
  `strongTrans`、`strongTrans₂`、`strongTransMap`、`strongTransHom` 四个直接 datum owner
  承载；objectwise/underlying-value 计算位于 `.app.component(.val)` 与
  `strongTransHom.map.app.component(.val)`，旧 role-wrapper 和兼容名均已删除。
- raw pseudo-comma relative-inertia action 进入
  `RelativeInertia.PseudoComma.Action.{map,map₂,mapFunctor,mapIso}`；这把 square action、
  `2`-cell component、hom-functor 与 iso transport 分开，避免把较低层 action 强迫下游经由
  ordinary pseudofunctor projection 间接取得。
- relative-to-absolute comparison 由
  `RelativeInertia.toInertia.naturalityIso.{component,hom.app,inv.app}` 持有中性 based
  naturality，并由 `PseudoComma.toInertiaIso.{hom.app.underlying,inv.app.underlying,naturality}`
  提供 pseudo-comma specialization；不保留 flat compatibility alias。
- selected strong transformations expose `strongTrans` 的 `.app/.naturality/.id/.comp`、
  `strongTrans₂` 的 `.app/.naturality/.reindex/.ext/.id/.comp`，以及
  `strongTransMap`、`strongTransHom` 的 hom-category computation API；命名直接跟随 datum owner，
  不再经由大写角色梯子。
- selected fiber pseudofunctor calculations now live under
  `Functor.FiberPseudofunctor.{map,mapIso,mapIdOp,mapId,mapCompOp,mapComp,mapCompOp'}`；显式给定
  composite 使用 `mapCompOp'`，其 factorization 位于 `.hom/.inv.app.fac`。这与 choice-free
  `Cleavage.toPseudofunctor` 使用同一搜索形状。
- selected-cleavage morphism reindexing comparisons now live below the direct datum
  `FiberedCategoryOver.Reindex.mapIso`. Its lowercase `.hom`/`.inv` layers own the
  identity-over-base and cartesian-factorization laws, while `.mapNaturality` records the
  pseudofunctor-map presentation. The former role-wrapper and compatibility names were removed.
- selected-cleavage core data now lives directly under `Functor.Chosen` at
  `reindex`, `reindexObj`, `reindexMap`, `cartesianHom`, `cartesianFactor`, `verticalTarget`, and
  `verticalFactor`. Selected reindexing objects/maps, cartesian arrows and their universal
  factors, and vertical factorization each have a concrete owner; the former role-wrapper names
  were renamed rather than retained as aliases.
- fixed-owner relative-inertia projection data mirrors the neutral owner at
  `FiberedCategoryOver.RelativeInertia.{relativeDiagonal,diagonalComparison,
  diagonalComparison.inverse,diagonalComparisonEquivalence}`. Projection,
  strongly-cartesian-preservation, based/total-functor, object, automorphism, map, unit, and counit
  computations live below those lowercase data owners. The former uppercase role tree is not a
  compatibility surface.
- the groupoid-fibred fixed pseudo-pullback specialization follows the same direct hierarchy under
  `FiberedCategoryOver.Groupoids.RelativeInertia`; it keeps only the meaningful full-sub-bicategory
  specialization and does not introduce a parallel preservation wrapper.
- the absolute based-inertia `2`-cell action is now symmetric with the relative pseudo-comma
  action under `BasedCategory.Inertia.{map,map₂,mapFunctor,mapIso}`. Objectwise components,
  underlying natural transformations, whiskering, and map isomorphisms are searchable by role;
  earlier flat component and hom-functor spellings are not retained as compatibility aliases.
- the fibred-inertia specialization exposes
  `FiberedCategoryOver.Inertia.{map,map₂,mapFunctor,mapIso,mapIdIso,mapCompIso}`; its lowercase
  `strictPseudofunctor.*` / `pseudofunctor.*` declarations are packaging bridges, so a downstream
  proof can stay at the typed data owner for computations.
- relative-to-absolute naturality is grouped under
  `BasedCategory.RelativeInertia.toInertia.naturalityIso.{component,hom.app,inv.app}`; this is the
  preferred entry for the groupoid/setoid wrappers that repeatedly consume the identity-arrow
  components.
- architecture 导航新增上述入口，`4_34_2_3` 的 recall 使用
  `RelativeInertia.PseudoComma.Action.map₂.app`。本轮 API 均为带文档的直接声明，
  没有新增数据选择、proof script 或章节反向 import。
- 已通过单文件检查：inertia absolute/relative computations、diagonal comparison 的
  comparison/inverse/unit/counit/equivalence leaves、categorical-pullback reindex aggregate、
  relative action、chosen-cleavage strong-transformation/hom-functor，以及更新后的 Chap04
  recall；输出仅包含既有 `sorry` 警告。

## 2026-07-31：MapCospan 的 identity/composition 分层

- universal cospan-map 的根 owner 保持为 `mapCospan`；完整 presentation、唯一性与两个
  projection comparison 分别是 `.comparisonIso`、`.uniqueIso`、`.fstIso`、`.sndIso`。
  任意 vertex component 直接使用 `Pseudofunctor.StrongTrans.isoApp`，不保留无内容的
  `.componentIso` 包装。
- functorial action 进入 `mapCospan.functor`、`mapCospan.map₂`、`mapCospan.mapDiagramIso`、
  `mapCospan.functorIso`；identity 与 composition coherence 则严格按
  `mapCospan.id.*`、`mapCospan.comp.*` 分层，projection 计算沿相同 owner 提供。
  `mapCospan.comparison.map₂` 和 `mapCospan.map₂.{fst,snd,id,comp}` 是下游首选计算入口。
- 所有 MapCospan data-owner 叶已补直接 `#check`；003Q 只标注原始 source statement owner，
  派生 transport/comparison 不继承来源 tag。
  identity/composition/projection/computation 叶逐一串行检查通过。旧的平铺 CamelCase 名在
  ReasLib 与 Chap04 代码中已清零，未增加章节反向 import 或额外 local instance。

## 2026-07-31：纤维对象与 cospan action 的 owner 分层

- 离散纤维化的 category-of-elements 重构现在由
  `Functor.fiberObjectPresheaf` 统一拥有：evaluation、tautological unit、普通范畴同构与
  based strict isomorphism 分别是 `.evaluation`、`.unit`、`.isoCat`、`.basedStrictIso`；
  object/map/projection/inverse 计算沿相同 owner 进入子命名空间。私有构造只保留在
  `Implementation.evaluationMap` 与 `Implementation.unitMap`，下游无需依赖实现名。
- `ChangeCospan` 的 action API 不再把 owner、方向和 coherence 拼成平的 CamelCase 名：
  `changeCospan.fac`、`.map`、`.map₂`、`.mapId`、`.mapComp` 和
  `.pseudofunctor` 分别拥有 morphism、cell、identity、composition 及 pseudofunctor
  层；transformation/presentation/modification 入口继续位于
  `.transformation`、`.presentation`、`.modification`。`MapCospan` consumer 已同步迁移，
  全仓不再有旧的平铺 CamelCase action 名。
- 这些 owner 文件均有直接 `#check`；派生数据对象不复制 003Q source tag。公开声明仍只使用
  ambient category/typeclass 参数，未增加重复的显式 instance 或 local notation。对应
  `Hom`、identity/composition、pseudofunctor computations 与 `MapCospan` 叶均已串行
  `lake lean` 通过，输出仅为已有 proof placeholder 的 warning。

## 命名审计的剩余边界

- `FiberedCategoryOver`、`RelativeInertia`、`PseudoPullback`、`StronglyCartesian` 等是稳定的
  数学对象或性质名，不因字符长度机械缩写；它们在 owner path 中承担真实语义，而不是拼接
  实现细节。
- 同理，`FiniteInitialFinalReduction`、`CompatibleWithLeftTensoring`、
  `IsRightDualIso`/`IsLeftDualIso`、`IsFilteredModuloKernel`/`IsCofilteredModuloKernel` 和
  `HasFiniteConnectedLimits` 等是完整的 bundled object 或 property 名；缩短它们会丢失
  数学条件，故只分层其 companion API，不制造语义不透明的短别名。
- Groupoids/Setoids 的 typed inertia calculations 已收敛到
  `Inertia.{map,map₂,mapFunctor,mapIso,mapIdIso,mapCompIso}`；`strictPseudofunctor.*` 与
  `pseudofunctor.*` 仅保留结构桥。fixed-pullback specialization 仍需按 comparison owner
  独立审计，不能把 universe/群胚条件误混进通用 API。
- 新增 canonical owner 的 PascalCase 段均控制在 2--3 个语义边界以内；需要同时表达方向和
  表示层的事实现在使用 `Component`、`Total`、`SpecifiedComp` 等子 namespace，而不是继续
  延长单个叶名。

## 2026-07-31：投影闭包、square 与显式 cleavage reindexing

- relative-inertia square 的 data owner 直接位于
  `BasedCategory.RelativeInertia.Square.{toTarget,viaTarget,viaSource,comparisonIso,cone,
  cone.isBilimit}`；route computation 挂在各自的 `.obj/.aut/.hom`，comparison 公开
  objectwise `comparisonIso.app`、正反向 naturality、paired `IsHomLift` 与 based component
  readout；pseudo-pullback computation 挂在 `cone.{pt,fst,snd,iso}`。不保留只为缩短名称而
  存在的 `Route/Comparison/Bilimit` 大写层。
- projection 的 fibredness 先由中性 owner
  `RelativeInertia.Projection.Fibered.{ofCartesian,self}` 承担，再由
  `BasedCategory.Inertia.Projection.Fibered.self` 与
  `FiberedCategoryOver.RelativeInertia.Projection.Fibered.ofHom` 提供 specialization；这使
  statement 可以在性质层复用，而不必把 based/bundled instance 名当成数学定义。
- groupoid/setoid closure 分别归入
  `RelativeInertia.Projection.{Groupoids,Setoids}`、
  `RelativeInertia.Forget.Equivalence`，并为 based/bundled specialization 提供同构的
  `Projection.*` 路径。旧 flat projection owner 已迁移到
  `Projection.InGroupoids.ofCartesian`、`Projection.InSetoids.ofCartesian`，
  `forget_isEquivalence_iff_inSetoids` 等 flat 名已移除；typeclass instances 直接位于新 owner，
  仍由 inference 使用。
- generic explicit-cleavage reindexing 现在以
  `CartesianBasedFunctor.Reindex.mapIso` 和 `Reindex.natIso` 为中性上游 owner；方向性、自然性、
  共轭、复合与 pull-hom API 分别放在小写的 `.hom`、`.inv`、`.conjugation`、`.comp`、
  `.specifiedComp`、`.pullHom` 层。它同时覆盖 fiber/map/total 三种读出，避免
  selected-cleavage specialization 反向承担 generic 语义；下游可先使用该 owner，再按需进入
  `FiberedCategoryOver.Reindex.mapIso`。
- categorical-pullback 的 fiber comparison 现在有独立 owner 层：
  `Limits.CategoricalPullback.Fiber.{Forward,Reverse,Equivalence,Chosen}` 分别承载严格化、
  反向嵌入、unit/counit 与等价、以及 `IsFibered` specialization；其 indexed extension
  进一步归入 `CategoricalPullback.Indexed.{Explicit,Chosen,Canonical}`，并按
  `Comparison`、`Cartesian`、`Coherence`、`Map`、`Hom`、`Property` 拆分。这样下游可以只取
  一个 component/map/factorization API，而不用复用 `leftProjectionFiber...` 的整段长名。
- categorical-pullback 的 cleavage owner 现在按 `Cleavage.{Lift,Explicit,Chosen}` 分层；
  `Lift` 暴露 source/ambient arrow/component/strong-cartesian data，`Explicit` 暴露 induced
  cleavage 与 fibredness；`Chosen.reindex`、`Chosen.reindexObj`、`Chosen.reindexMap`、
  `Chosen.cartesianFactor` 直接暴露 selected functor、对象、映射与 factorization。
  这使下游可以在保持同一 selected cleavage 的前提下组合 fiber、indexed 和 reindex API。
- `ObjectProperty.FullSubcategory.Fiber` 的 restricted/ambient fiber comparison 现在按
  `Inclusion`、`Forget`、`Comparison.{Forward,Reverse,Unit,Counit}`、`Equivalence` 分层；
  `fiberToInverseImageCompInverseImageToFiberIso` 等历史拼接名只作兼容入口，避免把方向和
  identity comparison 同时编码在一个 declaration 名中。
- 以上 facade 都是对既有数学声明的 role-preserving alias，不改变对象、箭头方向、量词或
  fibred/groupoid/setoid 假设；因此 statement 复用评级仍为 A（canonical property/instance）
  或 B（仅补充 presentation/naturality bridge），没有用弱化假设换取命名复用。
- selected-cleavage coherence 进一步归到 `Functor.Cleavage.Reindex.compIsoApp`、
  `eqId.{isoApp,iso,compIsoApp}` 与 `specifiedCompIsoApp` 的 `.hom`、`.inv`、`.pentagon`、`.baseCongr` 和
  `.conjugation` API；`Functor.Chosen.verticalFactor.{id,comp}` 负责垂直因子。相应
  `fiberPseudofunctor` pullHom
  计算归入 `Functor.FiberPseudofunctor.pullHom.{postcompose,id,comp,map}`，避免把
  `mapCompOp'`、`cartesianHom` 和表示方向继续压进单一叶名。
- explicit/selected indexed-functor action 现在分别由
  `CartesianBasedFunctor.Indexed.{explicit,chosen}.functor` 拥有，cleavage-change 由
  `Functor.Cleavage.Indexed.comparison` 拥有；`app`、`naturality`、`mapHom`、`id`、`comp` 与
  `fiberwiseEquivalence` 都直接位于对应 datum owner 下。groupoid/setoid inertia specialization 同步
  以直接声明提供 `FiberedCategoryOver.{Groupoids,Setoids}.Inertia.Pseudofunctor` 的同构分层；bundled
  indexed actions、transformations 与 hom-functor 则统一归入 `FiberedCategoryOver.Indexed`
  的 `functor`、`cell`、`homFunctor` datum owner。
- stable-universe inertia 的 forget/identity-section 计算现在由
  `FiberedCategoryOver.Inertia.{forget,identitySection}` 持有，强变换由
  `forget.strongTrans` 与 `identitySection.strongTrans` 持有；其
  `pseudofunctor.{forget,identitySection}.naturality` 是包装层的自然性入口。扁平的
  identity-section / pseudofunctor 组合名不再是推荐 owner。
- Setoids 的 relative-inertia specialization 现在以直接声明镜像中性
  action/naturality/stable 层：
  `FiberedCategoryOver.Setoids.RelativeInertia.{toInertia,map,forget,identitySection}`
  分别拥有 relative-to-absolute map、square map、stable forget 与 identity section；
  `toInertia.naturalityIso.{hom,inv}` 负责两方向 component，
  `forget`、`identitySection`、`forget.equivalence` 负责 stable comparison，且没有
  `toInertia*`、`map*` 的 flat compatibility alias。Groupoids 的对应 facade 保持独立，
  不混入 Setoids owner。
- groupoid/setoid stable specializations 镜像同一层次：
  `FiberedCategoryOver.{Groupoids,Setoids}.Inertia.{forget,identitySection,
  forget.strongTrans,identitySection.strongTrans}`；setoid 的 canonical objectwise equivalence
  进入 `forget.pointwiseEquivalence`，pseudofunctor equivalence 进入
  `forget.pseudofunctorEquivalence`。这保留了 groupoid/setoid 假设作为 owner-level
  specialization，也显式区分 object 与 pseudofunctor 两个 equivalence 层次。map、
  section、projection/naturality computation 及 `*.StrongTrans` 现在都是
  这些路径下的直接声明；旧 flat `forget`/`identitySection`/`*StrongTrans` facade 不再保留。

## 2026-07-31：descent-data transport 的分层补全

- 指定 cleavage、selected cleavage、cleavage change 与 bundled fibred-category morphism 的
  descent-data action 分别归入 `CartesianBasedFunctor.Descent.{Explicit,Chosen}`、
  `Functor.Cleavage.Descent.Change` 与 `FiberedCategoryOver.Descent`。它们共享
  `Component`、`Map`、`Cell`、`Comparison`、`PullFunctor`、`Hom`、`Property`、`Id`、`Comp`
  等 role namespace，因此下游不再需要从 `descentDataFunctor_obj_hom_val` 一类拼接名中猜测
  owner、方向或 total-category presentation。
- `Comparison` 统一承载 canonical descent 的正反 component 和 total readout；
  `PullFunctor` 统一承载 indexing-family pullback comparison、naturality 和 coherent canonical
  square。full faithfulness、equivalence、prestack/stack invariance 均位于 `Property` 或 `Hom`
  下，避免把假设与结论重复编码在 declaration leaf 中。
- 新 facade 均为既有声明的带文档 alias，未改变 objects、morphisms、`2`-cells、cleavage 参数、
  量词或 theorem direction；旧 `descentData*` 长名仍保留，确保现有下游迁移可以渐进进行。
  三个 bundled leaves 与 explicit/selected/change/pull leaves 已逐文件 `lake env lean` 检查，
  输出仅为已有 statement-stage `sorry` 警告。

## 2026-07-31：长声明的最后一轮 owner 分层

- `CategoryTheory.LocallyInducedTwoFibreProduct` 的声明 namespace 已分为
  `CategoryTheory.LocallyInduced.TwoFibreProduct`，并在 `Pith` 下继续按
  `Pith.cone.{pt,fst,snd,iso,isBiterminal}` 分层。旧字符串只保留在稳定的模块路径中，
  没有建立旧 namespace alias；这使下游可以直接 import 原模块而使用短的数学 owner。
- Additive-group filtered colimit 的比较对象现在由 `AddCommGrpCat.colimitComparison` 拥有，
  其 surjectivity 结果是 `.surjective` 与 `.surjective_of_commonSuccessors`。兼容的 lift
  constructions 分别归入 `CompatibleAddCommGroupMaps`、`CompatibleAddCommGroupMapStructure`
  和 `CompatibleAdditionMapStructure`，不再把 source structure 重复写入 leaf 名。
- `SingleObj` 的 Ore/calculus 结果归入 `SingleObj.Calculus.{left,right}_iff_{oreSet,denominator}`，
  而 `submonoidProperty.{apply_iff,isMultiplicative,hasLeftCalculus,hasRightCalculus}` 只保留
  property owner。这个层次同时保留左/右方向和 opposite Ore 条件，避免用一个过长 theorem 名
  隐藏方向信息。
- representability slice API 现在是 `IsRepresentable.{iff_exists_equivalence,eq_equivalenceClosure}`
  与 `slice.isRepresentable`；setoid components、groupoid-valued cleavage 和 strictification
  也分别使用 `componentsPresheaf.isPullback_of_isBilimit`、
  `Functor.Cleavage.toPseudofunctor.isGroupoidValued`、`Strictification.OverBase.*`。
- `ConnectedComponents.component.{isFiltered,isFiltered_of_postcomposition}` 统一了实例与
  postcomposition 条件；exact-pairing round trips 进入
  `ExactPairing.tensorRightAdjunction.{tensorRightCoevaluation,tensorRightEvaluation,
  toExactPairing.*}`。这些改名只改变 owner path，不改变对象、方向、量词或 typeclass 假设。
- exact-pairing 的左右对偶唯一性按 `ExactPairing.{rightDualIso,leftDualIso}.*` 对称分层；
  Ind/Pro 的本质常值判据分别进入
  `IsFiltered.isEssentiallyConstant.iff_exists_yonedaIsoLim` 与
  `IsCofiltered.isEssentiallyConstant.iff_exists_limIsoYoneda`。每个 CamelCase segment 因而只
  表达一个稳定数学 owner，而方向与结论留在短 leaf 中。
- 上述 owner 文件均补有 source tag 与直接 `#check`。串行检查通过：SingleObj、filtered
  components、Monoidal comparison、Locally-induced Pith 及其 Chap04 consumers，以及完整
  `stacks_project/Chap04.lean`；输出仅为既有 `sorry` warnings。`git diff --check` 通过，且
  ReasLib 中没有 `import stacks_project.Chap*`。
- locality 扫描仅保留 `ColimitComparisons` 中注明 `search instability` 的 universe-smallness
  pin，以及 `Pro.lim`/`Pro.limHomEquiv` 中注明 `defeq pin` 的 smallification 实例；它们分别
  避免全局 `Small` 搜索竞争并固定 `Ind.lim` 的 chosen smallification。没有新增 local
  notation、无说明的 `letI`，或把可推断 ambient instance 重绑为显式数据的 `let`。
- concrete-data audit 的结果是：`#print axioms Pro.lim` 仅含
  `propext`、`Classical.choice`、`Quot.sound`；Pith cone 的 `sorryAx` 只沿着
  `PseudoPullbackCone` 的 Prop-valued coherence fields 继承，非-Prop 的 apex/maps 仍来自
  `LocallyInduced.TwoFibreProduct` canonical construction，并非占位数据。

## 2026-07-31：纤维比较与 fiber-class 计算入口

- `BasedCategory.PseudoPullback.FstFiber` 的 structured-arrow model 保持为 canonical
  owner；不把 `StructuredArrow` 再包装成第二个载体。两个 concrete functor 直接由
  `comparison` 与 `comparisonInverse` 拥有，object/map readout 分别收在 owner 的
  `.obj`、`.map` namespace。structured-arrow morphism 的内禀存在性、等式转换、构造与 Hom
  等价由通用 owner `StructuredArrow.{exists_hom_right_iff,comp_eq_iff_map_eq,homMkInv,
  homEquiv,homEquivInv}` 持有；`FstFiber.exists_hom_right_iff_map_eq` 只保留原文的
  groupoid-fibre specialization；
  unit/counit、quasi-inverse 与最终等价统一由
  `comparison.{unitIso,counitIso,quasiInverse,equivalence}` 拥有，不再保留扁平兼容入口。
- 这个分层严格保留 Lemma 4.42.1 的语义边界：`comparison`、unit/counit 与 equivalence
  需要且只需要 `pY` fibred in groupoids；`comparisonInverse`、其 readout、
  `comparisonInverse.obj.hom.isIso` 与 `comparisonInverse.obj.homIso` 不额外假定 `pY` 为
  groupoid fibration。Chap04 的 source-facing statement 仍保留原文给出的
  `pX` 与 `pY` 两个 groupoid-fibred 假设；ReasLib owner 只在可复用的通用层消去未使用假设。
- `Functor.fiberIsoClassPresheaf` 是一般 fibred functor 的 choice-independent
  isomorphism-class presheaf owner，object value 与任意 cleavage 的 represented-class
  restriction 分别在 `.obj`、`.map_mk`。cartesian map、automatic
  groupoid-target map、discrete-fiber comparison 与 equivalence-to-discrete comparison
  分别进入 `CartesianBasedFunctor.fiberIsoClassMap`、
  `BasedFunctor.fiberIsoClassMap`、
  `Functor.IsDiscreteFibration.fiberClassesIso`、
  `BasedFunctor.IsEquivalence.fiberClassesIso`；这些均为直接声明路径，
  下游不必把 construction、方向和 comparison representation 全部压在一个叶名中。
- 这些 role-preserving API 都有独立 docstring；`FstFiber` 与 fiber-class 的计算入口都是
  直接声明，不保留 alias。一般 presheaf construction 和 cartesian action 不附加 groupoid 条件；仅
  `GroupoidTarget` specialization 将 automatic cartesianness 所需的 target condition 放在
  正确 owner。五个 fiber-class leaves、四个 `FstFiber` leaves 及各自 aggregate 已由
  `lake env lean` 和 aggregate-import `#check` 复核，输出只含既有 statement-stage `sorry`
  warnings。
- 一般的 `BasedCategory.PseudoPullback.Fiber` 与上面的 fixed-first-fiber model 不混淆：
  前者比较“整个 based pseudo-pullback 的 `U`-fiber”和两个 source fiber 的 categorical
  pullback。actual-to-modeled 与 modeled-to-actual 两个 concrete functor 现在分别由
  `Fiber.comparison`、`Fiber.comparisonInverse` 拥有；unit/counit、quasi-inverse 与最终等价
  依次为 `comparison.{unitIso,counitIso,quasiInverse,equivalence}`。这避免
  `Forward`/`Reverse` 相对于哪一个 presentation 的方向歧义。
- 两腿投影只保留 `comparison.fstIso`、`comparison.sndIso` 作为 primitive natural-iso
  data；`comparison.equivalence.inverseFstIso`、`comparison.equivalence.inverseSndIso` 由
  `Iso.inverseCompIso` 统一派生，不再
  维护第二套 objectwise components、naturality 与严格 functor equality。Explicit/Chosen
  reindex 的 equivalence 与 indexed-equivalence 四个直接消费者均改为直接使用
  `Fiber.comparison`，并由串行 `lake lean` 检查通过；因此 packaged equivalence 不再被当作
  获取一个 functor 的中间包装。
- local Hom presheaf 的 chosen-cleavage specialization 现在以
  `Functor.LocalHom.Presheaf.{apply,Identity,ULift}` 暴露。identity-slice equivalence 与
  ULift restriction-down computation 分别是 `Identity.equiv` 和 `ULift.Restriction.down`，
  不再保留原 `localHomPresheaf*` 的兼容入口；这不复制 Mathlib 的 Hom-presheaf carrier，也不把
  specific cleavage 伪装成额外全局 typeclass。
- strict co-Grothendieck comparison 按实际 data owner 进入
  `Functor.SplitCleavage.CoGrothendieck.{functor,Projection,Component,Map,StrictIso}`。
  `StrictIso.Inv.{obj,map}` 保留 inverse 的 concrete computation，`functor`/`Projection.comm`
  保留 over-base data；因此 `toCoGrothendieckStrictIso` 的 construction、strictness 和 inverse
  direction 不再需要拼接到一个公共叶名中。
- explicit pseudo-pullback 到 ordinary categorical pullback 的比较按
  `BasedCategory.PseudoPullback.Comparison.functor`、`{fstBaseIso,sndBaseIso}`、
  `Property`、`Equivalence.{Right,Left}` 分层。deterministic comparison 与两条 base-leg
  natural isomorphism 不需要 fibredness；right/left equivalence 则分别准确要求第二/第一
  source projection fibred。反向 base-leg isomorphism 直接由
  `Equivalence.Left.Inverse.Base.{Fst,Snd}.iso` owner 给出，不会使下游误以为两个 choice-dependent equivalence
  是同一个 typeclass instance。

### 当前声明的复用评级

- **A（直接 canonical reuse）**：`SingleObj.submonoidProperty.isMultiplicative`、
  `submonoidProperty.has{Left,Right}Calculus`、`ConnectedComponents.component.isFiltered`、
  `Pro.lim`/`Ind.lim` 及所有 Mathlib recall。它们只暴露已有 class/constructor，不复制
  source packaging。
- **B（必要的数学 bridge）**：`SingleObj.Calculus.right/left_iff_*`、
  `AddCommGrpCat.colimitComparison.*`、`componentsPresheaf.isPullback_of_isBilimit`、
  `Functor.Cleavage.toPseudofunctor.isGroupoidValued`、Pith cone 的 component laws、以及
  exact-pairing/Ind-Pro 的 `_iff` 与 round-trip 结论。这些声明增加了真实的 representation
  或方向 bridge，但仍以 canonical owner 为输入和结论核心。
- **C（source-only）**：章节中的文字解释、例子和 presentation 注释继续留在 Chap04，
  仅通过带 tag 的 `#check` 连接到 A/B owner；本轮没有把一次性教学包装提升到 ReasLib。

## 2026-07-31：Category owner 与实例边界复核

- `StrongTrans` 的类别结构统一由 `Pseudofunctor.StrongTrans.categoryStructOwner` 和
  `Pseudofunctor.StrongTrans.homCategoryOwner` 提供。Transport、bilimit、pseudo-pullback
  和 costructured-arrow 文件不再重复安装相同的 `local instance`；跨 universe 的显式
  `Iso` 参数仍保留，但指向共享 owner。该改动不改变对象、箭头或 coherence statement，
  只是把可复用的 instance 放回 ReasLib 的直接 owner。
- `LocallyInduced.TwoFibreProduct` 的两个长 typeclass 名已下沉到
  `Projections.Has` 与 `Projections.IsDetected`。projection closure 的 canonical instances
  是 `homProperty.projections` 和 `homProperty.isDetected`，旧长名仅作为 reducible
  compatibility abbrev。下游的实例参数现在只重复“projection layer”这一数学角色，
  不再把底层 based pseudo-pullback 表示复制进每个 statement。
- `Pseudofunctor.mapAdjunctions` 新增 owner-scoped facade：对象/同态/二态射/同态函子分别为
  `.obj`、`.map`、`.map₂`、`.mapFunctor`，identity/composition comparison 分别为
  `.mapId.{appIso,iso}` 与 `.mapComp.{appIso,iso}`。这些是已有数据的 role-preserving
  aliases，旧 flat 名保留以支持渐进迁移；复用评级为 **A-**（直接复用既有 action 数据，
  只增加命名与层级 bridge）。
- 此轮 serial lightweight checks 覆盖了 StrongTrans owner consumers、locally induced
  two-fibre-product directory、CostructuredArrow modification leaves 和 MapAdjunctions
  owner leaf；输出仅有 statement-stage `sorry` 警告。没有运行 `lake build`，也没有让
  ReasLib 反向依赖 Chap04。

## 2026-07-31：Pseudofunctor category owners 的第二轮复核

- `Precomp`/`Postcomp` 的 composition 与 identity coherence 现在直接由
  `Pseudofunctor.{Precomp,Postcomp}.{Composition,Identity}` 持有。每条路径统一分为
  `naturality`、`strongTrans`、`pointwise`、`equivalence`，计算叶再使用相同 owner 的
  `app`、`hom`、`inv` 和 `naturality` 子路径；原 `precompComposition`、
  `postcompComposition`、`precompIdentity`、`postcompIdentity` 平铺名及 alias facade 均已删除。
  这保留 direct-action 与 successive-action 的方向和所有 unit/associator 数据，复用评级为
  **B**（真实 coherence bridge，而不是包装别名）。
- `PointwiseAdjunction` 的 component/constructor leaves 中，`ofAdjunction_rightApp`、
  `id_adj`、`comp_rightApp` 等旧叶名
  已分别进入 `ofAdjunction.{rightApp,adj,id,comp}`、`id.{rightApp,adj}`、
  `comp.{rightApp,adj}`；`Action.Modification` 则由 `mapAdj.modification` 与
  `mapAdj₂.{as,app_τl,app_τr,id,comp}` 持有。chosen adjunction 和 mate component 都仍是
  原始非-Prop 数据，未通过重新包装或额外 `letI` 隐藏。
- `PointwiseEquivalence` 四个叶子同步按 owner 分层：`app.{hom,inv,unit,counit}`、
  `inverse.naturalityIso`/`inverse.naturality`、`ofComponents.{unitIso,counitIso,invApp,unit,counit,app}`、
  `unitIso`/`counitIso`/`toEquivalence` 的 coherence 与 round-trip 子路径。根构造保持不变，
  下游只需导入对应 ReasLib leaf 即可取得 component、mate 或 equivalence API。
- 上述声明文件均保留直接 `#check`。逐文件 `lake -q lean ... -- -j 1` 已通过，输出仅为已有
  statement-stage `sorry` 警告；没有运行 `lake build`，也没有引入 Chap04 -> ReasLib 的反向依赖。

## 2026-07-31：Category owner 与参数层级第二轮复核

- `Pseudofunctor.Constructions.Constant` 保留 `const` 的五条 mathlib-style simp family，改为
  `const.{obj,map,map₂,mapId,mapComp,mapFunctor}`；它们的 shape 参数由 `a`、`f` 或 `η` 推出，
  不再强迫调用方重复传入 `J`。`constMap`、`constMap₂`、`constMapFunctor` 和
  `constDiagram.{obj,map,map₂,mapFunctor,mapId,mapComp}` 现在分别暴露 object/action/hom/
  comparison 计算，不能从 component 推出的 `J` 在 functor/diagram readout 中保持位置显式。
  `mapConst.{app,naturality}` 归入 mapped-constant owner；`constMap₂` 的 naturality equation
  仅作为 private construction law，避免把 proof implementation 伪装成公共数据。
  复用评级为 **B**：这些是一般 bicategory 中真实的 constant-diagram、varying-apex 和
  pseudofunctorial comparison 数据，且不依赖 Chap04；Mathlib 的 ordinary `Functor.const`
  不提供可直接替代的 bicategorical owner。
- `Pseudofunctor.Constructions.Adjunction` 的低层数据现位于 `Mapping`：
  `mapAdj.{object,hom,hom₂,hom.functor,mapIdIso,mapCompIso}` 分别拥有对象、mate、mate
  transformation、hom functor 与 identity/composition comparison。`Action` 只组装
  `mapAdj`，并在 `mapAdj.{obj,map,map₂,mapFunctor,mapId,mapComp,id,comp}` 下暴露计算。
  comparison component 统一使用 `.hom.τl/.hom.τr/.inv.τl/.inv.τr`；旧 flat 名与
  `Adjunction.Basic` 路径均未保留 alias。复用评级为 **A-**：实现直接复用 mathlib 对单个
  adjunction 的 `mapAdjunction`，只补足 mathlib 尚无的整个 `Adj` 双范畴上的伪函子作用。
- Evaluation、Precomp/Postcomp、PointwiseAdjunction、PointwiseEquivalence 与
  MapAdjunctions 的 aggregate 入口均以串行 `lake -q lean ... -- -j 1` 复核；新 owner 的
  直接 `#check` 均在定义文件末尾。检查输出仅有既有 `:= sorry` 警告；没有新增 `axiom`、
  `by sorry`、local instance 或 reverse import。

## 2026-07-31：Readable pseudopullback transport owner 复核

- 通用 readable transport 已统一归入 `Pseudofunctor.mapPseudoPullbackCone`：基础数据为
  `.pt/.fst/.snd/.iso.{hom,inv}`，与 generic pseudocone 的表示比较为
  `.presentation.{leftIso,rightIso,centerIso}`，态射与二态射为
  `.fac/.map/.map₂`。恒等、复合和总装分别由 `.mapId/.mapComp/.pseudofunctor` 持有；原先
  的平铺长名已删除，而非保留无数学内容的 alias。
- consumer-facing computation 已细分到实际投影，例如 `.map.apex`、`.map.{fstFac,sndFac}`、
  `.map₂.apex`、`.pseudofunctor.obj.iso.{hom,inv}` 与
  `.pseudofunctor.mapComp.{hom,inv}.apex`。presentation conjugation 的组件、naturality 和
  coherence 组装仍是单一实现，不在 readable 层复制第二套 transport 约定。
- locally induced 特化同步采用 `forgetLocallyInduced.{pt,fst,snd,iso,pseudofunctor}`；bilimit
  提升定理为 `forgetLocallyInduced.isBilimit`。只有无 cone value 的 pseudofunctor owner 保留
  显式 `f g`，其余 index 均从输入推断；检测条件仍是必要的显式数学假设。复用评级为 **B**：
  readable square、generic pseudocone 与 locally induced forgetting 之间提供真实表示桥和
  coherence，而不是 source-only wrapper。
- 全链目标文件按依赖顺序使用串行 `lake -q lean ... -- -j 1` 检查；未运行 `lake build`，
  未新增 local instance、local notation、真实 proof 或 ReasLib 对 Chap04 的反向依赖。

## 2026-07-31：Fiber certificate 与 bilimit equivalence owner 复核

- `Functor.Fiber.Hom.mk` 现在是固定 fiber 中由显式 `IsHomLift` certificate 构造箭头的低层
  owner。它直接构造 subtype，不通过 `Classical.choice` 或 proof placeholder 生成 map；
  `CartesianBasedFunctor.Reindex` 的 forward/inverse packaging 因而不再为
  `Functor.Fiber.homMk` 临时安装两个 verticality instance。复用评级为 **A-**：数学数据完全
  复用 mathlib 的 `Functor.Fiber` representation，只增加 ordinary-argument boundary。
- 强笛卡尔 lift 的显式证明比较归入
  `Functor.IsStronglyCartesian.DomainIso.ofBaseIso`，四条最小 readout 是
  `.hom_isHomLift`、`.inv_isHomLift`、`.hom_fac`、`.inv_fac`。原
  原来的双重 `Of` 平铺名已删除；adapter 直接向 mathlib typeclass-driven constructor
  传入两个 proof instance 实参，外围的 reindex 与 Yoneda slice consumer 也都直接传
  proof term，全链不再修改局部 instance 环境。复用评级为 **A-**。
- bilimit apex equivalence 的 whole-cone comparison 统一使用
  `apexEquivalence.{homComparisonIso,invComparisonIso}`；readable pseudopullback specialization
  再提供对称的 `homFstIso`、`homSndIso`、`invFstIso` 与 `invSndIso`。`hom`/`inv` 现在只作为
  单个 `Iso` 的 component leaf，不再同时承担 equivalence direction namespace，避免
  `hom...hom`/`inv...inv` 重复。复用评级为 **B**：generic universal-property owner 与
  walking-cospan projection readout 保持分层，未复制新的 apex 或 lift data。
- 上述两个底层 bridge、两个 consumers、generic bilimit equivalence 与 readable
  pseudopullback bilimit 均以串行 `lake -q lean ... -- -j 1` 通过；输出仅有 statement-stage
  `sorry` 警告。没有运行 `lake build`。

## 2026-07-31：Universal owner、ULift instance 与命名层级复核

- shape-independent universal property 已上移到
  `ColaxCostructuredArrow.IsUniversal.lift.{functor,comparisonIso,uniqueIso,id,comp}`；
  `PseudoCone` 与 `PseudoPullbackCone` 只提供透明 specialization。复用评级为 **A**：所有
  non-Prop choice 只有一个 generic owner，readable API 不重新选择 witness。
- `mapDiagram` 的 object、functor、modification、identity 和 composition API 统一在
  `mapDiagram.{comparisonIso,functor,map₂,id,comp}`。`mapCospan` 评级为 **B**：它保留真实的
  walking-cospan presentation/coherence bridge，但 comparison 与 projection readout 均透明，
  arbitrary component 直接复用 `StrongTrans.isoApp`。
- 离散纤维化的复合实例由 `Functor.IsDiscreteFibration.comp` 统一拥有。对象 universe 与
  对象/态射双 universe 的 category structure 现分别存入 `Cat.objULift`、`Cat.twoULift`；
  `Cat.{ObjULift,TwoULift}.{equiv,up,down}` 及两个 `down.isDiscreteFibration` 实例直接服务
  `Groupoids.base` 和 lifted slice。Fibered 子树不再安装 `uliftCategory`；该实例仍不全局化，
  因为 mathlib 明确记录了 preordered category 的 diamond 风险。
- readable 伪拉回锥的 normalization computations 已收拢为
  `toPseudoConePseudofunctor.{obj,map,map₂,mapId,mapComp,isBiequivalence}`；slice fiber 的 lift
  计算收拢为 `Over.fiberToHom.eq_comp_of_isHomLift`。两者均移除了整句式 flat CamelCase 名。
- 静态检查确认本轮 bilimit/costructured-arrow 树没有 local instance、local notation 或
  Chap04 反向 import；003Q 只出现在 source 主文件与两个精确 ReasLib owner。相关 generic
  aggregate、Bilimit、Transport、Groupoids diagonal 与 representable-over-base 均使用串行
  `lake -q lean ... -- -j 1` 通过，未运行 `lake build`。

## 2026-07-31：Categorical pullback 与 universe owner 复核

- pointwise categorical pullback 不再限定 identity base。`Pullback.Cone.functor`、
  `Pullback.Lift.functor` 与 `Pullback.equivalence` 统一支持任意 `u : C ⥤ D` 和
  `v : E ⥤ C`；对象公式使用 `v.obj`，重索引公式使用 `v.map`。unit/counit、fiber、map 与
  两个投影的 readout 分别进入 `Pullback.equivalence.{unitIsoApp,unitComponent,unit,
  counitComponent,counit}`、`Pullback.Lift.{Fiber,Hom,Fst,Snd}` owner，不保留旧 flat alias。
  `Pullback.Reindex.{mapIdIso,mapCompIso}` 采用 mathlib pseudofunctor constructor 所需的标准
  方向，chosen/explicit specialization 仅在其既有反向边界取 `.symm`。复用评级为 **A**：
  这是任意 indexed-functor cospan 的 pointwise universal property，Chap04 只是一个
  specialization。
- fibred specialization 分成 `Indexed.explicit`、`Indexed.chosen` 与 `Indexed.canonical`
  三层。前者显式依赖 cleavage，后两者只负责 canonical choice 与 fiber-pseudofunctor
  comparison；`Functor.Cleavage.CartesianHom.compIsHomLift` 成为 chosen cartesian lift 与
  vertical fiber map 复合的 reusable instance，删除了 reindex-map owner 内的临时 `letI`。
  复用评级为 **A-**：instance 由 cleavage 唯一确定，同时避免把竞争 choice 全局化。
- universe resizing 的 canonical data owner 已提升为 bundled `Cat`：`Cat.objULift` 用于
  `Groupoids.base`，`Cat.twoULift` 用于 `sliceLift.projection` 与 `sliceLiftToSlice`。
  `Cat.TwoULift.equiv` 透明复用 mathlib 的 `ULiftHomULiftCategory.equiv`，但下游不再暴露
  raw `ULiftHom (ULift _)` 的 category instance。四个旧的 local defeq pin 与项目自建长名
  `ULiftHomULiftCategory.down` 均已删除。复用评级为 **A**：非 Prop carrier、functor 与
  equivalence data 均由 canonical owner 明确给出，axiom audit 无 `sorryAx`。
- generic pullback aggregate、ULift、Lifted 与 OverBase 均按依赖顺序使用串行
  `nice -n 19 lake -q lean ... -- -j 1` 检查通过；输出仅有 statement-stage `sorry` 警告，
  没有运行 `lake build`，也没有新增 ReasLib 对 Chap04 的反向依赖。

## 2026-07-31：Inertia comparison、property owner 与 generic iso 复核

- ordinary inertia、based inertia 和 relative pseudo-comma action 的 identity/composition
  comparison 统一使用 `mapIdIso` / `mapCompIso`，component 读出位于 `.app`、
  `.app.{hom,inv}.underlying` 与 `.{hom,inv}.app`。ordinary component 的 commutativity 与
  naturality 是可复用细粒度定理；based verticality 是 private construction proof，不另设
  public facade。复用评级为 **A-**：三层共享同一数学词汇，同时只在确有需要的 based 层
  携带 verticality assembly。
- fibredness、sets/setoids/groupoids 遗忘不等式、cartesian-functor closure 与 relative
  representability closure 均移到性质 owner。关键路径包括
  `isFibered.isClosedUnderEquivalences`、`isFiberedInSets.le_isFiberedInGroupoids`、
  `FiberedCategoryOver.homProperty.PseudoPullback.isClosedUnder`，以及 ordinary/OverBase 对称的
  `homProperty.{isMultiplicative,BaseChange.isStable,Iso.isClosedUnder}`。复用评级为 **A-**：
  statement 未改变，但 typeclass facts 的发现路径现在由被证明的 property 决定。
- `BasedFunctor.PreservesStronglyCartesian.ofTargetInGroupoids`、
  `PseudoPullback.ComparisonIsoApp.{Hom,Inv}.isHomLift` 与
  `Functor.Cleavage.VerticalFactor.{Hom.isHomLift,fac,unique,isIso_ofStronglyCartesian}` 将
  construction、方向和性质拆到 namespace 层，单个叶名不再堆叠四到七个大写边界。
- Mathlib 的 `Bicategory.InducedBicategory.isoMk` 保持唯一 isomorphism data owner；ReasLib
  只补 generic `IsoMk.{Hom,Inv}.hom` 读出。Sets、Setoids、Groupoids 三套
  `isoOfBasedFunctorIso` 与六个重复 readout 已删除，复用评级为 **A**。
- 串行轻量检查覆盖 generic induced iso、Sets/Setoids/Groupoids Hom、fibred equivalence、
  locally-induced closure、relative representability ordinary/OverBase、cleavage reindex、
  product-slice `SourceSquare` 与 Chap04 inertia 边界。检查中发现并修复了
  `forgetLocallyInduced` 参数由 `obj` 改为 `baseObj` 后四个直接消费者的漂移；未运行
  `lake build`。

## 2026-07-31：Gerbe band 的跨章节 owner 复核

- automorphism abelianity 的可计算数学含义已上移为任意 groupoid fibration 上的
  `Functor.IsFibered.InGroupoids.Automorphism.IsAbelian.iff_sections`，不再依赖 stack/gerbe
  包装。`Band.Comparison` 保存 global additive sheaf 到各 local automorphism sheaf 的
  isomorphism family 与 conjugation naturality；`IsBand` 只表达该 comparison data 的
  nonempty existence，未隐藏 sheaf 或 map 数据。
- `IsGerbe.existsBand` 是从 abelian gerbe 到 projection-level band owner 的 source bridge；
  Chap08 与 Chap21 直接 import ReasLib owner，不再维护 `StackInGroupoidsOver`、
  `HasAbelianAutomorphismSheaves`、`IsGerbeBand` 等重复包装。复用评级为 **B**：gerbe 的
  existence 结论保留 source 语义，而 automorphism/section 与 band comparison API 已可供
  后续全部 gerbe/cohomology 章节复用。Chap21 `Lemma_21_11_1.lean` 串行检查通过。

## 2026-07-31：typed inertia owner 与 pseudofunctor 边界复核

- based、cartesian、groupoid-fibred、setoid-fibred四层均以小写 data owner
  `map`、`map₂`、`mapFunctor`、`mapIso` 为局部作用入口；需要 coherence 时再使用
  `mapIdIso`、`mapCompIso`。Groupoids/Setoids 的数据分别由 `ofBasedFunctor`、
  `Bicategory.InducedBicategory.mkHom₂` 与 `isoOfBasedFunctorIso` 直接从 based inertia
  构造，不是 typed pseudofunctor 字段的 alias。复用评级为 **A-**：下游可只 import
  `Functoriality`，而无需为 component 计算引入整个 pseudofunctor。
- `strictPseudofunctor` 只保留 `toPseudofunctor`、`obj`、`mapFunctor`、`map`、`map₂`、
  `mapId`、`mapComp` 七条桥；ordinary `pseudofunctor` 只保留 object 和其余五条结构桥。
  旧的 PascalCase 角色树、额外 hom-functor facade 与 component 重述均删除。等价传递直接
  使用通用 `(pseudofunctor C).mapEquivalence e`，
  不再建立无新数学内容的 typed wrapper。
- Groupoids/Setoids 的对象 owner 现在是 `relativeInertia`、`inertia`，读出分别位于
  `relativeInertia.{toBasedCategory,total,p,toFibered}` 与
  `inertia.{toBasedCategory,total,p,toFibered}`；Setoids 到 Groupoids 的比较同样进入这些
  namespace。两个对象均带 `034I` tag，typed action 与 strict/ordinary pseudofunctor 带
  `04Z4` tag。
- 本轮范围未发现 `letI`、`haveI`、local instance 或 local notation。Setoids 到 Groupoids
  的 `forget`/`identitySection` 比较保留两处显式 universe application：删除后 Lean 对固定
  hom-universe 约束求解失败；其余无用 universe 与显式参数已删除。
- Cartesian、Groupoids、Setoids 的 objects、raw action、projections、strict bridges 和
  computations 均以串行 `nice -n 19 lake -q lean ... -- -j 1` 检查通过；未运行
  `lake build`。关键 data owner 均有直接 `#check` 和 `#print axioms`，其中 `sorryAx` 只经
  inherited law、membership、naturality、functor law 与 coherence 等 Prop 字段进入。

## 2026-08-01：Inertia category owner 与模块边界复核

- `Inertia C` 与 `RelativeInertia F` 分别只要求任意 category 与任意 functor；based、fibred、
  groupoid、setoid 层只负责 over-base packaging 或 object-property closure。复用评级为
  **A**：数学 carrier、intertwiner、forget/section/map 均在最一般自然层定义，没有把
  fibredness 或章节上下文错误提升为 ambient 假设。
- ordinary、based、relative pseudo-comma、cartesian、groupoid、setoid action 统一使用
  `mapIdIso` / `mapCompIso`，component API 统一为 `.app`、
  `.app.{hom,inv}.underlying`、`.{hom,inv}.app`。typed specialization 复用评级为 **A-**：
  它们只增加 verticality、cartesian-preservation 或 full-subbicategory membership，
  不是重复的 neutral construction。
- neutral、fixed fibred 与 fixed groupoid diagonal comparison 共享
  `diagonalComparison.{inverse,unitIso,counitIso,quasiInverse}` owner；canonical equivalence
  是 data owner，`exists_diagonalComparisonEquivalence` 仅保留原文 existence 语义。
  前者复用评级为 **A**，后者为 **B** 的 source bridge，不保留 exact-interface alias。
- inertia 子树中 15 个新建 `Basic`/`Core` catch-all leaf 已按真实职责改为 `Category`、
  `Based`、`Construction`、`Map`、`Maps` 或 `IdentityComposition`。无 `letI`、`haveI`、
  local instance/notation、章节反向 import 或超过三个大写语义边界的声明段；4.34 的七个
  source-facing 文件与所有改名 destination/aggregate 均串行轻量检查通过，未运行
  `lake build`。

## 2026-08-01：Pseudo-pullback cospan action 与 specialization owner 复核

- ordinary `BasedCategory.PseudoPullback` 现在以 `map`、`map₂`、`map.homFunctor`、
  `map.iso`、`map.fstIso/sndIso`、`mapIdIso/mapCompIso` 与 `mapComparison` 组成完整中性
  owner。object/hom/component 计算由 `map.{obj,hom}` 与 `map₂.{base,fst,snd,naturality}`
  细分，非 `Prop` 数据仍由显式 fiberwise assembly 拥有。复用评级为 **A**：不要求
  fibredness、对象性质或 hom 性质，后两层都直接复用这份构造。
- full-subbicategory 与 locally-induced 层使用完全同构的 owner-first 表面；前者只通过
  `InducedBicategory.mkHom/mkHom₂` 提升数据，后者把唯一新增的 closure 事实隔离为
  `map_mem`，并以 `map_obj` 暴露 underlying map。两层复用评级均为 **A-**：它们只增加
  数学上必要的 membership/property proof，没有复制 ordinary object、morphism 或
  comparison 数据。
- `map_id/map_comp` 表达严格的 `1`-cell 等式；`mapIdIso/mapCompIso` 则保存 inclusion 或
  forgetful pseudofunctor 的 canonical coherence。两类 API 均保留，未用 `eqToIso` 从严格
  等式重建 coherence。三层的 identity、composition、first/second projection 与 target
  comparison 方向完全一致，不需要 specialization-specific `.symm`。
- 旧 `Map.Cell.apply`、`Map.Hom.functor`、`Map.Projection.Fst.iso`、`Map.Id.iso` 等多层
  PascalCase 路径已从普通、full-sub、locally-induced 代码与 Chap04 文档中清零；对应
  pseudofunctor 统一只保留 `pseudofunctor.{obj,map,map₂,mapId,mapComp,mapFunctor,
  mapEquivalence,fstIso,sndIso}` 结构桥。关键 data owner 均带 `0040` tag，直接 leaf 配有
  `#check`。
- 目标子树未发现 `letI`、`haveI`、local instance、local notation 或 ReasLib 对 Chap04 的
  反向 import。ordinary pseudofunctor aggregate、full-subbicategory aggregate、
  locally-induced aggregate 与 `Lemma_4_35_7.lean` 均以串行
  `nice -n 19 lake -q lean ... -- -j 1` 检查通过；仅有 statement-stage `sorry` 警告，
  未运行 `lake build`。

## 2026-08-01：Pseudo-pullback component API 与 first-fiber constructor 复核

- generic fibre comparison 的三条主计算规则是
  `comparison.obj.comparisonHom`、`comparison.map.fst`、`comparison.map.snd`；它们显式写出
  endpoint `eqToHom` transport，因而是可直接用于 `rw`/`simp` 的普通等式。对应 `_heq`
  声明只保留为异质端点的诊断 API，不再占用下游常用的短名。该层复用评级为
  **A**：它不依赖 cleavage、groupoid 或 Chap04 包装。
- `FstFiber` 使用 mathlib 的 `StructuredArrow` 作唯一 carrier owner。逆公式与内禀复合方程的
  转换由 generic `StructuredArrow.comp_eq_iff_map_eq` 单独拥有；
  `FstFiber.exists_hom_right_iff_map_eq` 只再组合 morphism 存在性，
  `StructuredArrow.homMkInv` 则显式保存右分量 `ψ`。`A B` 在 constructor 中为可推断参数，在 equation
  bridge 中保持显式，因为仅由 `ψ : A.right ⟶ B.right` 不能稳定重建完整 structured
  arrows。复用评级为 **A-**：额外 groupoid-fibre instance 恰好只出现在需要取逆的 API。
- objectwise isomorphism 的六个投影读出统一收到 `.hom.{base,fst,snd}` 与
  `.inv.{base,fst,snd}`；读取 packaged natural isomorphism 对象分量的定理统一使用
  `hom_app` / `inv_app`。naturality 与 lift 性质进入产生它们的 component/iso owner，
  不再使用 `homBase`、`fstNaturality`、`fstIsHomLift` 等扁平叶名。
- locally-induced graph/swap 已删除无用的 isomorphism-closure ambient 假设；projection
  selection 仅留在确实读取 chosen hom/inv 的 section。目标 pseudo-pullback/full-sub/locally-induced
  子树中没有 `letI`、`haveI`、local instance/notation，也没有把可推断 instance 重绑为
  typed `let`。
- `Functoriality/{Map/Projection,Comparison,NatTrans}`、`Graph`、`Symmetry`、`Fiber`、
  `FstFiber` aggregate 均串行轻量检查通过；key data owner 有直接 `#check`，graph/swap
  quasi-inverse/equivalence 及 `StructuredArrow.homMkInv` 有实际 `#print axioms`。未运行
  `lake build`。

## 2026-08-01：Chosen reindex 与 cospan forget owner 复核

- pseudo-pullback reindexing 现在按 `reindex.explicit`（显式四份 cleavage）到
  `reindex.chosen`（统一取
  `Cleavage.ofIsFibered`）单向 specialization。Chosen 的 functor、pseudofunctor、indexed
  functor、equivalence 与两投影 comparison 均直接复用 Explicit 的非 `Prop` owner；
  `functor.eqExplicit`、`pseudofunctor.eqExplicit`、`iso.eqExplicit` 只作来源桥接，不标
  `@[simp]`，避免全局化简把应用层 API 展开到 choice 实现。复用评级为 **A**。
- `cartesianFst.ofCleavage.eq`、`cartesianSnd.ofCleavage.eq` 与
  `fibered.ofCleavage.eq` 已推广到任意
  `χX/χY`，不再错误绑定默认 choice。Chosen indexed comparison 的
  `FiberwiseEquivalence` 保留一个全局 bridge instance：单独把外层改成透明 abbreviation
  仍无法穿透所选 `reindex.chosen.pseudofunctor` 的 opaque codomain，故该实例是稳定
  typeclass boundary，
  不是可删除的局部证明或 `letI`。
- full-subbicategory 与 locally-induced 的 cospan 遗忘入口统一为对象优先的
  `CospanTransform.forget`、`CospanModification.forget`，计算规则统一为
  `forget_left/right/base/leftIso/rightIso`。full-subbicategory 遗忘层已移除无关的
  `PseudoPullback.ObjectProperty.IsClosedUnder P`，因此纯遗忘 API 不再强迫下游提供 closure。
  两个数据 owner 带 `0040` tag、直接 `#check` 与 `#print axioms`。
- Chosen/Explicit leaves、两套 forget/map/projection consumers 与
  `FiberedCategoryOver.TwoFibreProduct` 均使用串行
  `nice -n 19 lake -q lean ... -- -j 1` 检查；未运行 `lake build`。

## 2026-08-01：中性 cospan symmetry 与 strict bundled owner 复核

- walking-cospan generator 层新增 `CospanTransform.swap`、`Hom.swap` 与
  `swap.functor`。三个 owner 分别交换 transformation、modification 与固定 hom-category；
  `swap.{left,right,base,leftIso,rightIso}`、`Hom.swap.{left,right,base}`、identity、composition
  和 involution 均为独立 computation。复用评级为 **A**：不要求 pseudo-pullback、对象性质、
  fibredness 或章节上下文，任何 bicategory 中的 cospan diagram 都可直接调用。
- `CospanTransform.swap.map` 与 `Hom.swap.map` 单独表达沿任意 pseudofunctor 映射和端点交换的
  相容性；functor equality 位于 `swap.map.functor`。这层不把相容性塞进 bundled constructor，
  因而后续 transport、full-subbicategory 与 pseudo-pullback specialization 都能复用同一 raw
  theorem。复用评级为 **A-**。
- bundled owner 是 `Cospan.swap : StrictPseudofunctor (Cospan B) (Cospan B)`，不是普通
  pseudofunctor 加一组手工 coherence。object、`1`-cell、`2`-cell 的非 `Prop` payload 直接交换
  左右字段；strict law 进入 `StrictPseudofunctorCore` 的 proof 字段。计算 API 分层为
  `swap.obj.*`、`swap.map.*`、`swap.map₂.*`、`swap.mapId.eqToIso`、
  `swap.mapComp.eqToIso` 与三个 `.involution`，其中 dependent `2`-cell involution 显式携带
  endpoint `eqToHom` transport。复用评级为 **A**。
- equality-level inverse certificate `StrictPseudofunctor.IsStrictInverse` 已去除不必要的
  `Bicategory.Strict` ambient 假设：严格性属于 pseudofunctor 数据，而不是其 source/target
  bicategory 的额外结构。`swap.isStrictInverse` 因而适用于任意 bicategory，并通过全局
  `swap.isBiequivalence` instance 向下游 typeclass search 暴露 biequivalence。复用评级为
  **A**：这份 inverse-to-biequivalence infrastructure 不依赖 cospan，也不依赖 strict ambient。
- 新 swap 五个叶文件和公共 `Cospan.lean` 入口均以串行
  `nice -n 19 lake -q lean ... -- -j 1` 通过；同时将相邻 mapping computation 从
  `functor_obj` / `iso_hom` 扁平名收束到 `map.functor.obj`、`map.functor.map_apply` 与
  `map.iso.{hom,inv}`；bundled computation 则分层为 `map.obj.*`、`map.hom.*` 与
  `map.map₂.*`，避免产生被 linter 拒绝的 `map.map.*` 重复 namespace。未运行 `lake build`。

## 2026-08-01：CategoryOver owner、局部 isomorphism 与 aggregate 复核

- `FiberedCategoryOver` 继续由 locally-induced bicategory 唯一拥有：对象条件是 projection
  fibred，hom 条件是 `BasedFunctor.PreservesStronglyCartesian`，所有 ambient vertical
  `2`-morphism 被保留。对象与 hom 的性质没有合并成 source-facing wrapper，也没有借助
  local instance 重建；复用评级为 **A**。
- `toBasedFunctorIso`、`toFunctorIso`、`fiberFunctorIso` 分别是 local hom-category action、
  total-category readout 与 fiberwise readout。三者现在均带 `04Z4` tag、直接 `#check` 和
  data-side axiom audit；`BasedFunctorIso.lift` 仍是从 ambient based-functor isomorphism 返回
  owner hom isomorphism的反向桥。保留 `*_hom`、`*_inv`、`*_hom_app` 计算族，以与
  Groupoids/Setoids 及 mathlib 的 projection lemma 习惯一致；每段名字均不超过三个大写
  语义边界。
- generic `2`-cell verticality 归于
  `FiberedCategoryOver.TwoCell.app.isHomLiftId`，Yoneda evaluation 只消费该点式 owner；
  `BasedFunctorIso.lift.{hom,inv}` 同样取代扁平的 constructor readout。`CategoryOver.lean`
  公开导出 two-fibre-product pseudofunctor leaf，`YonedaEvaluation.lean` 公开导出 canonical
  collapse leaf，且两处没有反向依赖 chapter 或 aggregate cycle。
- `CategoryOver` 与 `YonedaEvaluation` aggregate 已分别串行轻量检查通过；目标子树未发现
  `letI`、`haveI`、local instance/notation、fake data wrapper 或超过三个大写字母的声明段。
  未运行 `lake build`。

## 2026-08-01：Costructured-arrow postcomposition computation owner 复核

- Chap04 本身继续保持纯 source facade；本轮审计的实际复用对象是其下游常用的
  `ColaxCostructuredArrow.postcompose` 支撑树。`postcompose` 的 `K` 现在是显式参数，因而
  不会把不同 costructured-arrow ambient bicategories 靠隐式猜测混在一起。
- 扁平 computation 名直接迁移到数据 owner 的 namespace：
  `postcompose.{obj,map,map₂,mapId,mapComp}`，对象/态射/`2`-态射的细节分别位于
  `postcompose.obj.{left,hom}`、`postcompose.map.{underlying,fac}`、
  `postcompose.map₂.underlying`，比较的源 `2`-cell 位于
  `postcompose.mapId.{hom,inv}.app.map₂` 与
  `postcompose.mapComp.{hom,inv}.app.map₂`。
- target-cell 作用的 identity/composition 与 component comparison 同样直接改名为
  `postcomposeCellStrongTrans.{id,comp}`、`postcomposeCellMapId.{app,hom.app,inv.app}` 和
  `postcomposeCellMapComp.{app,hom.app,inv.app}`；这保留 `StrongTrans`/`Iso` 的唯一数据 owner，
  不新增 wrapper 或兼容 alias。
- 作用在 `(X ⟶ Y)ᵒᵖ` 上的 pseudofunctor 读出统一放在
  `postcomposePseudofunctor.{obj,map,mapId,mapComp}` 与
  `postcomposePseudofunctor.base.{obj,map,mapId,mapComp}`；其 component/naturality 细节分别为
  `base.map.{app,naturality}`、`base.mapId.{hom,inv}.app` 及其 `.map₂` 读出、
  `base.mapComp.{hom,inv}.app` 及其 `.map₂` 读出。`PseudoCone` 的同型 modification action 采用同一
  `postcomposeModificationPseudofunctor.base.*` 词汇，避免 generic owner 与 specialization
  产生两套搜索路径。
- 目标叶文件及唯一的 pseudocone consumer 以 `lake env lean -o ...` 串行更新 `.olean` 后检查通过，
  仅保留已有 statement-stage `sorry` 警告；旧 flat public 名在仓库中已清零。未运行 `lake build`。

## 2026-08-01：Cospan equivalence 与 induced specialization 层级复核

- raw cospan 等价不重做任意 shape 的 pointwise-equivalence 理论：
  `pointwiseEquivalence` 和 `equivalenceOfComponents` 直接复用 generic
  `PointwiseEquivalence` 的 inverse、unit、counit 与 mate coherence；walking-cospan 层只暴露
  `.{app,hom,inv}.{left,right,base}` 及 `inv.{leftIso,rightIso}` 读出。bundled 层再以
  `diagramEquiv` / `diagramEquivalence` / `equivalenceOfDiagram` 组成双向 API，并由
  `equivalenceMk` 提供三个顶点等价的直接构造器。raw 与 bundled 复用评级分别为
  **A** 与 **A-**：后者只增加必要的 bundled owner 转换，没有第二次选择等价数据。
- mapping coherence 保留两个正交方向：`map.idIso` / `map.compIso` 控制同一
  pseudofunctor 对 cospan transformation 的 identity/composition；`mapIdentityIso` /
  `mapCompositionIso` 控制 identity pseudofunctor 与 pseudofunctor composition。两类数据不能由对方
  严格等式替代，其 `.{hom,inv}.{left,right,base}` 读出已对称分层。
  `CospanTransform.map`、`Hom.map`、`map.functor`、`map.iso` 与四个 comparison owner
  均带 `0040` tag、直接 `#check` 及实际 `#print axioms`。
- equivalence lifting 现在分为三个数学层级。中性
  `InducedBicategory.equivalenceEquiv` 只依赖对象映射，复用评级 **A**；
  `FullSubbicategory.ambientEquiv` 是它的 object-property specialization，以
  `ambientEquivalence` / `equivalenceOfAmbient` 给出无条件双向接口，复用评级 **A**；
  `LocallyInducedBicategory.equivalenceMk` 则必须显式接受彼此独立的 `hom_mem` 与
  `inv_mem`，因为 multiplicativity 不蕴含对取逆的封闭性。其
  `ambientEquivalence.{hom_mem,inv_mem}` 与 forget/lift round-trip 把 proof transport 隔离为细粒度
  API，复用评级 **A-**；未用 witness package 伪造无条件 `Equiv`。
- 三套 equivalence owner 的实现中仅保留了为 dependent unit/counit 类型命名的普通
  `let`，没有 `letI`、`haveI`、local instance 或 local notation。旧扁平 computation 名、
  Lean 代码中的 ReasLib→Chap04 反向 import 与超过三个大写语义边界的声明段均已清零。
  `LocallyInduced/Equivalence.lean`、raw coherence、六个 full-sub/locally-induced 实际消费者与
  顶层 `Cospan.lean` 均以串行 `nice -n 19 lake -q lean ... -- -j 1` 检查通过；未运行
  `lake build`。

## 2026-08-02：change-legs、dotted-arrow 与方块粘合 API 复核

- `PseudoComma.changeLegs` 的非 `Prop` 数据已收束到
  `changeLegs.{obj,cellIso,map,map₂,mapId,mapComp}`。原先 public theorem RHS 暴露的 private
  pasted comparison 已提升为 `changeLegs.cellIso`；`changeLegs.map.{cellIso,cell}` 是稳定
  读取接口。pseudofunctor 字段使用对应 `.action` theorem，identity/composition 端点按
  `.hom.left`、`.inv.right` 分层。未保留旧 flat alias。
- `changeTarget` 不是只靠展开 generic owner 的薄包装：它直接提供 obj/map/map₂/mapId/mapComp
  action、pasted cell、两个 endpoint `2`-cell，以及 identity/composition comparison 的正逆
  端点计算。因此 target-equivalence 是唯一 specialization 假设，下游不需要重复写
  `e.inv.precomp F` / `e.hom.precomp G` 的 rewrite 链。
- dotted-arrow postcompose/right-factor/paste 的公开 computation 统一为
  `.obj.{arrow,left,right}` 与 `.map.{hom,leftComm,rightComm}`；pointwise comparison 使用
  `factorPasteNatIso.app.{hom,inv}`，fiber comparison 使用 `fiberComparison.{obj,map}.*`。
  equivalence/isomorphism instances 归入各自 owner 的 `.isEquivalence` / `.isIso`，旧 flat 名
  已从 Lean 源码清零。
- pseudo-pullback postcomposition 中重复出现的五段 associator/whisker composite 已上移为
  中性 `Bicategory.pasteSquareIso` 数据 owner。其 `.hom`、`.inv` 与 `.assoc` 可脱离 cone 或
  dotted-arrow 复用；`PseudoPullbackCone.postcompose.iso.assoc` 正确显式保留两侧 boundary
  associator，而未错误声称不同 parenthesization 的 cones 定义相等。`#print axioms` 确认
  `pasteSquareIso` 的数据侧无 `sorryAx`。
- 上述 change-legs、target、dotted-arrow、square 与 pseudo-pullback leaves 均按依赖顺序以
  `lake env lean -o ...` 轻量检查通过，仅有 statement-stage `sorry` 警告；未运行
  `lake build`。

## 2026-08-02：下游高频计算接口与中性 owner 复核

- slice identity-object transport 已从 `Sites/Over` 移到中性的 `Comma/Over/Map`。
  `Over.mapIdentityIso`、`mkHomIso`、`homMkTerminal` 提供两侧 component 读出；
  `Over.mapIdentityToIdentity` 进一步提供 `.left`、`.id`、`.comp` 与 projection triangle。
  TwoYoneda 直接复用该 owner，不再维护私有的 tautological-slice functor。复用评级为 **A**：
  构造只要求普通 category，不依赖 topology、fibredness 或 Chap04。
- categorical pullback 的 cospan action 现在有完整的 owner-first facade：
  `map.{obj,hom}`、`mapNatTrans.app`、`mapNatIso.{hom,inv}.app`、
  `map{Id,Comp}Iso.{hom,inv}.app` 与两投影 iso 的 component 公式。`Symmetric.comparison`
  暴露对象、结构同构和 map；`ForgetMiddle.functor`、`OuterProjection.ofIso`、
  `LeftLegDiagonal.map` 暴露 specialization 的正逆投影 component。复用评级为 **A**：
  generic action 与常用 specialization 都无需下游展开 `CategoricalPullback.map`。
- product-slice equivalence 的 object/map/unit/counit 计算统一到
  `toProduct.{obj,map}`、`fromProduct.{obj,map}` 与
  `equivalence.{unitIso,counitIso}.{hom,inv}.app`。中性 `RightVertical`、generic
  `PseudoPullbackComparison.iso`、product-slice `sourceSquare` 和 generic diagonal specialization
  使用同一 `.hom/.inv.app.{fst,snd}` 路径；旧 `Unit.Hom`、`hom_app_fst`、`pt_p` 及
  `equivalence_functor` 均直接删除而未保留 alias。复用评级为 **A-**：相对可表层只增加
  groupoid-fibred owner 与 source-square packaging，不复制 product-slice 数据。
- strict co-Grothendieck comparison 的公开读取统一到
  `CoGrothendieck.functor.obj.{base,fiber,fiber.val}` 与
  `functor.map.{base,fiber,fiber.val,fiber.fac}`；fiber map 的 lift 性质是 named instance。
  内部 map 构造复用 `SplitCleavage.verticalFactor`，不再手写带大量强制参数的
  `cartesianFactor`。复用评级为 **A-**：唯一额外数据恰是 source 所需的 split cleavage。
- `Functor.objwiseIsoLift` 保留指定的对象函数，而不是退化到 `Functor.inv` 的任意选择。
  `compIso`、`unitIso`、`equivalence` 的正逆 component 统一位于 `.hom.app` / `.inv.app`；
  `RepresentablePresheaf.Elements` 则在 categorical equivalence、bundled comparison、
  fibred equivalence 三层分别暴露 transport-aware 的 object/map/left 公式。两处复用评级均为
  **A**，Chap04 recall 不需要读取 private construction。
- chosen right internal Hom 的比较接口已直接归入唯一数据 owner：
  `uniqueIso.{hom,inv}.app` 下提供 curry/uncurry、evaluation/coevaluation、identity、composition
  与 tensor-left 公式；braided-closed 构造的读出统一为
  `ofBraidedClosed.{hom,curry,uncurry,ev,coev}`。旧扁平名直接删除且未保留 alias，Chap04 的
  `Remark_4_43_12` 只消费这些中性 component API。复用评级为 **A**。
- `TwoYoneda.map` 的 restriction 计算直接归入 `map.{obj,hom,id,comp}`；assembled Cat-valued
  functor 新增 `presheaf.{obj,map}`，因此 split-model 的 fiber 与 restriction 消费者无需 unfold
  functor 实现。旧 `map_obj/map_map/map_id/map_comp` 未保留 alias。复用评级为 **A-**：
  heterogeneous precomposition 仍由更中性的 `BasedCategory.precomposition` 拥有；其 action
  law 同步收束为 `precomposition.map.{id,comp}`，且 `overMap.{toFunctor,id,comp}` 提供完整的
  slice-change 边界。
- one-object functor 的 faithful/full/fully-faithful/equivalence 判据全部直接归入 datum owner
  `MonoidHom.toFunctor.*`；monoid 层使用 injective/surjective/bijective，group specialization
  才桥接 `GrpCat` 的 `IsIso`。六个旧 `toFunctor_*` 名均直接删除，`Example_4_2_12` 只 recall
  中性 API。复用评级为 **A**。
- filtered/cofiltered 的 Hom-colimit comparison 由 `Cocone.comparison` 与 `Cone.comparison`
  保存实际自然变换，stage、component 与 naturality 分别位于 `.ι`、`.ι.app`、`.naturality`；
  essential constancy 的 TFAE 与直接判据归入
  `Is{Co,}filtered.IsEssentiallyConstant.{tfae,comparison.*,stageMap.iff_exists}`。Chap04 两个标签文件
  只 recall 中性 owner；旧扁平名未保留 alias。复用评级为 **A**。
- explicit cleavage 的 fiber pseudofunctor computation 全部归入
  `toPseudofunctor.{obj,map,map₂,mapIso,mapIdOp,mapId,mapCompOp,mapComp,mapCompOp'}`；component
  统一为 `.hom/.inv.app`，specified composite 的 cartesian factorization 位于 `.app.fac`。
  ChosenCleavage、cartesian reindex comparison 与 descent pullback 均已迁移真实调用，无 alias。
  默认选择层也已镜像为 `FiberPseudofunctor.{map,mapIso,mapId*,mapComp*,pullHom}`，并迁移
  Hom-presheaf 与 Yoneda collapse 的真实 consumers。复用评级为 **A**：choice-free owner 与默认
  choice specialization 仍严格分层。
- pseudo-pullback 的 ordinary fiber 与 fixed-first-fiber 现在使用同构的搜索路径：两 concrete
  directions 是 `comparison`/`comparisonInverse`，coherence 是
  `comparison.{unitIso,counitIso,quasiInverse,equivalence}`，projection compatibility 位于
  `comparison.equivalence.*Iso`。两处不再出现 flat unit/counit/quasi-inverse 名。复用评级为
  **A**。
- categorical-pullback 的 choice-explicit/choice-free/selected 三层 fiber comparison 已统一为
  `Fiber.{forward,reverse,equivalence,chosen}`。object、ambient hom、fiber map、functor、
  inverse-unit、unit/counit 与 bundled equivalence 字段均位于对应小写 datum owner 下；旧
  `Forward.Functor.apply`、`Equivalence.Unit.Inverse.Ambient.apply` 等类型名式阶梯直接删除。
  15 个 reindex/indexed/descent 真实消费者已同步。五项数据审计显示 `sorryAx` 仅来自现有
  functor law、naturality 与 equivalence coherence 证明字段。复用评级为 **A**。
- `BasedCategory.precomposition` 与 `postcomposition` 现在具有完全对称的
  `.{obj,map,id,comp}`、`.map.{id,comp}` 以及
  `.{isEquivalence_of_quasiInverse,isEquivalence}` API；`postcomposition_*` 与两侧扁平
  equivalence theorem 名均直接删除。后续 hom-category 作用无需记忆左右两套命名规则。
  复用评级为 **A**。
- filtered colimit 的核心结论已提升到既有 `PreservesFiniteConnectedLimits` class：
  componentwise、span/parallel-pair class 版和显式 postcomposition 版均一次性支撑所有有限连通
  shape，`preservesLimitsOfShape_of_postcomposition` 仅作为 source-facing specialization。
  `prodComparison.colim.{ι.{fst,snd},surjective*}` 与
  `AddCommGrpCat.colimitComparison.{ι,ι_apply,naturality,surjective*}` 同时补齐代表元计算与自然性。
  Chap04 的 4.19.4、4.19.5、4.19.9 已迁移；复用评级为 **A**。
- relative representability 的 specialized presheaf 条件不再错误挂在结论 predicate 下，而由
  `Hom.fiberPairClasses.{property_iff,satisfies,representable,representable_iff,
  representable_iff_slice}` 与
  `Hom.sliceFiberClasses.{satisfies,representable,representable_iff}` 拥有；
  construction/recognition 则位于
  `relativelyRepresentable.{ofFiberwiseFaithful,ofFaithful,onFiberPairs,onSlices,iffFiberwise,iffTotal}`。
  这保留了 fiber-pair 与 arbitrary-slice 两种数学层级，又避免全章最长的单段 declaration 名。
  4.42.4、4.42.5 已迁移；复用评级为 **A**。
- Lemma 8.2.5 使用的 literal/canonical isomorphism two-fibre-product owner 保持在数学分层
  `FiberedCategoryOver.TwoFibreProduct.Isomorphism`；forward datum 直接命名为 `collapse`，其
  `.{inverse,unitIso,counitIso,quasiInverse,equivalence,sourcePresheafIso}` API 保留显式逆与
  coherence data。旧 `Collapse.functor` staging namespace 未保留 alias，关键 component readout
  与 public data 均已做直接检查及 axiom audit。复用评级为 **A**。
- `FullSubbicategory.Basic` 拆为 `Definition` 后，旧缓存曾使新旧 owner 同时导入并报重复声明。
  已按 `Definition → Lift.Construction → CategoryOver.Bicategory → Groupoids.Bicategory →
  InSets.Bicategory/Hom → PresheafEquivalence` 的实际依赖顺序重建必要 `.olean`，没有删除整库
  缓存。上述中性 leaves 及 `Lemma_4_2_18`、`Example_4_38_7`、
  `Lemma_4_41_2_2_Yoneda_lemma`、`Definition_4_36_2` 均通过轻量检查；未运行 `lake build`。
- fiberwise isomorphism-class 基础设施现在直接由
  `Functor.fiberIsoClassPresheaf`、`CartesianBasedFunctor.fiberIsoClassMap` 和
  `BasedFunctor.fiberIsoClassMap` 拥有；对象、represented-class restriction、component、identity、
  composition 与 `2`-cell invariance 分别归入对应 datum owner 的小写 namespace。discrete 与
  equivalence comparison 收敛为 `Functor.IsDiscreteFibration.fiberClassesIso` 和
  `BasedFunctor.IsEquivalence.fiberClassesIso`，包括 `.hom/.inv` 及异 universe
  `.ulift.{naturality,hom.app_mk,inv.app}` 读出。所有旧 `FiberClasses.Presheaf/Action/Comparison`
  路径均直接删除，无 alias。复用评级为 **A**。
- setoid components 的 bicategorical 层改为
  `componentsPresheaf.pseudofunctor` 与 `components.pseudofunctor`，与已有 ordinary functor owner
  使用同一搜索路径。representability criterion 同步收敛为
  `IsRepresentable.{iff_inSetoids_and_fiberClasses,fiberClasses,of_inSetoids_of_fiberClasses}`；
  Chap04 4.39.5/6/8、4.40.2 及 Chap08 8.2.5 等真实消费者已通过轻量检查。

## 2026-08-02：双范畴 equivalence calculus 与 adjunction action 再审

- `Bicategory.Equivalence.Calculus` 现在以实际 datum owner 分层：三角恒等式修正位于
  `adjointifyUnit.left_triangle`，由指定 unit 构造 equivalence 位于
  `mkOfAdjointifyUnit.{hom,inv,unit,counit}`，对称、复合和伴随读出分别位于
  `symm.*`、`trans.{unitIso,counitIso,hom,inv,unit,counit}`、`toAdjHom.*` 与
  `toAdjunction.*`。组装 triangle 的辅助声明保持 private；公开接口没有平铺长名或额外
  强制参数。复用评级为 **A**：它是任意 bicategory 的中性 calculus，并直接补齐 mathlib
  `Bicategory.Equivalence` 的可组合/可计算接口。
- 任意 pseudofunctor 的 equivalence transport 分为数据层 `Pseudofunctor.Mapping`、一般
  coherence 层 `Coherence` 和严格特化 `StrictPseudofunctor`。映射后的 datum 统一由
  `mapEquivalence.{unitIso,counitIso,hom,inv,unit,counit,toAdjunction,toAdjHom}` 持有；
  identity/symmetry/composition comparison 位于同一 owner 的 `.idIso/.symmIso/.transIso`
  及其 component 子路径。复用评级为 **A**：下游不需展开 pseudofunctor coherence，也不需
  重新证明 equivalence 与 adjunction 两种表示的一致性。
- `ObjectProperty.IsClosedUnderEquivalences` 与 `equivalenceClosure` 精确对应 mathlib
  `ClosedUnderIsomorphisms`/`isoClosure` 的双范畴层级；闭包的引入、最小性、幂等性和 fixed-point
  判据均为独立声明。数学抽象评级 **9/10**、复用评级 **A**：`Nonempty (X ≌ Y)` 正确表达
  proof-irrelevant 的等价存在性，没有引入 chosen equivalence。`isGroupoidValued` 的重复特化
  闭包实例已删除，ordinary-category specialization 直接复用 `isGroupoidValuedOn` 的一般实例。
- `Pseudofunctor.essImage` 与 `IsBiequivalence` 新增 mathlib-style choice facade：
  `essImage.{witness,getEquivalence}`、`objPreimage` 与 `objPreimage.equivalence`。调用方依赖 spec
  而不读取 `Classical.choose`；数据审计显示后者只依赖 `propext`、`Classical.choice`、
  `Quot.sound`，无 `sorryAx`。`essImage.isClosedUnderEquivalences`、
  `Bicategory.isBiterminal.isClosedUnderEquivalences`、`LocallyDiscrete.isLocallyGroupoid` 和
  induced-bicategory 的 `forget.*` instances 均移动到其数学 owner 下。
- `Adjunction.Mapping` 只拥有 `mapAdj.{object,hom,hom₂,hom.functor,mapIdIso,mapCompIso}` 的显式
  非-Prop 数据与 component API；`Adjunction.Action` 再组装 `Adj B ⥤ᵖ Adj C`，identity 与
  composition law 为 `mapAdj.{id,comp}`。模块设计评级 **9/10**、复用评级 **A-**：它直接复用
  mathlib 的单个 `Pseudofunctor.mapAdjunction`，而不是重复实现；新增部分恰是下游自然性、
  mapped equivalence 与 pointwise adjunction 共用的 functorial action。
- 关键 owner 均有直接 `@[stacks]`、`#check` 与数据侧 `#print axioms`；标签属性改为显式
  `import Mathlib.Tactic.CrossRefAttribute`。本轮串行 `lake -q lean ... -- -j 1` 已覆盖
  `Adjunction.{Mapping,Action}`、`MapAdjunctions.Action`、adjunction aggregate、
  `GroupoidValued`、`Biequivalence`、`InducedBicategory.LocalProperties`，并由后两条依赖链复核
  equivalence 的 Basic/Coherence/Strict/ObjectProperty leaves。检查仅有 statement-stage
  `sorry` 警告；未运行 `lake build`。

## 2026-08-03：有限形状 preservation 与高频 producer API 再审

- finite connected / finite nonempty 的存在性、构造判据与 functor preservation 已从两个平铺文件
  拆为 `FiniteConnected/{Basic,Equivalence,Preserves}` 和
  `FiniteNonempty/{Basic,Criteria,Equivalence,Preserves}`，原路径仅作 umbrella import。四个 aggregate
  preservation owner 均提供 arbitrary-universe shape projection、`ofSize`、有限 (co)limit
  specialization、低优先级 `comp`、`ofIso` / `iff_ofIso` 与具名 `op`/`unop`；存在性 owner 也具有对称的
  `op`/`unop` transport。identity preservation 直接复用 mathlib 的 finite preservation instance，
  不再维护重复的 aggregate `id` instance；对偶 transport 不注册成双向 instance，避免
  `op`/`unop` 搜索循环。模块均控制在约 45--230 行，应用可只导入所需 leaf。
- 存在性 owner 的 category-equivalence transport 独立放入 `Equivalence` leaf：
  `ofEquivalence` 接受带 `IsEquivalence` 的 functor，`iff_ofEquivalence` 接受 bundled equivalence。
  二者均为 named theorem 而非 instance，避免要求 typeclass search 猜测非规范的等价数据。
- preservation 的生成形状判据已移除目标范畴的全局存在性假设：
  `PreservesFiniteConnectedLimits.Pullbacks.ofEqualizers` 与 `Pushouts` 对偶只要求源范畴具有生成
  shape；finite nonempty 的 `BinaryProducts.ofFiniteConnected` / `BinaryCoproducts.ofFiniteConnected`
  同样只要求 source owner。这与 mathlib 的 preservation calculus 层级一致，避免把 functor
  性质误写成目标范畴完备性条件。connected criteria 归入 `Pullbacks.*` / `Pushouts.*`，
  nonempty criteria 归入 `BinaryProducts.*` / `BinaryCoproducts.*`；长 flat 名未保留 alias，
  Chap04 的 4.18.2/3/5/6 已同步。
- aggregate owner 到 equalizer、pullback、binary product 及其对偶的读取统一由 arbitrary-shape
  projection instance 完成，删除逐个 shape 重复注册的 instance；nonempty 到 connected 的真正
  aggregate bridge 仍保留。这样 typeclass graph 只有一个通用投影入口，而 criterion theorem
  不注册为 instance，避免反向构造产生搜索环。
- `FiniteNonempty/Preserves/Criteria` 补齐下游常用的 preservation generator API：limits 侧为
  `BinaryProducts.{ofEqualizers,ofPullbacks,iff_equalizers,iff_pullbacks}`，colimits 侧为对称的
  `BinaryCoproducts.*`。constructor 只要求 source 具有相应 generators，`_iff` 才要求 source
  已有 aggregate finite nonempty (co)limits；因此不会把 target 完备性混入 functor 性质。
- 三个高频 producer 现在一次给出 aggregate class：
  `Over.Forget.LeftKanExtension.preservesFiniteConnectedLimits`、
  `GrothendieckTopology.Localization.LowerShriek.preservesFiniteConnectedLimits` 与
  `Functor.IsAlmostCocontinuous.pushforwardContinuous_preservesFiniteConnectedColimits`。
  下游 shape 结论由通用 class projection 获得，不再维护 pushout/coequalizer wrapper。最后一个
  owner 显式保留 weak sheafification、local bijectivity、continuity 与 almost-cocontinuity
  参数；这修复了 `:= sorry` 不自动纳入未出现在结果类型中的 ambient instance 所造成的语义强化。
- Left-Kan-extension 的计算面直接分层为
  `objIsoSigma`、`fiberIso{Mk,}`、`objIsoSigma.{hom_unitApp,hom_map}` 与
  `fiberIso.hom_heq_snd`；generic localization lower shriek 的六项性质归入
  `Localization.LowerShriek.*`。relative inertia 同步改为
  `BasedCategory.RelativeInertia.pseudoComma.*`；change-cospan 的 apex/fac 与 identity/composition
  读出位于 `changeCospan.{map,map₂,mapId,mapComp,pseudofunctor}.*`。上述均为直接改名，无 alias。
- finite owner（包括 equivalence 与 preservation-criteria leaves）、filtered-colimit、slice-limit、
  abelian lower-shriek、stackification 与本轮全部
  Chap04/Chap07 recall 已用 `lake env lean` 轻量检查。`Stackification` 首次被两个陈旧/缺失
  `.olean` 阻塞，按直接依赖顺序重建后通过；未改其源码，也未运行 `lake build`。

## 2026-08-03：HomProperty 与 locally induced bicategory 再审

- 中性的 `Bicategory.HomProperty` 只描述 `1`-morphism predicate；恒等与复合封闭由
  `HomProperty.IsMultiplicative` 拥有。新 leaf `HomProperty.Equivalence` 定义
  `Q.AdmissibleEquivalence`，并提供 `mk`、`id`、`symm`、`trans`。该对象不依赖
  `LocallyInducedBicategory`，因此可在选择具体 presentation 前表达“等价的两个方向均满足
  `Q`”。数学抽象评级 **9/10**，设计复用评级 **A-**；目前外部直接消费者仍少，经验复用评级
  **B-**。
- `LocallyInducedBicategory.equivalenceEquiv` 给出
  `(X ≌ Y) ≃ Q.AdmissibleEquivalence X Y`，并保留指定 ambient equivalence 的 hom、inv、unit、
  counit；不再用 `congrArg ... sorry` 经 `eqToIso` 生成数据。构造、forget、lift、factorization、
  local properties、strictness、computations 与 equivalence 分 leaf，聚合文件只显式导出这些
  owner。设计复用评级 **A-**；`Fixed/Equivalence` 和 locally induced two-fibre-product 等真实
  依赖链可直接导入，经验复用评级 **B+**。
- `LocallyInducedBicategory.StrongTrans.lift` 已推广到任意源 bicategory 和任意两个
  pseudofunctors，仅要求 transformation component 满足 `Q`；`liftStrict` 为 strict 输入提供
  精确的 lifted endpoints；`toId`/`fromId` 则是严格 factorization 的双向 canonical
  comparisons。设计复用评级 **A-**；`toId`/`fromId` 已有 inertia 下游，经验评级 **B**，而新
  generic `lift`/`liftStrict` 暂无足够外部调用，经验评级 **C**，不把“可复用”与“已被复用”混写。
- `Computations` 与各 `.toAmbient` 路径提供 fine-grained projection API，便于下游不 unfold
  subtype/strict pseudofunctor 组装。设计评级 **A-**，但多数 theorem 仍主要由邻近 construction
  使用，经验评级 **C**。`Definition_4_29_2` 保持 check-only canonical recall，直接检查
  `F.IsEmbedding`、`FullSubbicategory`、`LocallyInducedBicategory` 与
  `IsLocallyFullyFaithful`，source 复用评级 **A**。
- category 全树的局部环境复核只保留三处有明确 defeq 证据的 construction pins：
  `LocallyInduced/Construction` 的选定 hom category，以及 colax comma 组装期的
  `CategoryStruct`/hom category。它们不会作为 canonical instance 导出。关键 owner 均带
  `@[stacks]`，definition leaves 有直接 `#check` 与 `#print axioms`；数据审计中 `id` 无
  `sorryAx`，`symm`/`trans` 的 `sorryAx` 仅继承 ambient equivalence 的 triangle/coherence
  proof fields。
- 串行轻量检查已覆盖 `HomProperty`、`HomProperty.Equivalence`、全部 LocallyInduced leaves、
  umbrella、`Definition_4_29_2`、inertia 的 `Cartesian/Stable/StrongTrans`、
  `Cartesian/Pseudofunctor/Construction`、`Projection/Fixed/Equivalence`，以及 locally induced
  two-fibre-product 的 symmetry、graph 和 pseudofunctor consumers。检查同时暴露并修复了三处
  陈旧传递依赖：`Comma/Pseudo` 现直接导入两个 local-property owners；pseudo-pullback symmetry
  删除未使用且不可见的 `Pseudofunctor.StrongTrans` scope；`Groupoids/Bicategory` 直接公开导入
  mathlib 的 `Bicategory.LocallyGroupoid`。这些均是 import/局部环境边界修复，没有在消费者中
  重建 instance。全程未运行 `lake build`。

## 2026-08-03：HomotopyCategory 与 canonical equality transport 再审

- `Bicategory.HomotopyCategory` 的 owner-first surface 已拆成
  `Category/Equivalence/Quotient/Map/Universal` 五个叶子，根 `Bicategory/HomotopyCategory`
  仅作稳定 aggregate。homwise `π₀` 的代表元与消去 API 由
  `mkHom.{eq_iff_zigzag,eq_of_zigzag,eq_of_hom,id,comp,surjective,induction}` 持有，
  locally-discrete projection 的计算统一为 `quotient.{obj,map,map₂,mapId,mapComp}`；到普通 category 的下降由
  `lift.{obj,mkHom,fac,unique,quotient}` 拥有，一般 pseudofunctor 的 functoriality 由
  `map.{obj,mkHom,quotient,id,comp}` 拥有，`functorEquiv.{apply,symm_apply}` 给出 object-level
  factorization equivalence。旧 flat computation 名直接删除，没有 alias。关键 owner 均有 `04SC` tag、直接
  `#check` 和 `#print axioms`。设计复用评级 **A-**；`lift` 已被 setoid components 真实使用，
  经验评级 **B+**，而通用 `map` 与 `functorEquiv` 尚需更多树外消费者验证经验复用度。
- representable slice morphism API 已按责任拆成 `Slice/Map`、`Slice/FullyFaithful` 与
  `Presentation` 三个叶子，`SliceMorphisms` 只作稳定 aggregate。`Slice/Map` 拥有
  `overMap.*` 与 `slice.pullback.*`，`Slice/FullyFaithful` 拥有
  `slice.{functor,eval,evalEquiv}`、`slice.eval.{functor,desc}` 和
  `slice.functor.fullyFaithful`，`Presentation` 拥有
  `Presentation.{map,recover,homEquiv}`；下游可按 owner 直接 import，不保留旧兼容 alias。
- `componentsPresheaf.pseudofunctor` 补上 `04SC` tag。其 `map₂`、`mapId`、`mapComp` 中的
  `eqToHom`/`eqToIso` 不是从任意 theorem 选择 semantic cell：目标 `LocallyDiscrete` 中的
  `2`-cell 和 comparison 本来就由 endpoint equality 唯一决定，等式 owner 分别是
  `componentsMap.{eq_of_hom,id,comp}`。当前这些 equality laws 仍为 statement-stage proof debt，
  因而整个 pseudofunctor 的 axiom audit 会报告 `sorryAx`；后续 proof 阶段应证明这些 laws，
  而不是用 opaque isomorphism 替换 canonical transport。
- `Fiber.forward.iso` 与 `Fiber.forward.functor` 补上 `04WC` tag、根 `#check` 和不重复的 axiom
  audit。`iso` 只沿 mathlib `Functor.Fiber` 对象自带的基点等式运输，再与 pullback 对象的结构
  isomorphism 复合，数据侧无 `sorryAx`；`functor` 的 `sorryAx` 仅来自待证的 identity/composition
  laws。该 API 已被 fiber equivalence、reindex、indexed functor 与 descent 多条真实链使用，
  经验复用评级 **A**。
- 对 category/fibered 相关 `eqToHom`/`eqToIso` 做了逐项只读分类：
  `StrictCostructuredArrow` 的投影计算、`LocallyDiscrete` 的 quotient/components、
  categorical-pullback fiber 的 endpoint transport，以及 cospan 的 private coherence 均为必要
  dependent transport，没有发现“用未证等式制造独立数学数据”的 P0 问题。轻量检查已串行通过
  `Bicategory/HomotopyCategory`、`Fibered/Setoids/Components` 与
  `Fibered/CategoricalPullback/Fiber/Forward`；仅有预期的 statement-stage `sorry` 警告，未运行
  `lake build`。

## 2026-08-03：Yoneda representative 与 explicit pseudo-pullback API 再审

- groupoid-fibred Yoneda 的 concrete owner 现同时提供
  `YonedaSlice.representative.unitIso` 与 `representative.fiberObjIso`。前者把任意
  `G : slice U ⟶ Y` 规范地比较到其 identity-fiber value 的 representative，后者计算
  representative 的 identity-fiber value；unit 的 `.hom.app` / `.inv.app` 直接暴露既有 cleavage
  comparison，不需要 cast、局部 instance 或另选 quasi-inverse。数据与计算声明均有 `0GWI`
  owner tag、根 `#check` 和 axiom audit。
- `PseudoPullback.mkIso` 的两条 cospan legs 已由 endpoint objects 自动推断，六条 component
  computation theorem 同步收敛；symmetry、functoriality、first-fiber、Yoneda collapse 与 inertia
  的全部直接消费者不再重复传入 `F G`。构造器保留 base/fst/snd 三个真实数学输入和 forward
  compatibility，设计复用评级由 **B+** 提升为 **A-**。
- `PseudoPullback.pair` 从同 target 的 `F G : A ⥤ᵇ X` 推广为
  `F : A ⥤ᵇ X`、`G : A ⥤ᵇ Y`，直接落入 `X ×_C Y`；这是构造实际使用的最一般
  层级。计算面按 owner 分为 `pair.obj.*`、`pair.map.*`、`pair.fst`、`pair.snd`，旧 flat 名不留
  alias。`PseudoPullback.ProductSlice.functor` 同步对齐 canonical categorical-pullback API，改为
  `ProductSlice.toProduct`，读出位于 `.obj.hom.*`、`.map.*`、`.comp_forget` 与 `.basedFunctor`。
- generic `fiberIsoClassPresheaf`、Cartesian action 与 groupoid-target action 补齐 `02Y9`/`0CKJ`
  provenance 和直接 `#check`；pseudo-pullback `map`、projection isos、`map₂`、pseudofunctor、
  `mapEquivalence` 以及 isomorphism two-fibre-product 的 presheaf comparisons 补齐 direct axiom
  audits。打印结果中的 `sorryAx` 均随 Prop-valued law/naturality/coherence fields 传播，没有
  concrete carrier、functor component 或 comparison iso 被 whole-declaration `sorry` 隐藏。
- 串行轻量检查已覆盖上述 owner、六个 `mkIso` 消费者、三个 pair/product-slice 消费者以及
  FiberIsoClass 三层 action；目标链扫描没有 `letI`、`local instance`、`local notation`，ReasLib
  到 Chap04 的反向 import 仍为 0。未运行 `lake build`。

## 2026-08-03：固定投影纤维、Yoneda restriction 与 projection 边界再审

- structured/costructured arrow 的态射方程现由中性 owner
  `Functor/{StructuredArrow,CostructuredArrow}/Hom` 对称持有。内禀三角方程、存在性与
  `homEquiv` 不要求结构箭头可逆；逆公式、`homMkInv` 与 `homEquivInv` 只要求数学上实际被取逆的
  单个结构箭头具有 `IsIso`。因此 `FstFiber`/`SndFiber` 不再复制一般 comma-category Hom
  construction，只保留 `exists_hom_{right,left}_iff_map_eq` 两条 groupoid-fibre source
  specialization。设计复用评级 **A**；两个 fixed-projection owners 已形成真实下游，经验评级
  **B+**。
- `BasedCategory.PseudoPullback.SndFiber` 已按 `Basic/FromFiber/Equivalence/Computations` 补成
  `FstFiber` 的完整对偶层，canonical carrier 是 mathlib `CostructuredArrow`。公共参数按 ambient
  cospan 固定为 `(F) (G)`，所有 projection 都是 `PseudoPullback.snd F G`；没有为了机械镜像
  `FstFiber` 而反转调用顺序。由固定第二纤维恢复的结构箭头显式为
  `PseudoPullback.comparison Q.1 ≫ eqToHom (congrArg G.toFunctor.obj Q.2)`，完整同构为
  `comparisonIsoApp Q.1 ≪≫ G.toFunctor.mapIso (eqToIso Q.2)`。`comparisonInverse`、其 readout 与
  `comparisonInverse.obj.hom.isIso` 不要求 groupoid fibration；只有从任意 costructured arrow
  制造 pseudo-pullback Iso 的 forward comparison 及 equivalence 层要求
  `IsFibered.InGroupoids pY`。设计评级 **A-**；目前主要消费者是对偶 API 与聚合检查，树外经验
  复用评级 **C**，不以“形式对称”冒充已有调用量。
- `FstFiber.hom_iff_map_eq` 更名为精确暴露存在量词的
  `exists_hom_right_iff_map_eq`；canonical recovered-isomorphism instance 从扁平
  `comparisonInverse.obj.homIsIso` 收到属性 owner
  `comparisonInverse.obj.hom.isIso`。`SndFiber` 直接采用对应
  `exists_hom_left_iff_map_eq` 与 `.hom.isIso`，没有建立兼容 alias。
- arbitrary-slice Yoneda 的 explicit/chosen `evaluationIso.restrict` 与 `sliceIso.restrict` 不再公开
  展开 `eqToHom (congrArg ...) ≫ Reindex.compIsoApp`。四条 statement 直接使用共享
  `Cleavage.Reindex.specifiedCompIsoApp` / `Chosen.Reindex.specifiedCompIsoApp`，并把 leaf import
  收到真正拥有该 transport 的 `ReindexIso.Transport`。这使 slice theorem 陈述依赖数学 owner，
  而非 reindex implementation 的表达式形状；复用评级 **A**。
- `Fiber/Projection` 已拆成只依赖 concrete `Fiber.Comparison` 的 `Projection/Forward` 与增加
  packaged equivalence 的 `Projection/Inverse`；原 `Projection` 保留为稳定 aggregate，不保留
  声明 alias。显式 reindex equivalence 只导入 `Forward`，不再为使用
  `comparison.{fstIso,sndIso}` 被迫加载 unit/counit/adjointification。forward data 仍由 identity
  components 显式构造，inverse data 仍由 `Iso.inverseCompIso` 规范派生。依赖设计评级 **A**。
- 串行轻量检查通过：`SndFiber` 四叶、其 aggregate、`PseudoPullback.lean`，projection 的
  `Forward`/`Inverse`/aggregate，显式 reindex equivalence，`FstFiber.Basic`、`FromFiber`、
  aggregate，以及 `Lemma_4_42_1.lean`；`YonedaEvaluation/Slice.lean` 也在 canonical-reuse 修改后
  单叶通过。输出只有 statement-stage `sorry`/`sorryAx`。顶层 `ReasLib/CategoryTheory.lean` 的
  既有全树检查仍被无关 baseline（旧 derived truncation、localization rotation、representable
  presentation 等）阻断，不能把它错误记录为本轮回归；本轮所有直接 owner、aggregate 与消费者
  均已独立检查。全程未运行 `lake build`。

## 2026-08-03：高频下游 API、角色层命名与聚合边界收口

- `CartesianBasedFunctor.Indexed.{explicit,chosen}.functor`、
  `Functor.Cleavage.Indexed.comparison` 与
  `FiberedCategoryOver.Indexed.{functor,cell,homFunctor}` 现在是 indexed action 的直接数据
  owner。explicit/chosen 两侧均有 `app`、`naturality.{hom,inv}.app`、`mapHom`、
  `mapHom.toTotal`、`id`、`comp`；bundled `cell` 另有 component、to-total、ext、id/comp，
  hom functor 也有 object/map/component readout。旧 `Explicit`、`Cell.apply`、`Hom.functor`、
  `Property` 角色层均直接删除，没有 alias。设计复用评级 **A**。
- explicit pseudo-pullback 的 cartesian/fibred bundle 直接命名为
  `BasedCategory.PseudoPullback.{cartesianFst,cartesianSnd,fibered}`；显式 cleavage 版本与
  proof-choice independence 分别位于 `.ofCleavage` 与 `.ofCleavage.eq`。纤维重标记层统一为
  `BasedCategory.PseudoPullback.reindex.explicit`、
  `FiberedCategoryOver.PseudoPullback.reindex.chosen` 以及
  `BasedCategory.PseudoPullback.Fiber.reindex.indexed`，两投影 API 位于小写 `.fst`/`.snd`。
  旧 `Cartesian.Fst.apply`、`Fibered.apply`、`Reindex.Explicit/Chosen/Indexed` 等名字均已直接
  迁移，不保留 compatibility alias。设计复用评级 **A-**。
- Pushforward 的 localization 边界现在由 `pushforwardFractions.mem_iff`、
  `Pushforward.Q.{compProjection,compPushforwardProjection}` 与
  `FiberedCategoryOver.pushforward.p` 暴露。map/unit/hom/source-precomposition 的计算与自然性
  分别收到对应数据 owner 下；强笛卡尔判别统一为
  `Pushforward.Q.map.isStronglyCartesian.iffSnd`。这让下游无需展开 localization lifting 或
  comma object 即可重写对象、态射、投影和 lift factorization。设计复用评级 **A-**。
- Inertia 的 absolute/relative、based/fibred 四套 `map₂.ext` 已补齐；Sets/Setoids Hom、
  sets-to-setoids bridge、stack Hom/forgetful functor，以及 category-over/stack slice 的
  restrict/extend API 均补齐双向 round-trip、id/comp、obj/map/map₂ 与 naturality。它们保持
  neutral owner 在前、stack/full-subbicategory specialization 在后，没有重新包装 carrier。
- local-equality quotient 的 cover 判等接口已从 flat 长名直接迁到
  `locallyEqual.of_comp_right_stronglyCartesian`、
  `QuotientTotal.eq_of_cover_comp_stronglyCartesian` 与
  `QuotientTotal.fiberHom.eq_of_cover_comp_stronglyCartesian`。explicit-cleavage owner 与 bundled
  selected-cleavage specialization 采用完全相同的层级，不保留旧 alias；全 Fibered 声明扫描已无
  单段超过 42 字符或超过 3 个大写字母的名字。
- 轻量检查通过：indexed generic 与 bundled aggregates、CategoricalPullback 与 DescentData
  aggregates、四套 Inertia action、sets/setoids/slice 代表性消费者、Pushforward 的 core/map/
  unit/hom/cartesian/source-precomposition/groupoid leaves、`PseudoPullback/{Functoriality,Reindex}`
  及 `PseudoPullback.lean` 全聚合，并包括两个 Chap04 直接入口。最终
  `stacks_project/Chap04.lean`（2630/2630）与 `ReasLib/CategoryTheory/Fibered.lean` 独立总入口也都
  exit 0；输出只有 statement-stage `sorry`/`sorryAx`，未运行 `lake build`。

## 2026-08-03：bilimit facade、choice boundary 与局部 action API 再审

- identity-relative representability 的中性桥接现位于
  `MorphismProperty/Representable/Identity`：`id_iff_hasPullbacksAlong` 负责等价，两个方向分别由
  `id_of_hasPullbacksAlong` 与 `hasPullbacksAlong_of_id` 暴露。Chap04 的 Definition 4.6.4 与
  Lemma 4.6.6 直接复用该 owner；桥接不注册互相反推的 instance，避免 typeclass search loop。
  设计复用评级 **A**。
- categorical-pullback bilimit statement 统一使用 `CatCommSqOver.IsBilimit` facade，而不把
  `toPseudoPullbackCone.toPseudoCone` 的表示细节放入公共 surface。共享的 `Bilimit`、`Biterminal`、
  `LeftLegDiagonal`、`DiagonalBilimit` 与 Chap04 的 Lemma 4.31.11--4.31.14 已全部迁移；facade
  与 canonical cone 定义等价，因此既保持来源语义，也为以后替换 cone presentation 留出边界。
  设计复用评级 **A**。
- bundled composition action 以及 strict slice 的 extend/restrict action 已补齐公开的
  `map.{id,comp}`、`map₂.{id,comp,whiskerLeft,whiskerRight,ext}`。私有 pseudofunctor assembly
  只消费这些公开 law，不再反向成为定理 owner；旧 flat 名直接删除，没有兼容 alias。下游可按
  object map、1-cell map、2-cell map 和 coherence 的实际需要窄用 API。设计复用评级 **A-**。
- bundled fibred-category surface 统一通过 `X.chosenCleavage`、`Y.chosenCleavage`、
  `Z.chosenCleavage` 进入 explicit-cleavage owner；`Local`、`HomPresheaf` 与 `LocalEquality` 不再各自
  公开或展开 `Cleavage.ofIsFibered X.p`。只有仅持有裸 functor `p : S ⥤ C` 的 generic API 继续使用
  `Cleavage.ofIsFibered p`。这把 noncanonical construction 与 canonical bundled choice 的边界固定在
  `CategoryOver.Cleavage`，避免下游依赖重复选择的定义形状。设计复用评级 **A-**。
- neutral `LocallyInducedTwoFibreProduct.map₂` 已形成完整 surface：component readout、naturality、
  whiskering-compatible identity/composition 和 extensionality 均由中性 owner 持有；
  `map.homFunctor` 直接以 `map`/`map₂` 组装并提供 field readout。fibred-category specialization 显式
  固定 `isFibered` object property 与 hom property，只保留 apex、projection、component 等低成本入口。
  在应用层重复包装 `map₂.{naturality,ext,id,comp}` 会在默认 200000 heartbeat 下于声明 header 的
  elaboration 稳定超时，因此这些 wrapper 已删除，而不是提高 heartbeat 或建立 alias；下游直接使用
  neutral owner。中性层评级 **A**，应用 facade 评级 **A-**。
- Inertia projection instance 的泛化角色名已直接改为 `self`、`ofHom`、`ofFaithful`，消除了多个
  无语义的 `.apply` owner；absolute/relative、fibered/setoids/groupoids 的 namespace 层级现在表达
  实例来源而不是调用形式。
- 本轮轻量总入口检查通过：`ReasLib/CategoryTheory/Fibered.lean` exit 0，
  `stacks_project/Chap04.lean` 完成 2631/2631、exit 0。输出只有 statement-stage 已知的
  `sorry`/`sorryAx`，未运行 `lake build`；ReasLib 到 Chap04 的反向 import、实际 `alias`、旧 action
  名、旧 Inertia `.apply` 名和 bundled surface 的裸 `Cleavage.ofIsFibered X.p` 扫描均为 0。
- Pushforward 的上述非 Prop 缺口已经补齐。`Pushforward/Map/TwoCell` 从 prelocalized source
  transformation 出发，经 localization extension 构造实际 `Functor.Pushforward.map₂`，再提升为
  `FiberedCategoryOver.Pushforward.{totalMap₂,basedMap₂,map₂,mapFunctor}`；component、projection、ext、
  identity 与 vertical composition 均有独立 readout。`Pushforward/Pseudofunctor` 对固定
  `u : C ⥤ D` 组装实际 `FiberedCategoryOver.Pushforward.pseudofunctor u`，公开
  `obj`、`map`、`map₂`、`mapId`、`mapComp` 与 hom-functor computation；
  `Pushforward/Equivalence` 复用一般 pseudofunctor equivalence calculus，公开 hom/inv/unit/counit。
  concrete transformation、hom functor、comparison iso 与 pseudofunctor 均为真实 construction，
  `sorryAx` 仅由 statement-stage 的 law/naturality/coherence fields 传播。设计复用评级 **A-**。
- categorical-pullback cospan action 重新核对后不应记作同类数据缺口：中性
  `Limits.CategoricalPullback.{mapFunctor,map,mapNatTrans,mapNatIso,mapIdIso,mapCompIso}` 已覆盖固定
  source/target cospan 间的对象、态射、`2`-cell 与 coherence，projection computation 也完整。
  若未来要把所有 cospan 组织为单一 global pseudofunctor，必须先确定其 source bicategory 与
  universe policy；在没有实际下游需求前不建立形式包装。
- choice boundary 仍有一个诚实限制：pseudo-pullback chosen reindex 的 projection/equivalence 叶中
  保留 8 处 `Cleavage.ofIsFibered`。这些位置要求与 construction 内保存的具体 typeclass witness
  definitionally aligned；直接替换为 bundled `chosenCleavage` 会改变所选 lift。下一步需要证明
  choice-independence 或提供精确 witness bridge，而不是用 definitional equality 强行改写。
- 当前完整 pseudofunctoriality 是“固定基函子 `u`，对 fibred category、cartesian morphism 与
  `2`-cell 作用”。沿基函子本身变化的比较，例如 `id_*` 与 `(u ⋙ v)_*` 对 successive pushforward
  的 equivalence，属于另一层 Beck--Chevalley/迭代 localization API；现有 Chap04 消费者尚未要求，
  因而不把它混入本轮 fixed-`u` owner，也不宣称已经构造。
- raw two-cell surface 进一步补齐为真正的 hom action：
  `Functor.Pushforward.sourceMapFunctor` 以 `sourceMap` / `sourceMap₂` 组装，配套
  `sourceMap₂.{id,comp}` 与 functor obj/map readout；`map₂.compQ_app` 把 localization restriction
  直接化到 component，`FiberedCategoryOver.Pushforward.totalMap₂.app` 暴露 bundled transport 的
  逐点公式。下游不再需要手工对 `map₂.compQ` 使用 `NatTrans.congr_app`，也不需展开
  `FiberedCategoryOver.ofBasedNatTrans`。
- 原 405 行 `Pushforward/Hom.lean` 已按数学强度拆为 `Hom/Precompose`（任意 based functor）、
  `Hom/Cartesian`（异 universe cartesian Hom）与 `Hom/Fibered`（固定 owner specialization），根
  `Pushforward/Hom` 仅为 19 行稳定聚合。public declaration 没有改名，也没有 compatibility alias；
  三叶分别 184/110/168 行。单叶、聚合、Chap08 `Lemma_8_12_8` 与 stack inverse-image Hom consumer
  均轻量检查 exit 0。

## 2026-08-04：full-subbicategory naturality、closure owner 与下游 elaboration 审计

- `ObjectProperty.FullSubbicategory.StrongTrans.Identity.Computations` 现在统一持有
  `toId`/`fromId` naturality 的 `hom`、`inv` ambient computation。由 full subbicategory 提升出的
  StrongTrans 不再要求每个应用层重复展开 induced `Iso`；下游可按 whole iso、正向态射或逆向态射
  的粒度选择最窄 rewrite。中性 owner 与应用 specialization 的分层评级 **A**。
- absolute inertia 的 closure 已形成两级对称 API。中性 `BasedCategory` 层的
  groupoids/setoids/sets 分别公开 `Inertia.map_mem C`，其中基范畴 `C` 是显式参数；stack 层的
  basic/groupoids/setoids/sets 分别公开对应的 `Inertia.map_mem J`。pseudofunctor construction、
  `forget.strongTrans` 与 `identitySection.strongTrans` 共同消费同一个 named closure owner，不再各自
  内联 property lambda。这样类型类闭包证明只有一个稳定来源，且下游 specialization 不暴露
  full-subbicategory 的实现参数。设计复用评级 **A**。
- Stack inertia 的 Basic/Groupoids/Setoids/Sets StrongTrans 均补齐 whole naturality iso 以及
  `hom`/`inv` 的 ambient readout；Sets 的 action/naturality 与 pointwise/pseudofunctor equivalence
  分文件承载。文件保持聚焦，本轮涉及的叶文件均不超过 195 行；没有为了复用保留 alias，也没有
  把 reducible strict-to-ordinary view 强行改成新的 opaque wrapper。设计复用评级 **A-**。
- 完整 aggregate 检查实际暴露并修正了两个跨模块 elaboration 问题：inverse-image
  pseudofunctor 的 choice projection 改为从已有 choice owner 调用 `h.toChoice.homChoice` /
  `h.homChoice`；groupoid `fiberPairClasses` 通过 `sliceFiberClasses` 与
  `YonedaSlice.representative` 定义，避免重新构造同一数学对象时产生 universe 漂移。这两处均是
  owner/projection 边界修正，不是增加应用层 wrapper。
- 定向静态扫描中，残留 closure lambda、旧 `PseudofunctorChoice.homChoice u`、实际 `alias`、
  `:= by`/`by sorry`、`axiom` 与 public `show ... from` 均为 0。轻量总入口
  `lake lean ReasLib/CategoryTheory/Fibered.lean`（调度 2878 个任务）和
  `lake lean stacks_project/Chap04.lean`（调度 2679 个任务）均 exit 0；输出只有现有
  statement-stage `sorry`/`sorryAx` 警告，未运行 `lake build`。

## 2026-08-04：change-of-cleavage owner、双向 representation 与真实下游复用

- 不同 cleavage 的 reindexing 比较现在由中性 `Functor.Cleavage.Reindex` 单独拥有：
  `uniqueAmbientIso` 是实际 ambient data owner，`uniqueIsoApp` 与 `uniqueIso` 分别给出 fiber
  component 和 natural iso；factorization、正逆 naturality、unique、self、symm、trans 均有独立
  statement。`uniqueAmbientIso` 的公理审计只有 `propext`、`Classical.choice`、`Quot.sound`，没有
  `sorryAx`；bundled iso 中的 `sorryAx` 只来自 Prop-valued law fields。设计复用评级 **A**。
- identity-base `IndexedFunctor` 与 `StrongTrans` 已形成双向中性表示层：
  `StrongTrans.toIndexedFunctor`、`IndexedFunctor.toStrongTrans`、两条 round-trip 与
  `StrongTrans.indexedFunctorEquiv`。两边的 naturality iso 都是显式 data owner，identity、composition
  及 `2`-cell coherence 分离为命名 statement；component 与 naturality 的 `hom`/`inv` 均有逐点
  computation。`toPseudofunctor.uniqueStrongTrans` 直接由 `Indexed.comparison.toStrongTrans` 构造，
  不再复制一套 naturality data 和 coherence owner。设计复用评级 **A**。
- change-of-cleavage pseudofunctor equivalence 的公开层已按方向整理为
  `forward.naturality.{hom,inv}.app` 与 `inverse.naturality.{hom,inv}.app`，并补齐 selected
  specialization 的双向 indexed round-trip、逆向 naturality 和 `selectedEquivalence.self`。
  `uniqueStrongTrans.vcomp` 直接对应底层 vertical composition；旧扁平
  `homNaturalityInv`/`invNaturalityInv` 与 `uniqueStrongTrans.composition` 名称已直接删除，不保留 alias。
- 复用已经有实际消费者而非仅有预留接口。`Functor.Cleavage.Descent.change.functor` 直接使用
  `Indexed.comparison.mapDescentData`，其 overlap、pullback comparison 与 total-category readout
  全部只提及 `Reindex.uniqueIsoApp`；`Stack.Basic` 也直接用 `StrongTrans.toIndexedFunctor` 取得
  descent functor。设计评级 **A**，当前经验复用评级 **B+**。
- 2026-08-03 记录的“pseudo-pullback chosen reindex 仍保留 8 处 `Cleavage.ofIsFibered`”限制已被
  后续重构消除，本条明确取代该旧结论。当前对 `PseudoPullback/Reindex/{Chosen,Explicit}` 的源码
  扫描均为 0；choice owner 与 chosen application boundary 已分离。
- 完整入口验证额外发现并修复两个共享 infra 边界：inverse-image
  `PseudofunctorChoice.pushforwardChoice` 的显式基函子 `u` 现在由三个直接消费者明确传入；
  pushforward Hom 的 target-naturality leaf 直接 public import `Pullback.mapCanonical` 的 construction
  owner，不再依赖偶然的传递导入。Chap08 的 `02ZD` 标签仍由 source-facing recall 文件持有，
  ReasLib 中对 imported canonical declarations 的重复且非法 `stacks` attribute 已删除。
- 串行轻量检查通过上述所有 leaf/aggregate、`stacks_project/Chap04.lean` 与
  `ReasLib/CategoryTheory/Fibered.lean`，两大总入口均 exit 0。目标静态扫描中实际 `alias`、`axiom`、
  `:= by`、`by sorry`、public `show ... from`、旧 naturality 名、旧 dot-style
  `pushforwardChoice` 调用及伪拉回 choice 重建均为 0；未运行 `lake build`。
- 仍保留一个诚实边界：现有 pullback/pushforward pseudofunctoriality 固定基函子 `u`。沿基函子变化的
  `id_*`、successive base change 与 Beck--Chevalley 比较需要先确定 source bicategory、universe
  policy 和实际消费者；在这些数学接口未确定前，不建立只有形式外壳的 global pseudofunctor。

## 2026-08-04：fiber-class equivalence 的 choice boundary 与依赖分层

- 原 428 行 `FiberIsoClassPresheaf/Equivalence.lean` 同时混合显式 quasi-inverse、其 universe lift、
  typeclass choice specialization 与 lifted choice specialization。现已按数学输入拆为
  `Equivalence/QuasiInverse`、`QuasiInverse/ULift`、`Choice`、`Choice/ULift` 四个 focused leaf；根文件
  仅为 14 行稳定聚合，四叶分别 152/182/85/93 行。所有既有 declaration 保持原名，没有 alias，
  下游可只导入所需强度。
- property-level 接口补齐 `BasedFunctor.IsEquivalence.fiberClassesIso.inv_eq` 与 lifted
  `fiberClassesIso.ulift.inv_eq`。两者明确表明 inverse 使用已有 `F.asQuasiInverse` choice，不重新选择
  非 Prop data；显式 quasi-inverse 层继续拥有 `hom_eq`、`inv_eq`、component computation 与
  choice-independence。这样需要计算 inverse 的下游可以直接 rewrite，而无需展开 `Iso.symm`、
  `Classical.choice` 或 typeclass implementation。设计复用评级 **A**。
- 聚合验证揭示并修正了一处历史传递依赖：Yoneda collapse 的 `PresheafIso` 实际使用
  `BasedFunctor.QuasiInverse.fiberClassesIso`，现在直接 public import focused `QuasiInverse` owner；
  不使用该 API 的 `Forward` 不再导入整套 equivalence 聚合。该直接消费者及其 `Collapse` 聚合均
  exit 0，说明模块边界与实际数学依赖一致。
- 串行轻量检查通过四个新 leaf、equivalence 聚合、`FiberIsoClassPresheaf` 聚合、Yoneda collapse
  consumer/aggregate、`ReasLib/CategoryTheory/Fibered.lean` 与 `stacks_project/Chap04.lean`；输出只有
  现有 statement-stage `sorry`/`sorryAx` 警告，未运行 `lake build`。
- 仍保留一个诚实的高阶边界：`PseudoComma.map` 对连续 base `1`-morphism 的 composition comparison
  需要把左右 associator 经 opposite variance 与 `changeLegs` transport，并同时给出对象级 comparison
  data、naturality 和更高 coherence。它不是现有 `mapComp` 上可诚实补出的单个等式 statement；在
  source bicategory、universe 与 `3`-cell/coherence policy 未确定前，不添加假的 global action。

## 2026-08-04：bicategorical equivalence calculus 分层与 equality transport API

- 原 382 行 `Bicategory/Equivalence/Calculus.lean` 同时承载 equality transport、基本伴随等价运算、
  mate、等价复合与 hom-category whiskering。现按数学强度拆为 `Calculus/Equality`、`Basic`、`Mate`、
  `Composition`、`Whiskering` 五个 focused leaf，分别 56/203/85/101/59 行；根 `Calculus` 仅为 15 行
  稳定聚合。下游可只导入所需 calculus，而顶层 `Bicategory/Equivalence` 仍提供完整入口。设计复用评级
  **A**。
- equality transport API 直接从旧平铺名 `eqToEquivalence_hom`、`eqToEquivalence_inv` 迁到
  `eqToEquivalence.hom`、`eqToEquivalence.inv`，不保留 alias；新增
  `eqToEquivalence.refl` 作为 reflexive computation。没有公开依赖 equality elimination 具体形状的
  unit/counit 公式：whole-equivalence reflexivity 加 hom/inv readout 已是稳定、fine-grained 的形式化
  surface。`eqToEquivalence` 的非 Prop 数据公理审计仍只有 `propext`、`Classical.choice`、`Quot.sound`，
  没有 `sorryAx`。设计复用评级 **A**。
- 导入边界已经由真实消费者验证并收紧：pseudofunctor coherence 与 strict-pseudofunctor equivalence
  直接导入 `Composition`，pointwise-equivalence inverse 直接导入 `Mate`，mapping、postcomposition 与
  inertia setoids 消费者直接导入 `Basic`。这些缺口是完整聚合检查实际揭示的历史传递依赖，修正后不再
  依赖根聚合的偶然 re-export。
- Chap04 的 Definition 4.29.4 是纯 canonical recall，现直接导入 mathlib 的
  `Bicategory.Adjunction.Adj`；Lemma 4.35.11 只导入 `Calculus.Whiskering`。这保持 source-facing label 在
  Chap04，同时把中性数学 owner 留在 mathlib/ReasLib 的正确层级，不建立教材包装别名。
- 五个 leaf、根聚合、equivalence 总入口及所有受影响直接消费者均串行轻量检查通过。首次
  `ReasLib/CategoryTheory/Fibered.lean` 汇总在 `2870/2898` 遇到一次无源码诊断的 `.olean` 写出缺失；
  失败目标单独重跑立即 exit 0，随后 Fibered 总入口完成 `2898/2898`、exit 0，Chap04 总入口完成
  `2687/2687`、exit 0。旧名、实际 `alias`/`axiom`、`:= by`/`by sorry`、public `show ... from` 与目标
  文件尾随空白扫描均为 0；输出仅有 statement-stage 既有 `sorry`/`sorryAx`，未运行 `lake build`。

## 2026-08-04：cleavage、fiber comparison 与 pseudo-pullback symmetry 的 leaf 分层

- cleavage-to-pseudofunctor 基础设施已按责任拆分：稳定根入口 10 行，`Coherence` 75 行、
  `Construction` 51 行，computations 再分为 `Action` 111 行、`Identity` 81 行和 `Composition` 133 行。
  新增 `toPseudofunctor.mapIdOp.toNatIso`、`mapId.toNatIso`、`mapCompOp.toNatIso` 与
  `mapComp.toNatIso`，让下游可直接取得完整 natural iso，不必逐层重组 component。设计复用评级
  **A**。
- pseudo-pullback fiber comparison 已按方向与强度拆为稳定根入口、`Forward`/`Inverse` 聚合，以及各自
  的 `Construction` 和 `Computations` leaf（175/118 与 120/107 行）。正向、逆向 data owner 与
  computation theorem 分离，所有公开 declaration 保持原名，没有 alias；只需要构造的消费者不再
  被迫导入全部计算 API。设计复用评级 **A**。
- pseudo-pullback swap 原 391 行混合模块已拆为 11 行稳定根入口、128 行 `Construction`、128 行
  `Computations`、两侧各 95 行 projection leaf、126 行 `Comparison` 与 48 行 `Involution`。
  projection comparison、lifted comparison 与 involutivity 现在可以独立导入；公开名称保持不变，六个
  private helper 直接迁到 lowerCamelCase，没有兼容 alias。设计复用评级 **A**。
- 完整入口检查发现 choice owner 与 computation surface 之间的两个真实推断缺口。
  `StackOver.InverseImage.homFunctor` 的八条 object/map readout，以及 `pullbackComparison` 的 ambient
  comparison，现均在实现内部明确使用 `I.sourceChoice`；公开定理仍只要求 canonical owner `I`，没有把
  presentation choice 泄漏给调用者。`pullbackComparison` 的 universe 已在共同变量层固定，避免与
  `Limits.pullbackComparison` 同名时因声明失败而发生错误回退。
- 同一聚合检查还发现 `InverseImage.Existence.nonemptyCanonical` 对 `Limits` 命名空间的历史传递依赖；
  该文件现直接打开实际使用的 namespace，有限极限假设正确出现在公开 statement 中。
- focused leaf、受影响消费者和 `stacks_project/Chap04.lean` 均通过轻量检查；最终
  `ReasLib/CategoryTheory/Fibered.lean` 完成 `2918/2918`、exit 0。输出只有 statement-stage 既有
  `sorry`/`sorryAx` 警告，未运行 `lake build`。
- 目标静态扫描中实际 `axiom`、`alias`、`:= by`、`by sorry`、public `show ... from`、旧 swap private
  名与尾随空白均为 0。完整 `Swap` 只由稳定 `PseudoPullback/Symmetry` 聚合入口导入；其余真实消费者
  均依赖所需 leaf。

## 2026-08-04：pseudo-pullback bilimit 的形状化桥接与 import 强度

- pseudo-pullback bilimit 当前按下游所需数学强度分为 `Basic`、`Lift`、`Lift/Functoriality` 与
  `Equivalence`，稳定根文件只负责聚合；四层分别承担形状化 cone/bilimit、canonical lift、lift 对 cone
  morphism 的作用，以及 apex equivalence。公开 declaration 保持原有数学名称，没有兼容 alias；下游
  无需为一个构造或 computation 导入完整 equivalence calculus。设计复用评级 **A**。
- 通用 `BilimitCone` 与形状化 `PseudoPullbackCone` 之间现在具有双向可读桥接和 roundtrip API；新增
  `BilimitCone.toPseudoPullbackCone.isBilimit` canonical instance，使由通用 bilimit 得到的形状化 cone
  可直接进入 `lift`、uniqueness 与 equivalence API，无需每个消费者手工搬运 `IsBilimit` 证据。
- `Lift/Functoriality` 现在直接导入并打开其公开 statement 实际依赖的 `StrongTrans` naturality scoped
  instances，消除了依靠外层聚合偶然建立 category/bicategory instance 的缺口。该 leaf 可以独立检查，
  其公开类型不再因缺失实例而退化为含 `sorry` 的 elaboration 结果。
- 真实消费者已按最小强度收紧：构造和 bilimit property 使用 `Basic`，cospan mapping 及 fibred diagonal
  comparison 使用 `Lift`，projection comparison 使用 `Equivalence`；仅需要通用 cone bilimit 的 dotted
  arrow postcomposition 直接依赖 `PseudoCone`。完整 `PseudoPullback.Bilimit` 目前只由稳定
  `PseudoPullback` 聚合入口导入，leaf 不再借助根聚合的传递依赖。
- focused leaf、直接消费者、`ReasLib/CategoryTheory/Fibered.lean` 与
  `stacks_project/Chap04.lean` 均通过轻量检查；后两者分别完成 `2928/2928` 与 `2698/2698`、exit 0。
  输出只有 statement-stage 既有 `sorry`/`sorryAx` 警告，未运行 `lake build`。

## 2026-08-04：bilimit predicate facade 的全下游收敛

- `PseudoPullbackCone.IsBilimit` 是 readable cospan-shaped cone 的公共 property owner；
  `.toPseudoCone.IsBilimit` 只是其与通用 Yoneda bilimit 定义之间的 representation path。本轮将
  dotted-arrow postcomposition、locally-induced detection、based/full-subbicategory/locally-induced
  two-fibre-product cones，以及 setoid components 的 pullback preservation statement 全部迁到
  `P.IsBilimit`。数学假设、量词和 theorem direction 均未改变，也没有新增 alias。设计复用评级 **A**。
- ordinary categorical pullback 进一步使用 `CatCommSqOver.IsBilimit`：universe-resized predicate 现在
  写成 `P.resize.IsBilimit`，homogeneous comparison theorem 返回 `P.IsBilimit`，iterated diagonal
  comparison 也只要求 `[P.IsBilimit]`。这样 categorical square、readable bicategorical square 和通用
  `PseudoCone` 各有自己的稳定抽象层，而 representation bridge 只在各 facade 定义处出现。
- Chap04 的 Definition 4.31.2、Lemmas 4.32.3、4.35.7、4.38.4、4.39.4、4.39.8 与 4.44.2 已同步使用
  shape-level facade。全 `ReasLib/CategoryTheory` 与 Chap04 扫描中，`.toPseudoCone.IsBilimit` 只剩
  `PseudoPullbackCone.IsBilimit` 的唯一定义；`toPseudoPullbackCone.toPseudoCone.IsBilimit` 为 0。
- 四个中性 owner 与四个 representative Fibered consumers 均独立轻量检查 exit 0；
  `stacks_project/Chap04.lean` 完整入口 exit 0。`ReasLib/CategoryTheory/Fibered.lean` 已运行到
  `2931/2933`，但被本轮未修改的两个并行新增文件阻断：未跟踪的
  `CartesianBasedFunctor/Postcomposition.lean` 和
  `Stack/Stackification/Pushforward/Pullback.lean` 均在解析阶段报告 `expected token`。本轮相关目标均已
  在该聚合运行中构建通过；没有修改或覆盖这些并行文件，也未运行 `lake build`。

## 2026-08-04：pith restriction 的表示 facade 与命名分层

- `PseudoPullbackCone.toPith` 继续作为任意 bicategory 中可读 pseudopullback cone 的中性数据 owner；
  apex、两条 leg 与 comparison 的计算接口已直接迁到
  `toPith.{pt,fst,snd,iso}`，bilimit-preservation instance 迁到 `toPith.isBilimit`。旧
  `toPith_pt`/`toPithIsBilimit` 等平铺名字被直接删除，没有 alias。数据 owner 的公理审计只有
  `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx`。
- biterminality 需要 readable cone 的 bicategory 结构，因而没有把这一重依赖塞回 80 行的数据叶；新
  `Pith/Biterminal` 叶单独公开 `PseudoPullbackCone.toPith.isBiterminal`。这条 statement 对任意 ambient
  bicategory 和任意 bilimit cone 成立，标准 categorical pullback 只是 specialization，不再拥有一套
  平行原理。设计复用评级 **A**。
- ordinary `CatCommSqOver` 现在直接拥有 `toPith` 以及
  `toPith.{pt,fst,snd,iso}`，下游不再暴露 `.toPseudoPullbackCone.toPith` 的 representation chain。
  Lemma 4.31.4 使用分层名 `catCommSqOver.toPith.isBiterminal`：这忠实表达原文在 `Pith Cat` 中的
  biterminality，同时保留 `catCommSqOver.isBilimit` 作为完整 `Cat` 中更强、可复用的结构 owner。
- 全 ReasLib/Chap04 Lean 源码扫描中旧 `isBiterminalInPith`、`toPith_pt`、`toPithIsBilimit` 均为 0；原始
  `.toPseudoPullbackCone.toPith` 只剩在 `CatCommSqOver.toPith` 定义体中。两个新 leaf、标准 specialization、
  Chap04 单文件及 `stacks_project/Chap04.lean` 均轻量检查 exit 0，章节总入口完成 `2700/2700`；未运行
  `lake build`。

## 2026-08-04：pointwise pullback reindex 的强度分层

- 原 486 行 `Limits/CategoricalPullback/Pseudofunctor/Reindex.lean` 同时承载基础 reindex action、复合
  comparison、恒等 comparison 与 pseudofunctor coherence。现已拆为 `Reindex/Basic`、`Composition`、
  `Identity`、`Coherence` 四个 focused leaf（171/177/161/83 行），原路径缩为 13 行稳定聚合入口。
  所有公开 declaration 保持原名，没有增加兼容 alias；下游可以按所需数学强度导入。设计复用评级
  **A**。
- `Basic` 拥有 `Pullback.Reindex.{transform,functor,fstIso,sndIso}` 及对象、态射、结构同构和 projection
  component 公式；`Composition` 与 `Identity` 分别拥有 objectwise comparison、naturality、natural iso
  及双向 projection readout；`Coherence` 只负责 associator 与两个 unitor 方程。这一边界与组装
  pseudofunctor 所需数据逐层一致，不把高阶 coherence 强加给只做逐点计算的消费者。
- 真实 explicit-fiber 消费者已同步收窄：`Construction/Basic` 只导入 generic `Reindex.Basic`，
  `Composition` 与 `Identity` 各自直接导入对应 generic leaf；完整 pointwise pseudofunctor 的
  `Construction` 直接导入 `Reindex.Coherence`。四个消费者均独立轻量检查 exit 0，证明这些 leaf 的
  public import 闭包完整，不依赖根聚合的偶然 re-export。
- 四个新 leaf、原 `Reindex` 聚合、完整 pseudofunctor construction 与 `stacks_project/Chap04.lean` 均
  轻量检查 exit 0；章节总入口完成 `2700/2700`。数据 owner 的公理输出含 statement-stage proof-law
  `sorryAx`，具体 functor、对象与态射数据仍由显式构造提供；未运行 `lake build`。

## 2026-08-04：Fubini 与 change-of-index 的下游计算闭包

- `DiagramOfCocones.swapIso` 现有 `swapIso.{hom_ι,inv_ι}`，逐个说明 `(i,j)` 的 nested coprojection
  如何变为另一顺序 `(j,i)` 的 coprojection；对偶 `DiagramOfCones.swapIso.{hom_π,inv_π}` 给出两方向
  projection 公式。四条均为 `[simp, reassoc]` statement，下游不再需要展开
  `coconePointsIsoOfEquivalence`/`conePointsIsoOfEquivalence` 或重新使用 universal-property ext。设计复用
  评级 **A**。
- `colimitPreNat` 与 `limitPreNat` 除已有 `.app` 外，新增 `.id_app` 与 `.comp_app`。这些接口直接表达
  索引函子恒等和复合的 component coherence，端点采用 mathlib 的 `Functor.leftUnitor`，数学内容复用
  `colimit.pre_pre`、`colimit.pre_id`、`limit.pre_pre` 与 `limit.id_pre` 的 canonical orientation，没有另造
  平行 pseudofunctor 包装。
- Chap04 的 Lemmas 4.14.8、4.14.9、4.14.10 recall surface 已包含这些新计算入口。两个 Fubini leaf、
  Fubini 聚合、change-of-index owner 及三个 Chap04 单文件均轻量检查 exit 0；完整 Chap04 总入口最终
  exit 0。

## 2026-08-04：presheaf representability 与 fully-faithful slice 的抽象层级

- `Functor.relativelyRepresentable.sections_iff_pairwisePullbacks` 继续不要求 `C` 上任何极限；
  `diag_iff_pairwisePullbacks` 与 `diag_tfae` 的假设由 `[HasPullbacks C]` 精确弱化为
  `[HasBinaryProducts C]`。不同 representable sources 需要借 `U ⨯ V` 合并，而 statement 中的 pullback
  位于 presheaf category，本身不要求 `C` 有 pullbacks。`#check @...diag_tfae` 确认未捕获额外实例，
  原 Chap04 consumer 仍向后兼容。设计复用评级 **A**。
- 中性 `CostructuredArrow.overEquivalence.ofFullyFaithful` 不再只是一个裸 equivalence。inverse/post
  方向现有严格 `.obj.{left,hom}` 与 `.map.left` 公式；chosen forward inverse 通过 canonical
  `functor.obj.leftIso`、其双向结构方程和 map naturality 暴露，不虚构 choice-dependent object equality，
  也不在公共 surface 暴露 `eqToHom`。
- 新 `overEquivalence.ofFullyFaithful.mapIso` 给出随目标箭头的 postcomposition naturality，拥有显式
  `mapIsoApp`、naturality 以及 `.hom.app.left`/`.inv.app.left` readout。`leftIso` 的非 Prop 数据公理审计
  只有 `propext`、`Classical.choice`、`Quot.sound`；`mapIsoApp`/`mapIso` 的 `sorryAx` 仅来自 triangle 与
  naturality proof fields。
- generic owner、representable-elements specialization、Chap04 Example 4.38.7 与完整
  `stacks_project/Chap04.lean` 均轻量检查 exit 0；旧平铺名、实际 `alias`/`axiom`、`:= by`、
  `by sorry`、public `show ... from` 与尾随空白扫描均为 0，未运行 `lake build`。
- `ReasLib/CategoryTheory.lean` 聚合检查中，本轮相关模块及 `ReasLib.CategoryTheory.Fibered` 均已构建
  通过；总入口随后被本轮未修改且工作树中 clean 的
  `DerivedCategory/Functor/Exact/Bounded/Homology/Naturality.lean` 阻断，该文件引用当前不存在的
  `Plus.map`、`Minus.map` 与 `Bounded.map`。单独重跑同样复现，因而这是独立的 shared-lib 基线问题，
  不是本轮 import 或 API 回归。

## 2026-08-04：下游代表元、分量余极限、弱逆与 homology API 闭包

- concrete filtered-colimit 基础层现在同时提供任意 preserved cocone 与 canonical colimit 的单元素代表、
  单个代表元等式、有限族共同代表和有限族等式共同见证。`ModuleCat.FilteredColimits`、
  `CommRingCat.FilteredColimits` 与 `CommAlgCat.FilteredColimits` 各自提供领域化 facade，下游无需显式传递
  forgetful functor 或 preservation instance。`CommAlgCat` 的接口诚实保留 `[UnivLE]` 边界，没有用错误的
  `max` universe 包装掩盖基环与 algebra carrier 的同宇宙要求。
- connected-components 余极限已直接接受原 diagram `F : J ⥤ C`。`componentColimitCocone` 拥有
  `desc`、`fac`、`uniq`、`isColimit`，`componentColimitIso` 拥有双向 coprojection 公式、`colimMap` 以及
  双向 naturality；消费者不再需要先沿 `decomposedEquiv` 重索引，也不需要整形状的 colimit instance。
- `ModuleCat.uliftFunctor` 下的 colimit-preservation instance 与 `forget₂Iso` 采用 owner-based 分层名称，
  后者公开 naturality 和双向 component 计算。旧平铺名称已直接移除，没有 alias。
- short-complex homology 现由 variance-neutral `DiagramHomology`、`LimitHomology` 与
  `ColimitHomology` 分层拥有。limit/colimit comparison 均有双向 leg 公式、diagram naturality、单 diagram
  preservation bridge 与 exact-shape preservation instance；product API 是一般 limit API 的离散特化。
- biequivalence 现在有显式 chosen pseudoinverse：object、`1`-cell、`2`-cell、identity/composition
  comparison 均为具体数据，coherence 才保留 statement-stage proof debt。左右 comparison equivalence、
  `mapImage.transport`/`mapImage.natIso`/`mapImage.iso` 的 functorial 和 `2`-cell naturality API、
  `chosenInverse.mapFunctor`、整体 transformation 与 inverse naturality 读出，以及最终
  `chosenWeakInverse` 分布在独立 leaf 中，根文件仅聚合。旧扁平名已直接删除，没有 compatibility alias。
- `Concrete/Comparison` 进一步把“目标 cocone legs 逐层单射”与“目标 legs 联合覆盖”拆成独立的
  injective/surjective 条件，并提供组合后的 bijective criterion；任意 chosen cocone 与 canonical colimit
  均有入口。这样 direct-limit comparison 不必在每个代数领域重复 representatives 与共同 stage 论证。

## 2026-08-04：选择无关性、抽象代表元与自然性闭包

- essentially constant diagram 的 selected cone/cocone 现通过独立
  `Filtered/EssentiallyConstant/Limits/Comparison` leaf 连接 mathlib 的 chosen `limit`/`colimit`。
  `colimitIso`、`limitIso` 及双向 `ι`/`π` 公式让下游直接计算，不再手工调用
  `coconePointUniqueUpToIso`/`conePointUniqueUpToIso`。full-subcategory comparison 已改用该中性 owner；
  Chap04 Lemma 4.22.3 暴露发现入口。设计复用评级 **A**。
- filtered/cofiltered modulo kernel 新增独立 `Transport` leaf：`ofIso`/`iff_of_iso` 处理 diagram 的自然同构，
  `whiskerEquivalence`/`whiskerEquivalence_iff` 处理索引范畴等价。API 不要求额外 filtered 实例，也不把
  quotient 的具体实现泄漏给调用者；Definitions 4.19.1 与 4.20.1 已同步 recall。设计复用评级 **A**。
- 左右 fraction Hom-colimit 新增 `Representatives` leaf。`fractionToColimit` 是显式非 Prop 数据，配套
  `equiv`/`equivTo` 的 forward 与 inverse computation，因而抽象 `HasColimit` 用户无需降到
  `ColimitType` 才能表达分式代表元。两侧数据 owner 的 `#print axioms` 只有 `propext`、
  `Classical.choice`、`Quot.sound`，没有 `sorryAx`；对应 Chap04 两个 localization recall 已接入。
  设计复用评级 **A**。
- chosen right internal Hom 的选择比较已扩展到嵌套对象：`uniqueIso.app.nestedIso` 明确处理外层 choice
  变化和内层参数反变，双向 component 公式及 `compTranspose` compatibility
  避免下游重建 transport。独立 `Naturality` leaf 又补齐 `coev_natural_parameter` 与联合
  `coev_natural`，因此 evaluation/coevaluation 的两变量自然性表面完整。Remark 4.43.12 已同步 recall；
  新 leaf 与 Chap04 consumer 均轻量检查 exit 0。设计复用评级 **A**。
- 一般 right internal Hom 的 identity transpose 与两条 adjunction triangle identity 已放入独立
  `Computation` leaf；braided-closed specialization 则由 `BraidedClosed/Source` 直接桥接
  `MonoidalClosed.Source.{comp,tensor}`、`tensorInternalHomUnit` 与 `Source.Iterated.map`。因此教材层的
  source-order 表达和 bundled right-oriented 表达共用同一数学构造，下游不必在两套 owner 之间重新
  证明等式；所有 theorem body 均保持 statement-stage 的 `:= sorry`。设计复用评级 **A**。
- 原先相同数据分别命名为 braided `braidedCompTranspose` 与 symmetric `compTranspose`，后者只是前者的
  无内容包装。本轮直接保留唯一 canonical 名 `compTranspose` 并把假设弱化到 `[BraidedCategory C]`；
  choice comparison、dualizable invertibility、source-order bridge 和所有 consumers 均直接迁移，旧名
  全库扫描为 0，没有 alias。设计复用评级 **A**。
- 原 357 行 `RightInternalHom.lean` 已直接拆为 `Basic` 197 行、`Adjunction` 108 行、`Enrichment` 89 行
  和 `Naturality` 59 行，原路径缩为稳定聚合。结构、数据、adjunction calculus、enriched laws 与变量
  自然性现在各有独立 import 强度；comparison、braided-closed、dualizable、dual、bimodule internal Hom
  与 computation consumers 已改为直接依赖 `Basic`。所有 declaration 原名迁移，没有 alias；四个 leaf
  与根聚合均独立轻量检查 exit 0。设计复用评级 **A**。

## 2026-08-05：locally-induced strong transformation 的构造/读出分层

- `Bicategory/LocallyInduced/StrongTrans` 原先把任意 pseudofunctor lift、strict specialization、
  `toId`/`fromId` 以及所有 ambient readout 混在一个文件中；现拆为
  `StrongTrans/Construction`（301 行）与 `StrongTrans/Computations`（223 行），稳定旧路径缩为
  16 行聚合入口。构造叶只承担 concrete component、comparison 与 coherence assembly，读出叶只承担
  `.app.toAmbient` 和 `.naturality.{hom,inv}.toAmbient`，下游可按数学强度选择 import。设计复用评级
  **A**。
- public declaration 名称保持数学 owner 的层级（`StrongTrans.{lift,liftStrict,toId,fromId}`），
  没有保留平行 alias；原有 `LocallyInduced.lean`、cartesian inertia stable transformation、
  locally-induced two-fibre-product projection consumer 与 `stacks_project/Chap04.lean` 均通过轻量
  检查。输出只有 statement-stage 既有 `sorry`/`sorryAx`，未运行 `lake build`。
- relative fibred-inertia 的 comparison facade 又补齐了
  `pseudofunctor.mapId.{hom,inv}.toBased` 与 `pseudofunctor.mapComp.{hom,inv}.toBased`。这些是对同一
  `BasedFunctorIso.lift` owner 的原子 projection，而不是新的 comparison data；下游可以直接重写
  ambient cell，不必先展开 lift 再投影。该叶保持 statement-only，轻量检查通过，设计复用评级 **A**。
- 同一 comparison 约定已对齐绝对 fibred-inertia pseudofunctor：新增
  `FiberedCategoryOver.Inertia.pseudofunctor.mapId/mapComp.{hom,inv}.toBased`，右侧直接使用
  `BasedCategory.Inertia.mapIdIso/mapCompIso`，不复制 `mapIdIso`/`mapCompIso` 数据，也不保留裸
  `.hom` 兼容名。绝对 computations leaf 独立检查通过，设计复用评级 **A**。
- 绝对与 strict fibred-inertia packaged action 现在同时提供 `map`、`map₂`、local `mapFunctor` 的
  `toBasedFunctor`/`toBasedNatTrans` 读出；固定 `FiberedCategoryOver.Inertia.map₂` 也有同名的语义化
  `toBasedNatTrans` 投影。它们只是已有 neutral `BasedCategory.Inertia` owner 的 projection theorem，
  不生成第二份 `2`-cell 数据，且把 structural `.hom` 与 downstream semantic projection 分开，设计复用评级
  **A**。
- comparison facade 进一步补齐了逐对象层：绝对与 strict 使用
  `pseudofunctor.mapId/mapComp.{hom,inv}.app` 直接落到 `BasedCategory.Inertia.mapIdIso/mapCompIso.app`；
  relative 使用 `pseudofunctor.mapId/mapComp.{hom,inv}.app` 直接落到 `basedPseudofunctor` 的对应
  component。这样下游可在整条 cell、based cell、单个 component 三个粒度选择重写，不必先展开
  `BasedFunctorIso.lift` 或重复调用 `mapIdIso.hom.app`，设计复用评级 **A**。
- 原 345 行 `Cartesian/Map/Absolute` 已按 owner 职责拆为 `Construction`（91 行）、
  `Computations`（134 行）与 `Comparisons`（不足 200 行），旧路径仅保留稳定聚合入口。所有原声明
  直接迁移且保持名称；四个 comparison cell 投影进一步统一为
  `mapIdIso/mapCompIso.{hom,inv}.toBased`，把 based cell 与真正的
  `.app.underlying` 总范畴箭头区分开。没有 compatibility alias，设计复用评级 **A**。
- 相邻的 `Cartesian/Map/Relative` 也按相同规则拆为 `Construction` 与 `Computations`：前者唯一拥有
  invertible-square map 和 `toInertia` 的 concrete cartesian data，后者集中提供 based/total functor、
  object、automorphism 与 underlying-arrow 读出。旧路径仍是薄聚合，声明没有复制或 alias；只需要
  concrete map 的下游不再被迫导入全部 simp API，设计复用评级 **A**。
- `toInertia.naturalityIso` 的 generic cartesian、groupoid 与 setoid specialization 现统一使用
  `.{hom,inv}.toBased` 表示整条 based comparison cell；`.{hom,inv}.app.underlying` 专用于逐对象的
  total-category arrow。三层路径完全平行，旧 `.underlying` cell 名直接移除且全库无消费者，设计复用
  评级 **A**。
- 原 259 行 `Cartesian/Detection` 已拆成 `Detection/Relative` 与 `Detection/Absolute`，旧路径缩为
  11 行聚合。relative 叶独立拥有一般 `RelativeInertia` lift/strong-cartesian detection 及 based
  `forget`、`identitySection`、square `map`、`toInertia` preservation；absolute 叶只在其上增加 self-inertia
  detection 与 absolute preservation。relative/absolute map construction、`cartesianForget` 和 groupoid
  closure 均改为窄 import，避免通过 relative API 无意带入 absolute 层，设计复用评级 **A**。

## 2026-08-05：pseudo-comma arrow action 中性化

- 原 `Cartesian/Pseudofunctor/Relative/ToBased/Construction` 用 281 行针对
  `FiberedCategoryOver.toBased` 手工重建 pseudo-comma object、square、`2`-cell、identity/composition
  comparison 与全部 pseudofunctor coherence。该实现实际只依赖一个任意 pseudofunctor，现已抽到
  `Pseudofunctor.mapArrow`，与 mathlib 的普通范畴 `Functor.mapArrow` 同层建模；fibred specialization
  缩为 48 行直接定义，不保留旧 implementation 或 compatibility alias，设计复用评级 **A**。
- 中性 `MapArrow/Computations` 完整公开 object 的 left/right/hom、square 的 left/right/cell/cellIso、
  `2`-cell 的 left/right，以及 `mapId`/`mapComp` 的 hom/inv 两方向端点。对一般 pseudofunctor，后两者
  精确落到 `H.mapId` 与 `H.mapComp`，而不是错误地宣称为恒等 cell；这使非 strict 下游也可直接
  rewrite，且无需展开 private endpoint projection 或 pseudo-comma assembly。
- fibred `toBased` facade 同步补齐八条 comparison endpoint 公式，并继续保留领域语义下的
  obj/map/cellIso/map₂ 名称。固定应用可只使用短的 `toBased.*` API；需要跨领域复用时直接使用
  `H.mapArrow.*`。`Bicategory.Comma` 与 `ReasLib.CategoryTheory` 总入口均导出中性 owner。
- Cartesian strict 与 ordinary pseudofunctor facade 现均按 `Action` / `Comparisons` 分层，原
  206/205 行文件缩为 13 行聚合，focused leaves 均不超过 133 行。新增
  `strictPseudofunctor.{map_id,map_comp}` 与 `pseudofunctor.{map_id,map_comp}`，使 Cartesian API
  与 Groupoids/Setoids 的 strict action 对齐；下游需要 on-the-nose 计算时不再访问裸
  structure field 或绕经 comparison isomorphism。原声明全部直接迁移，无 alias。
- relative packaged pseudofunctor 的 249 行 computation facade 同样拆为 `Action`（129 行）与
  `Comparisons`（144 行）；前者保持 map/map₂/mapFunctor 与 whiskering，后者专门提供
  `BasedFunctorIso.lift` 的 hom/inv/component 读出。分层编译还揭示 strict comparison 曾依赖旧缓存
  获取 `Map.Absolute.Comparisons`，现已改为直接 import 真实 owner，设计复用评级 **A**。

## 2026-08-05：relative inertia action 与 transformation 的下游 API 闭包

- fibred `toBased` 的 computation facade 已进一步拆为 `Computations/Action`（170 行）和
  `Computations/Comparisons`（134 行），原路径缩为 15 行聚合。除原有 object、square、`2`-cell 与
  identity/composition comparison 公式外，action 叶新增 `toBased.map.cell`、
  `toBased.map.cellIso.hom` 和 `toBased.map.cellIso.inv`；下游现在能分别在原始 cell、bundled
  invertible cell 和其两个方向上 rewrite，不需展开 generic `Pseudofunctor.mapArrow` 实现。设计复用评级
  **A**。
- based absolute inertia 的 strict 与 ordinary pseudofunctor 均新增直接的
  `map_id`/`map_comp` 定律。这些 theorem 与已有 `mapIdIso`/`mapCompIso` comparison API 各司其职：
  前者服务 on-the-nose functor 计算，后者服务 bicategorical coherence；Cartesian 和非 Cartesian
  consumers 不再需要访问 pseudofunctor structure field。Chap04 的公开发现入口已同步 `#check` 四条
  定律，设计复用评级 **A**。
- `BasedCategory.Inertia.pseudoComma` 的 relative action 从单个 256 行文件拆为
  `Action/Construction`（163 行）与 `Action/Computations`（144 行）。construction 唯一拥有 map、
  component、`map₂`、local `mapFunctor` 与 `mapIso` 数据；computations 集中提供 object、automorphism、
  square、component、underlying arrow、naturality、extensionality 以及 iso 双向读出。comparison、
  `toInertia` 和 Cartesian construction 已改为直接 import 所需 leaf，没有 parallel alias。设计复用评级
  **A**。
- relative pseudofunctor 本身也分为 `Pseudofunctor/Construction`（163 行）和
  `Pseudofunctor/Computations`（122 行），稳定路径仅作聚合。前者只依赖真正的 comparison owner 并组装
  coherence；后者统一公开 `obj`、`map`、`map₂`、`mapFunctor`、`mapId`、`mapComp` 六个字段桥，并保留
  generic `Pseudofunctor.mapEquivalence` 的集成检查。这样 action 数据、coherence 数据和 field readout
  可以独立导入，设计复用评级 **A**。
- `BasedCategory.Inertia` 的 strong transformations 已按数学对象拆为 `StrongTrans/Forget`（180 行）和
  `StrongTrans/IdentitySection`（187 行），原路径缩为 12 行聚合；各 leaf 同时拥有 concrete
  transformation、naturality iso 和 downstream readout。公开名字保持原 owner 层级，内部 implementation
  互不泄漏，也未保留 compatibility alias。Cartesian、groupoid、setoid 的代表性直接 consumers 均通过
  轻量检查，设计复用评级 **A**。
- 本批 focused leaves、两层稳定聚合、`Functoriality.lean`、`Cartesian/Pseudofunctor.lean`、
  `Cartesian.lean` 与完整 `stacks_project/Chap04.lean` 均通过 `lake env lean`。全量
  `ReasLib/CategoryTheory/Fibered.lean` 的继续检查被未改动的
  `Stack/InSetoidsOver/TwoFibreProduct/Pseudofunctor/Equivalence.olean` 缺失阻断；该环境/cache 问题不在
  本批 inertia API 的依赖闭包内。静态检查未发现 alias、`axiom`、`by sorry`、公开实现名泄漏或超长新
  leaf；statement-stage proof debt 仍只位于 theorem/coherence 的 Prop 字段。

## 2026-08-06：based functoriality spine 与 packaged facade 对齐

- based `Map.lean`（195 行）已拆为 `Map/Construction`（97 行）与 `Map/Computations`（129 行），根路径
  缩为 11 行聚合。relative/absolute map 的 concrete owner 与 `toFunctor`、object、automorphism、
  underlying-morphism、square-component 读出完全分离；只构造 square 的 relative action、comparison、
  naturality 和 detection consumers 已改为直接依赖 construction leaf。声明名保持不变，没有 alias，设计
  复用评级 **A**。
- based `NatTrans.lean`（212 行）已拆为 `NatTrans/Construction`（116 行）、`Computations`（123 行）和
  `Whiskering`（70 行）。`map₂.component.comm`、`.naturality`、`.isHomLift` 现在是可复用的 public
  component owner；`map₂.app.underlying`、`mapIso.{hom,inv}.app.underlying` 等 projection 直接可用，
  不必展开 `BasedNatTrans`。原路径为 12 行聚合，公开 owner 名没有复制，设计复用评级 **A**。
- ordinary based-inertia packaged computations 已按 `Computations/{Action,Naturality,Comparisons}` 分层，
  原 130 行文件缩为 12 行聚合。Action 叶补齐 `map.toFunctor`、`map.obj.{underlying,aut}`、
  `map.hom.underlying`、`map₂.toNatTrans`、`map₂.app`、`map₂.app.underlying`、`map₂.naturality` 和
  local-hom projections；Comparisons 叶补齐 identity/composition comparison 的 hom/inv component 与
  underlying-arrow 公式；Naturality 叶集中 forget/identity-section 的 1-/2-cell transport。其粒度与
  neutral `CategoryTheory.Inertia` 及 fibred Cartesian facade 对齐，设计复用评级 **A**。
- absolute 与 relative pseudo-comma 的 comparison component naturality/verticality 从 private
  `app_naturality`、`app_isHomLift` 直接迁为 `app.naturality`、`app.isHomLift`，旧名未保留。下游构造
  `BasedNatIso.ofComponents` 或 lift 时可直接复用 canonical witness，设计复用评级 **A**。
- Sets、Setoids、Groupoids 三个 typed absolute-inertia `Computations` 叶不再依赖旧的总聚合；它们现在
  分别直接导入 `Functoriality.Strict`、`Computations.Action` 与 `Computations.Comparisons`，因此只带入
  strict 字段、action readout 和 comparison readout。三个叶均独立轻量检查通过，typed 下游的 import
  边界与中性 owner 保持一致，设计复用评级 **A**。
- `4_34_2_3.lean` 现在同时发现 based packaged computation、两类 neutral strong transformation、fibred
  map/map₂/pseudofunctor、fibred strong transformations、`toBased` 的 cell/cellIso 双向公式，以及中性
  `Pseudofunctor.mapArrow`。重复的 `mapFunctor` 与 pseudo-comma `map₂.app` discovery 已删除；source-facing
  based statements 没有被 fibred specialization 替换。
- 本轮 focused leaves、正确缓存路径下的 comparison/strict/functoriality aggregates、五个扩展后的
  Chap04 discovery/recall 文件与完整 `stacks_project/Chap04.lean` 均通过 `lake env lean`。新 leaf 均有
  独立 docstring，proof body 保持 `:= sorry`，没有 `axiom`、alias 或公开实现包装；architecture 与目标
  目录静态扫描也已完成，未发现旧 private 名称、公开 `show ... from` 或超长新声明。

## 2026-08-06：typed inertia owner、2-cell 边界与 relative transformation 分层

- `Fibered/Groupoids/Hom` 与 `Fibered/Setoids/Hom` 现各自拆为
  `Hom/{OneCell,TwoCell,Fiber,Equivalence}` 四个职责叶；原 `Hom.lean` 只保留薄聚合。每套都提供
  `toBasedFunctor/toFunctor`、`toBasedNatTrans/toNatTrans`、`ofBasedFunctor/ofBasedNatTrans` 的 round-trip、
  identity/composition 与 fiberwise readouts。这样 induced-bicategory 的 `.hom` 只存在于 owner 内部，
  下游使用语义投影；四个叶均低于 150 行，设计复用评级 **A**。
- Groupoids/Setoids inertia 的 direct typed owner 计算也按 `Computations/{Map,TwoCell,Functoriality}`
  分层；`Map` 负责 `toBasedFunctor/toFunctor/obj/aut/hom`，`TwoCell` 负责 component/underlying/
  naturality/extensionality/whiskering，`Functoriality` 负责 local-hom、`mapIso` 和 comparison。原总文件
  仅作聚合，绝对 pseudofunctor 公式同步改用 direct owner 和 semantic projections，避免 `.hom` 实现泄漏。
- Sets、Setoids、Groupoids 现在都拥有直接 typed inertia action owner；`InSets/Hom` 同样提供
  `toBasedNatTrans/ofBasedNatTrans/toNatTrans` 边界，三个 specialization 的 `map₂`、local-hom 与
  `mapId/mapComp` comparison readouts 都采用相同的语义命名。所有 concrete data 都由 neutral based
  owner 经各自 induced-bicategory constructor 提升，而不是从 pseudofunctor 字段反向抽取，设计复用评级 **A**。
- relative pseudo-comma forgetful与identity-section strong transformations 现分别拆为
  `StrongTrans/{Forget,IdentitySection}/{Construction,Computations}`，旧文件和顶层路径均为薄聚合。
  Concrete component/naturality/isHomLift/coherence 只在 Construction，`app` 与 naturality readout 只在
  Computations；该 API 明确采用稳定特化 `BasedCategory.{vS,max w vS}`，因为 arbitrary-universe 的
  `pseudofunctor` 输出与 `PseudoComma.fst` 的目标 universe 不一致，不能诚实地伪装成泛化声明。
- `4_34_2_3.lean` 的 discovery block 已显式区分 `BasedCategory.RelativeInertia` 与
  `FiberedCategoryOver.RelativeInertia`，并覆盖 relative StrongTrans、typed owners、semantic 2-cell
  projections 与 generic `Pseudofunctor.mapArrow`。刷新相关 `.olean` 后，所有 focused leaves、聚合根、
  `ReasLib/CategoryTheory/Fibered/Inertia/Functoriality.lean` 和该 Chap04 文件均通过 `lake env lean`；输出
  仅含 statement-stage 的既有 `sorry` 警告，未运行 `lake build`。

## 2026-08-06：typed computation leaves 与 induced-cell 语义边界

- Groupoids、Setoids 与 Sets 的 absolute-inertia `Computations` 已从单个约 280 行文件拆为
  `Computations/Action`（object、map、map₂、local hom action、严格/普通 on-the-nose laws）和
  `Computations/Comparisons`（`mapId`/`mapComp` 及两方向 `toBasedNatTrans`）。根路径仅作聚合，声明直接
  迁移，没有 alias；每个 leaf 均可单独导入并通过轻量检查，设计复用评级 **A**。
- LocallyInduced generic `StrongTrans`、`liftTo` 和 `liftFrom` 的 naturality readout 现在都以
  `LocallyInducedBicategory.Iso.toAmbient` / `InducedBicategory.Iso.toAmbient` 表述。`.hom.hom` 只保留在
  concrete constructor 与 projection owner 内部，应用层不再依赖 hom-category 的实现字段；这使同一读出
  可迁移到其他 full-sub/locally-induced 构造，设计复用评级 **A**。
- FullSubbicategory 的 pseudofunctor 入口已缩为稳定聚合，construction、map/comparison computations、
  StrongTrans lift/liftFrom/liftTo 与 identity computations 各自拥有独立叶；comparison/naturality 的
  ambient 读出统一使用 `InducedBicategory.Iso.toAmbient`。严格 slice 的逆向接口直接使用
  `StrictPseudofunctor.IsStrictInverse.toWeakInverse`，移除了无数学内容的 wrapper，设计复用评级 **A**。
- fixed relative-inertia equivalence 进一步按 `Equivalence/{Construction,Computations/{Unit,Counit}}`
  分层；groupoid fixed-pseudo-pullback 采用相同布局。unit 的 underlying component 统一命名为
  `unit.app.underlying.{hom,inv}`，counit 则统一为 `counit.app.{base,fst,snd}.{hom,inv}`，把
  pseudo-pullback 投影层放在方向层之前，避免下游依赖不稳定的字段路径。两个根入口仍显式导出
  construction、computations 与 projections，设计复用评级 **A**。
- typed absolute-pseudofunctor action/comparison leaves 收紧为 construction 与 focused comparison
  imports；projections 不再由 action leaf 反向带入，而由 Groupoids/Setoids/Sets 的根 aggregate 显式导出。
  这使只消费 `map`/`map₂` 的下游不会隐式导入完整 functoriality 树，设计复用评级 **A**。
- LocallyInduced 的 generic strong-transformation computations 已拆为 `Lift`、`LiftStrict`、`ToId`、
  `FromId` 四个 focused leaves；FullSub 的 lift comparisons 也单独拥有 `mapId/mapComp` 的 ambient
  projections。private coherence helpers 直接改为 lowerCamelCase，没有保留 alias，设计复用评级 **A**。
- LocallyInduced 的 `isoMk` 与 unitor/associator readouts 已集中到 `Iso` leaf，并统一使用
  `*.toAmbient.{hom,inv}`；`Construction` 不再把 `.hom.hom` 作为公共 coherence API。`Morphisms` 只保留
  `mkHom₂` 与 extensionality，形成单向 `Construction → Morphisms → Iso` 依赖，避免 semantic projection
  叶反向依赖 construction aggregate，设计复用评级 **A**。
- Sets inertia 补齐与 Groupoids/Setoids 平行的直接 `map`、`map₂`、`mapFunctor`、`mapIso` owner，以及
  `mapIdIso`、`mapCompIso` comparison owner。absolute strict/ordinary pseudofunctor 的 action 与 comparison
  字段现在分别有 `[simp]` 桥落到这些直接 owner；下游可以只在需要整体 pseudofunctor 时接触 structure
  field，普通 map/2-cell/comparison 证明直接使用 typed API，设计复用评级 **A**。
- Sets direct computation API 已按 `Computations/{Map,TwoCell,Functoriality}` 分层，原 `Computations.lean`
  缩为薄聚合；comparison 另按 `Comparison/{Identity,Composition}` 分叶。每个 computation/comparison 叶均
  可独立导入，component、underlying arrow、naturality、extensionality 与 whiskering 公式不需要展开
  `ofBasedFunctor`、`ofBasedNatTrans` 或 `InducedBicategory.isoMk`，设计复用评级 **A**。
- Groupoids、Setoids、Sets 的 absolute transformations 都已拆出独立 `Naturality` 叶；原 packaged
  `pseudofunctor.{forget,identitySection}.naturality(₂)` 声明直接迁移，没有 alias。新叶同时提供 direct
  owner 版本 `map.comp_forget`、`identitySection.comp_map`、`map₂.whiskerRight.forget` 与
  `map₂.identitySection.naturality`，命名和等式方向与 neutral inertia 完全一致。下游不再为了证明普通
  map/2-cell 的自然性而引入 pseudofunctor field rewrite，设计复用评级 **A**。
- transformation `Maps` 叶现只拥有 concrete map/equivalence 及其 object/morphism computations，行数为
  Groupoids 141、Setoids 192、Sets 161；三个 `Naturality` 叶分别为 102、110、103 行。`StrongTrans`
  明确依赖 `Naturality`，稳定 aggregate 显式导出三层，职责与 import 成本均可预测。

## 2026-08-06：Cartesian inertia 与 stable support 的 focused import 边界

- Cartesian inertia 的局部 `2`-cell action 已从单个混合文件拆为
  `Cartesian/NatTrans/{Construction,Computations,Functoriality}`。`Construction` 唯一拥有
  `FiberedCategoryOver.Inertia.map₂`、local `mapFunctor` 与 `mapIso` 数据及构造所需的
  `map₂.id/comp`；`Computations` 提供 `toBasedNatTrans`、component、`app.isHomLift`、
  underlying arrow、naturality、extensionality 与左右 whiskering；`Functoriality` 只提供
  local-hom/iso projection。旧 `Cartesian.NatTrans` 是薄聚合，声明没有 alias 或兼容包装，设计复用评级 **A**。
- Cartesian absolute-inertia comparisons 现按 `Map/Absolute/Comparisons/{Identity,Composition}`
  分叶。identity 与 composition 的 concrete comparison、based cell、component 和 underlying-arrow
  readout 各自可独立导入；`Map.Absolute.Comparisons` 仅作聚合。原 201 行文件不再把两个独立比较族
  绑在同一 import 成本上，设计复用评级 **A**。
- 稳定 universe 的 absolute maps 现分为 `Stable/Maps/{Construction,Computations,Naturality}`：
  concrete `forget`/`identitySection` owner、对象/箭头公式和 `1`-/`2`-cell naturality 各有明确层级。
  relative stable maps 采用同构的 `Stable/Relative/Maps/{Construction,Computations}` 布局，
  `Stable/Relative/Comparison` 继续只消费语义 API。这样 `comp_forget`、`comp_toInertia` 等下游
  可以直接复用 neutral equations，而不用展开 `ofBasedFunctor`。
- stable absolute strong transformations 现在分别位于
  `Stable/StrongTrans/{Forget,IdentitySection}/{Construction,Computations}`；每个分支单独拥有
  concrete strong-trans data 与 `app`/ambient naturality projections，顶层 `Stable.StrongTrans`
  只作聚合。该边界与 relative strong-trans 完全平行，且没有保留旧 implementation alias。
- 上述 leaves、Cartesian/Stable aggregates、`Cartesian/Pseudofunctor`、`Cartesian`、
  `4_34_2_3.lean` 与完整 `Chap04.lean` 均通过 `lake env lean`。新声明仍严格使用 `:= sorry`，
  未引入 `axiom`、`by sorry` 或公开实现字段；只产生 statement-stage 的预期 `sorry` 警告。

## 2026-08-06：packaged local-hom 与 typed two-cell facade 闭包

- Cartesian ordinary/strict pseudofunctor 的 `mapFunctor.obj` 与 `mapFunctor.map` 现在直接落到
  `FiberedCategoryOver.Inertia.map` / `map₂`。relative pseudo-comma facade 同步提供同名直达公式；裸写
  `map`/`map₂` 的 namespace 解析歧义已用完整 owner 名消除。generic `Pseudofunctor` 已有的
  `map₂_id`、`map₂_comp`、左右 whiskering field 没有重复包装，避免制造 alias 式 API。
- Cartesian ordinary/strict comparison 现分别位于
  `Pseudofunctor/Computations/Comparison/{Identity,Composition}` 与
  `Pseudofunctor/Strict/Comparison/{Identity,Composition}`。每个叶同时提供 based cell、component
  和 total-category underlying-arrow 读出；旧 `Comparisons` 路径仅保留聚合。
- Groupoids、Setoids、Sets 的 absolute-pseudofunctor computation 现各自增加 focused `TwoCell` 叶，
  提供 strict/ordinary packaged `map₂` 的 `toNatTrans`、`app`、`app.underlying`、`app.isHomLift`、
  `naturality`、`ext`，以及 local-hom `map` 的 total transformation/component/underlying 读出。
  这些声明均是 typed direct owner 的 semantic equations，不重新构造任何 map 或 `2`-cell 数据。
- 三套 typed absolute comparison 也拆成 `Comparison/{Identity,Composition}`，四个方向（strict/ordinary
  × identity/composition）均暴露 component 与 underlying identity 公式。原有
  `Computations/Comparisons` 导入路径保持为薄 aggregate，focused consumer 可以只导入所需叶。
- 设计复用评级为 **A**：声明层与 neutral/Cartesian/relative API 同构，数据 owner 唯一，新增 facade
  只减少下游拆包步骤。相关 focused leaves、三套 typed aggregate、Cartesian aggregate、`4_34_2_3.lean`
  和完整 `stacks_project/Chap04.lean` 均以 `lake env lean` 通过；未运行 `lake build`。

## 2026-08-06：typed packaged local-hom leaf split

- Groupoids/Setoids/Sets each now separate packaged `map₂` readouts in
  `AbsolutePseudofunctor/Computations/TwoCell` from strict/ordinary local-hom
  `mapFunctor.map.*` readouts in `Computations/LocalAction`; each leaf is below 150 lines and the
  aggregate exports both.
- The local-hom leaf includes `toNatTrans`, `app`, `app.underlying`, `app.isHomLift`, reassociated
  naturality, and extensionality; all statements still point to the unique typed `map₂` owner.
- Chap04 discovery explicitly imports the Cartesian strict aggregate and checks both strict/ordinary
  surfaces. All six typed leaves, three aggregates, Cartesian aggregates, `4_34_2_3.lean`, and
  full `Chap04.lean` pass `lake env lean`; no `lake build` was run.

## 2026-08-06：diagonal comparison inverse projections

- Neutral `BasedFunctor.RelativeInertia.diagonalComparison` now exposes
  `obj.aut.inv.{base,fst,snd}` alongside the forward inner-comparison projections. The statements
  use `PseudoPullback.comparisonIsoApp.inv`, which is the canonical inverse owner; they do not
  reconstruct or alias comparison data.
- The fixed fibred and groupoid-fibred comparison owners expose the same three paths, so a consumer
  can rewrite either direction before or after forgetting to the neutral based category. Chap04
  discovery checks all three neutral/fixed surfaces explicitly, including all inverse projection
  paths; the three comparison leaves and the
  discovery file pass `lake env lean` with only statement-stage `sorry` warnings.

## 2026-08-06：construction/computation import boundary

- The fibred relative-pseudofunctor construction and its stable forgetful/identity-section
  construction leaves now import `Relative.ToBased.Construction` directly. They no longer pull in
  the aggregate `ToBased.Computations` module just to name the `toBased` owner.
- The relative-action hom-category construction now gets `map₂.id` and `map₂.comp` directly from
  `Action.Construction`; it no longer imports `Action.Computations.Map₂` merely to fill
  category-law fields. Direct leaf checks and the complete Chap04 import pass after the boundary
  change.
- `Relative.ToBased.Computations.Comparisons` now imports only `ToBased.Construction`; comparison
  consumers therefore avoid loading the action computation aggregate unless they request action
  formulas as well.
- The Groupoids/Setoids/Sets packaged action leaves now use the typed functoriality construction
  owners directly and no longer import neutral `Functoriality.Computations.Action`; the three
  typed aggregates remain symmetric and independently checkable.
- Groupoid- and setoid-fibred direct `mapFunctor` owners now use named `map₂.id` and `map₂.comp`
  laws in their construction leaves, matching the existing set-fibred owner; the duplicate
  computation declarations were removed while their public names and discovery checks remain.

## 2026-08-06：heterogeneous and stable construction closure

- `CartesianBasedFunctor.Inertia.map` now exposes `obj`, `aut`, `hom`, `id`, and `comp` computations in the
  heterogeneous leaf, matching the fixed fibred map surface. The statements use the neutral
  `BasedCategory.inertia (BasedCategory.ofFunctor p)` object type and preserve arbitrary source and
  target universes; no fixed-owner alias was introduced. Reuse rating: **A**.
- The relative pseudo-comma action's `map₂.id` and `map₂.comp` laws moved beside the concrete
  `map₂` owner in `Action/Construction`. `Action/Functoriality/Construction` therefore no longer
  imports `Action/Computations/Map₂`; the computation leaf retains only component/projection,
  naturality, extensionality, and whiskering formulas. Reuse rating: **A**.
- Stable absolute map construction, stable relative strong-transformation construction, and the
  cartesian object-level strong-transformation construction now use focused construction imports.
  Their direct leaves compile independently of the corresponding computation aggregates. Reuse
  rating: **A**.
- Fixed fibred and fixed groupoid inverse comparison maps now expose the same `map.base` equation
  already available for the neutral inverse. Chap04 discovery can therefore consume `map.hom` and
  base-map transport uniformly across all three comparison layers. Reuse rating: **A**.
- Typed comparison and absolute-transformation naturality leaves now import typed construction
  owners instead of full computation aggregates. The public aggregate paths remain unchanged, while
  focused consumers pay only for the semantic layer they request. Reuse rating: **A**.

## 2026-08-06：neutral based computation closure

- Added `Fibered/Inertia/Computations/{Maps,Sections}` with direct `[simp]` readouts for relative and
  absolute `forget` and `identitySection`. Downstream code can now simplify objects,
  automorphisms, and underlying arrows without unfolding `BasedFunctor.toFunctor` packaging.
- The leaves reuse `CategoryTheory.RelativeInertia` computations as their semantic owners; they add
  no alternate functors, aliases, or witness data. The small `Computations` aggregate is exported by
  the based functoriality convenience module, while construction modules keep one-way imports.
- The neutral stable-universe `forget` and `identitySection` strong transformations are now split
  into `StrongTrans/{Forget,IdentitySection}/{Construction,Computations}`. Each computation leaf
  exposes explicit component and packaged naturality `hom`/`inv` identity-arrow formulas, in addition
  to the strong-transformation `app` and `naturality` bridges. Ordinary forgetful components are
  stated as ordinary `C`-arrows; no spurious `RelativeInertia.hom` coercion is introduced.
- Reuse rating: **A**. Chap04 discovery checks the neutral map/section entries and all focused
  strong-transformation component paths explicitly.

- The neutral relative-to-absolute comparison now follows the same boundary in
  `ToInertia/{Construction,Computations}`. Its focused API keeps the canonical `toFunctor` bridge
  and adds direct retained-object, retained-automorphism, and retained-arrow equations. The public
  statements avoid leaking `(𝟭 X.obj).map`/`mapIso` implementation terms, matching the typed
  cartesian counterpart. Reuse rating: **A**.

## 2026-08-06：neutral projection 与 diagonal computation 边界

- `Based/{Verticality,Construction,Computations}` 将 hom-lift 条件、based inertia 的 canonical
  data owner、以及 object/arrow readout 分开；`Section/{Construction,Computations}` 对 identity
  section 采用同一层次。这样下游只需要 `forget` 或 `identitySection` 的计算式时，不必加载
  coherence assembly。它们全部投影已有 owner，没有平行 functor、alias 或隐藏 witness，复用评级
  **A**。
- `Cartesian/Forget/{Construction,Computations}` 只保留一个 cartesian forget owner，并把
  `toBasedFunctor`、`toFunctor`、`obj`、`map` 公式放到 computation leaf。该接口在固定 fibred
  specialization 与 heterogeneous cartesian facade 之间保持一致，常见对象/态射 statement
  不需要手工展开 `ofFunctor`，复用评级 **A**。
- `Projection/Objects/{Construction,Computations}` 把 fixed fibred relative/absolute inertia
  的对象 owner 与 `toBasedCategory`/`total`/`p` 投影分离。`Projection/Fiberedness` 只消费
  construction owner，避免用完整 aggregate 提供 typeclass 事实；这是建模层级与导入边界同时
  一致的结果，复用评级 **A**。
- `Square/Routes`、`Square/Comparison` 与 `DiagonalComparison/RelativeDiagonal`、`Unit` 均按
  construction/computation 分层。新增的 neutral readout 包括 relative diagonal 的
  `obj.{base,fst,snd,comparison}`、`map.{base,fst,snd}`，unit 两方向 packaged underlying，
  counit 两方向 `base/fst/snd`，以及 square comparison 两方向 packaged underlying。它们均以
  canonical pseudo-pullback/relative-inertia owner 为 RHS，因而是语义 bridge 而不是包装重复，
  复用评级 **A**。
- 发现入口 `4_34_2_3.lean` 现在显式导入上述 public aggregates 并检查代表性路径；focused leaf、
  聚合层与完整 `stacks_project/Chap04.lean` 均通过 `lake env lean`。未运行 `lake build`，输出只含
  statement-stage 既有 `sorry` 警告。
- Groupoids、Setoids、Sets 三个 typed object owner 也补齐同形的
  `relativeInertia.p.{obj,map}` 与 `inertia.p.{obj,map}`。这些声明仍直接读出 `X.p.obj` 与
  `X.p.map (RelativeInertia.hom φ)`，不把 specialization 的 membership proof 混入 statement；
  因而 generic 与 typed 下游可以采用同一 rewrite 习惯，复用评级 **A**。

## 2026-08-06：fixed diagonal 与 typed map 边界闭包

- fixed fibred 与 fixed groupoid pseudo-pullback 的 `RelativeDiagonal`、`Comparison`、`Inverse`
  已经是真实的 `Construction`/`Computations` 拆分；旧无后缀文件只作聚合。Construction 只
  依赖 owner 和 fibredness bridge，Computations 只依赖对应 Construction，避免下游为取得
  一个 `.obj`/`.map` 公式而载入整个等价或相反方向的实现。
- 两套 fixed comparison 与 inverse 均提供同形的 base/fst/snd 投影，包含 inverse inner
  comparison 的三条路径。它们直接投影 canonical pseudo-pullback datum，不复制比较态射，
  因而在 statement 复用、建模层级和数学含义上均评级 **A**。
- Groupoids/Setoids/Sets 的 typed relative-functoriality `Map` 现在按 construction、computation、
  comparison 分层；Sets 额外保留 square natural isomorphism 的 `hom`/`inv` readout。三套
  typed map 与 neutral map 的 owner/readout 命名和 rewrite 方向一致，评级 **A**。
- Chap04 的 `Lemma_4_34_1` 与 `4_34_2_3` 显式导入所用的 computation leaves；因此当前
  discovery 入口准确表达了下游依赖，而不是依赖偶然的根聚合传递导入。相关文件、fixed
  聚合、typed stack object 入口和完整 `Chap04.lean` 均通过 `lake env lean`，仅保留预期的
  statement-stage `sorry` 警告。

## 2026-08-06：typed absolute transformation 细分

- `Groupoids/Setoids/Sets/AbsoluteTransformations/Maps` 均拆成 construction 与 computations；
  前者只拥有 `forget`、`identitySection`（以及薄纤维下的 `forget.equivalence`），后者提供
  `toBasedFunctor`、`toFunctor`、`obj`、`map`、`aut`、`hom` 和复合/等价 readout。原路径仍是
  两叶聚合，声明名和 rewrite 方向未改变，复用评级 **A**。
- 对应的 `StrongTrans` 也完成同构拆分：owner、pointwise/pseudofunctor equivalence 位于
  Construction，`app`、naturality、`hom`/`inv`/`eq_inv` 位于 Computations。下游只需对象或
  态射计算时不再加载 coherence assembly，三套 typed API 保持同一层级，评级 **A**。
- 进一步收紧了导入：typed `AbsoluteTransformations/Naturality` 只依赖 `Maps.Construction`，
  typed `StrongTrans/Construction` 只依赖 neutral forget/identity-section 的 construction
  叶；没有通过兼容性根隐式带入 computations，复用评级 **A**。
- Groupoids 没有 `forget.comp_identitySection` 或 objectwise equivalence 不是基础设施缺口：
  非薄纤维中该左逆一般不成立；Setoids/Sets 的对应声明由薄性假设支撑。这一差异保留在
  statement 层，避免用错误的全局 typeclass 泛化替换源数学。
- 新叶子经过格式审计（无超长 public statement、无 `axiom`/`by sorry`/`show ... from`），
  construction→computations→aggregate 及直接 Naturalities/Stack consumer 均以
  `lake env lean` 通过。

## 2026-08-06：stable relative API 与 neutral equivalence 闭包

- Groupoids、Setoids、Sets 的 `RelativeFunctoriality/Stable` 已按
  `Construction`、`Computations`、`Naturality` 三层真实拆分。Construction 只保留
  `forget`、`identitySection` 及薄纤维情形的 `forget.equivalence` owner；functor/object/map、
  左右逆与 equivalence projection 位于 Computations；square compatibility 和 Sets 的
  `toInertia` bridge 位于 Naturality。三套命名与等式方向保持一致，复用评级 **A**。
- `DiagonalComparison/Equivalence` 不再混合数据与读出：`Construction` 拥有 canonical
  `quasiInverse` 和正反两个 `IsEquivalence` instance，`Computations` 只暴露
  `inverse`/`unitIso`/`counitIso`。fixed fibred/groupoid specialization 直接依赖 owner leaf，
  不通过聚合层加载 readout，复用评级 **A**。
- typed `AbsoluteTransformations/StrongTrans/Construction` 已去掉对 `Naturality` 根的依赖，
  改为直接导入相应 absolute pseudofunctor/map construction owner；Groupoids 的 map readout
  依赖显式留在 StrongTrans computations。该导入图准确表达 construction 所需语义数据，评级
  **A**。
- Cartesian object-lift 的 `forget/identitySection.strongTrans.app_mem` 是 stable locally
  induced owner 的必要 preservation witness，现迁到 object-lift Construction；stable strong
  transformation construction 因而只导入该 owner leaf，不再为了一个 property witness 加载
  component/naturality computations。公共声明名保持不变，复用评级 **A**。
- 新增与移动的声明全部保留原 public name，没有 alias；focused leaves、聚合、fixed
  equivalence 和完整 Chap04 均以轻量检查验证，只含 statement-stage 预期的 `sorry` 警告。

## 2026-08-06：closure specialization 与 square API 收口

- 一般 projection fibredness 按数学层级拆为
  `Projection/Fiberedness/{Relative,Based,FiberedCategory}`；neutral 的
  `RelativeInertia.Projection.Fibered`、based absolute instances、以及
  `FiberedCategoryOver.RelativeInertia.Projection.Fibered.ofHom` 各有独立 owner，旧
  `Projection/Fiberedness` 只作聚合。`Projection/Objects/Construction` 改为直接消费
  `FiberedCategory` leaf，避免 bundled object statement 隐式加载无关 specialization。
  复用评级 **A**。
- Groupoids、Setoids、Sets 的 closure 均按 `Projection/Object` 分层；Setoids 额外把
  `forget.isEquivalence_iff_inSetoids`（relative、based、heterogeneous 三种形式）放入独立
  `Closure/Equivalence`。Faithful、groupoid/setoid/set-fibredness 都从 neutral projection
  推出，typed 层只提供 property witness，不复制 inertia 数据，复用评级 **A**。
- `Square/Routes` 细分为 object 与 morphism computations；`Square/Comparison` 公开
  `comparisonIso.naturality`、逆方向 `comparisonIso.invNaturality`，以及 objectwise
  `comparisonIso.app.{hom,inv}.isHomLift` 成对 witness，并保留原 `comparisonIso` owner。`Square/Bilimit` 显式
  导出 comparison，故从 bilimit 入口即可取得 cone、路线和比较的完整 API，复用评级 **A**。
- 本轮 focused leaves、所有相关 aggregate、`Chap04/4_34_2_3.lean`、
  `Chap04/Lemma_4_34_3.lean`、完整 `stacks_project/Chap04.lean` 及七个主要 ReasLib 聚合入口
  均以 `lake env lean` 通过；仅有预期 `sorry` 警告，未运行 `lake build`，未引入 `axiom`、
  `by sorry` 或 alias。

## 2026-08-06：typed naturality construction/computation 边界

- Cartesian、Groupoids、Setoids 三个 relative-to-absolute naturality 区域都拆成
  `Naturality/Construction` 与 `Naturality/Computations`。Construction 只拥有 typed
  `naturalityIso`；Computations 提供 `hom/inv.toBasedNatTrans`、`hom/inv.app` 与成对的
  `hom/inv.app.underlying`，原根文件只作聚合，声明名保持不变。
- typed computation 叶直接依赖 neutral `Functoriality.Naturality.Construction`，不再通过
  neutral computations 聚合间接导入。三套 API 的层级、方向和对象/箭头读出完全对称；focused
  leaves 与各自 aggregate 均通过 `lake env lean`，只保留预期 `sorry` 警告，没有 alias 或新的
  数据 owner。
- neutral naturality construction 同步公开 `naturalityIso.naturality`、`invNaturality` 与
  `component.{hom,inv}.isHomLift`，assembly 直接消费这些 semantic owners；下游不再需要展开
  private implementation helper。
- ordinary based-inertia action computations 进一步拆为
  `Computations/Action/{Objects,TwoCell,LocalAction}`，分别承载 object/1-cell、packaged 2-cell
  与 local-hom 读出；旧 `Action.lean` 只聚合，未重复包装 `map_id`/`map_comp`，声明名和 owner
  保持不变。

## 2026-08-06：diagonal-comparison inverse API

- neutral diagonal-comparison Unit/Counit 补齐 inverse-oriented naturality 与 objectwise
  `app.inv.isHomLift`。base 均沿用已有 projection owner，未添加 typed equivalence wrapper；
  fixed/groupoid specialization 继续使用已有 generic `TwoCell` verticality bridge。设计复用评级
  **A**。
- pseudo-comma 的 `RelativeInertia.pseudoComma.toInertiaIso` 现在同时提供正向与逆向
  `naturality`，并提供 objectwise `naturality.app` / `invNaturality.app`；下游处理逆向
  comparison 时无需手动左右乘 `Iso.hom`/`Iso.inv`。对应的
  `RelativeInertia.pseudoComma.map₂.component.naturality` 与 `.isHomLift` 已从私有 assembly
  helper 提升为公开语义 owner，复用评级 **A**。
- pseudo-comma relative action 的 construction/computation 又按 `Objects`、`TwoCell`、
  `LocalAction` 细分，旧入口只作聚合；对象、2-cell、局部 hom 三层均保留原有声明名和
  rewrite 方向，且补齐 packaged component 的 `app.isHomLift` 与 `mapIso.hom/inv.app` 及
  underlying readout，避免下游手工展开 `BasedNatIso`，复用评级 **A**。
- neutral relative diagonal 现在补齐 `obj.comparisonIso` 以及两条严格投影等式
  `relativeDiagonal.fst` / `.snd`；explicit comparison inverse 同步提供
  `inverse.map.invNaturality`。这些声明直接复用 pseudo-pullback projection/comparison owner，
  消除了下游反复展开 comparison data 的需要，复用评级 **A**。

## 2026-08-06：inverse comparison verticality 与 specialized component 闭包

- neutral based inertia 与 pseudo-comma relative inertia 的 identity/composition comparison 均补齐
  objectwise inverse component 的 `IsHomLift`。这些声明位于已有 `mapIdIso.app` / `mapCompIso.app`
  owner 下，不新增 comparison 数据，也不要求下游从 `Iso.inv_hom_id_assoc` 手工恢复 base map，
  复用评级 **A**。
- `RelativeInertia.pseudoComma.toInertiaIso` 的 computation leaf 现在直接给出 `hom.app`、
  `inv.app` 到 neutral `naturalityIso.component` 的等式，并为 packaged forward/inverse component
  成对提供 `IsHomLift`。因此 StrongTrans 或后续 modification 的组装可直接使用 specialization
  API，而无需展开 pseudo-comma endpoint square，复用评级 **A**。
- 新增声明均为已有 canonical datum 的语义投影或性质；没有 alias、第二套 owner 或额外
  typeclass。Chap04 discovery 同步检查两类 inverse verticality 与 specialized component API。

## 2026-08-06：strong transformation inverse 方向闭包

- neutral `Inertia.forget.naturalityIso` 与 `Inertia.identitySection.naturalityIso`，以及
  pseudo-comma 的对应 strong-trans owner，均补齐 `component.invNaturality` 和
  `component.inv.isHomLift`。这四层现在在 naturality、方向、base lift 上完全对称，后续
  fiber/modification 代码可直接使用逆向方程，复用评级 **A**。
- 这些声明只补充现有 `Iso` component 的 Prop-valued laws；没有复制 transformation 数据，也
  没有把 typed preservation 假设提升到 neutral 层，符合从 neutral owner 到 typed bridge 的
  数学分层。

## 2026-08-06：typed `2`-cell 与 comparison 垂直性闭包

- `FiberedCategoryOver.Groupoids/Setoids/Sets` 的 `Hom/TwoCell` 叶现在各自提供
  `TwoCell.app.isHomLiftId`。它们是任意 typed `2`-cell 分量位于恒等 base map 上的公共
  support owner，与已有 generic `FiberedCategoryOver.TwoCell.app.isHomLiftId` 同层；没有把
  inertia 专用假设塞入通用 statement，也没有建立 witness package。复用评级 **A**。
- Cartesian、Groupoids、Setoids、Sets 的 direct absolute inertia identity/composition comparison
  均补齐 `hom.app.isHomLift` 与 `inv.app.isHomLift`。这些 theorem 只暴露现有 comparison `Iso`
  的 Prop-valued verticality，owner 仍是 neutral `BasedCategory.Inertia.mapIdIso/mapCompIso`；typed
  层仅消除下游 `toBasedNatTrans` 拆包步骤，复用评级 **A**。
- 四套 typed relative-to-absolute naturality computation 也具有同形的正反向 verticality
  bridge。Sets 侧通过 generic induced-bicategory `isoMk/toAmbient` 提升 neutral comparison，
  没有新增 Sets-specific `BasedFunctorIso` alias。Chap04 discovery 显式检查 common `TwoCell`
  support、四套 direct comparison 和四套 naturality 表面；相关 focused leaves 与 discovery 均通过 `lake env lean`，只有 statement-stage
  预期的 `sorry` 警告，未运行 `lake build`。

## 2026-08-06：projection aggregate 的 computation 边界

- `ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects` 现在公共导出
  `Based.Computations`。这是有意的高层入口：从 bundled inertia object 开始的下游可以直接
  使用中性 `RelativeInertia.forget.toFunctor`、`Inertia.forget.toFunctor` 及其 object/map
  readout，而不必记住另一个不相干的 import。Construction leaf 仍保持无 computation 的
  最小依赖，故没有把 proof/readout 反向塞进数据 owner。
- 四套 typed naturality computation 均已补齐 `naturality` 与 `invNaturality` 的 total-category
  方程，并由 discovery 显式 `#check`；此前文档中的“三套”表述已按实际四套接口修正。
- 历史快照（本段记录时）：四个 typed computation leaf、四个 naturality aggregate、Cartesian/
  Groupoids/Setoids/Sets roots、projection aggregate、`Chap04/4_34_2_1.lean` 与
  `Chap04/4_34_2_3.lean` 均通过 `lake env lean`；当时的 `Chap04.lean` exit 139 仅是
  环境级进程问题，不应作为当前状态判断。
- relative square-map 的 object/automorphism readout 命名也已统一为
  `map.obj.underlying` / `map.obj.aut`（与 neutral `Inertia.pseudofunctor.map` 及
  Groupoids/Setoids 既有 owner 对齐）；Cartesian/Sets 的旧短名直接改名，没有留下 alias
  或第二套 theorem owner。discovery 现在同时检查四个 typed endpoint 的完整四元组
  `toFunctor`/`obj.underlying`/`obj.aut`/`hom`。

## 2026-08-06：pseudo-pullback and diagonal computation closure

- The generic pseudo-pullback map surface now has paired forward/inverse comparison readouts,
  inverse naturality, and inverse `IsHomLift` for both projections.  Identity/composition
  comparisons and their packaged `Iso` components expose the same verticality pair.
- The bundled pseudo-pullback pseudofunctor now exposes `map₂.app.isHomLift`, `map₂.naturality`,
  and `map₂.ext`; projection `StrongTrans` components expose direct forward/inverse verticality.
  These are Prop-valued readouts of existing owners, not new carriers.
- `CategoricalPullback.Diagonal.Computations` is a focused leaf for `Δₚ`, postcomposition, and
  diagonal-comparison object/map/projection formulas.  `Diagonal.lean` re-exports it without
  enlarging the construction owner.
- The current lightweight aggregate check `lake env lean -q stacks_project/Chap04.lean` exits 0;
  only expected statement-stage `sorry` warnings remain.  No `lake build` was run.

## 2026-08-06：Wiki 对照后的 diagonal universe 与 owner 边界

- `CategoricalPullback.Diagonal` 的 ordinary construction、comparison、explicit equivalence
  以及 `DiagonalModels` 的 concrete/comparison/equivalence 层已改为独立对象/态射宇宙；只有
  通过 `Pith Cat` 表述的 bilimit 叶保留固定 universe。`Δₚ` 的 structural comparison 采用
  endpoint-typed `eqToIso`/`eqToHom`，并公开正反向 naturality，避免下游依赖不可控的
  definitional endpoint equality。
- `CatCommSqOver.LeftLegDiagonal` 已拆为 `Basic`、`Computations`、`Bilimit`：普通构造支持
  `U/X/V/Y` 各自独立 universe，计算 API 使用点式 namespace，固定 universe 只出现在
  bilimit specialization。该分层忠实覆盖 `04YR` 的 Cat 实例，但 Wiki 明确说明结论属于任意
  有 `2`-fibre products 的 `(2, 1)`-category；通用 bicategorical owner 仍需先补
  iterated-pseudopullback comparison/pasting 基础设施，不能用存在性 wrapper 代替。
- `CatCommSqOver.comparison` 的对象与态射读出直接改名为
  `comparison.obj.{fst,snd,iso}`、`comparison.map.{fst,snd}`，并补齐
  `comparison.obj.iso.{hom,inv}`；没有保留 alias。该入口现在与 diagonal models 的点式
  命名一致，直接服务 `003R` 的显式 triple/compatible-pair 模型。
- 对照 `034H` 后确认：relative-inertia 与 self-pseudo-pullback 的 equivalence owner 只依赖
  neutral `BasedFunctor` 数据；fiberedness 与 groupoid closure 都位于后置 typed leaves。
  因而 equivalence 本身没有被原文的 fibred-category叙述过度约束。

## 2026-08-06：Wiki 003O/02XF/04YR 对照与入口闭包

- `003O` 的中性对象是四元组 `(w, a, b, φ)`，而 `003R` 的 Cat 实例才是 triple plus
  compatible pair。`PseudoPullbackCone`/`PseudoCone` 继续作为 generic owner；
  `CategoricalPullback.CatCommSqOver`、`ProductSlice.Basic`、`ProductSlice.Equivalence`、
  `ProductSlice.Computations` 只承担 Cat specialization。这样 statement 的数学层级与
  Wiki 的 2-category 建模一致，复用评级 **A**。
- `ProductSlice.lean` 已缩为 13 行 aggregate。`toProduct/fromProduct` 数据、equivalence
  unit/counit/triangle、对象/态射/组件计算分别位于 97/146/171 行的 focused leaves；
  `ProductSlice.RightVertical` 的六个叶子改用该 aggregate，独立 `vC/vXS/uC/uXS` universe
  仍保留，未为旧下游的 defeq 假设引入补丁 alias。
- `PseudoPullback.lean` broad入口补齐 `ChangeCospan` 的 Presentation/Hom/Modification/
  TransformationFunctor/Functoriality/Equivalence，以及 `MapCospan` 的 computation 与
  functoriality computation。这个入口层的导出现在覆盖 readable↔neutral bridge、1/2-cell、
  identity/composition、biequivalence 与 bilimit preservation，复用评级 **A**。
- 通用 bicategorical `PseudoPullbackCone.diagonal` 增加 `diagonal.iso.hom` 与
  `diagonal.iso.inv`，只是既有 identity comparison 的 typed readout。对照 `02XF`，迭代
  diagonal equivalence 仍留在 `CategoricalPullback.DiagonalModels`；对照 `04YR`，generic
  left-leg diagonal 仍需独立的 iterated-pseudopullback/pasting owner，当前不把 Cat 定理伪装成
  generic statement。
- Groupoids/Setoids/Sets 的 absolute `StrongTrans` computation leaves 现在统一暴露
  naturality 的 hom/inv、underlying 和 `IsHomLift`；它们只投影 neutral
  `BasedCategory.Inertia` owner。该对称 API 使下游不必手工拆 `InducedBicategory.isoMk`，复用
  评级 **A**。
- 以上 focused leaves、对应 aggregate、Chap04 discovery consumers 和完整
  `stacks_project/Chap04.lean` 均以 `lake env lean` 通过；输出只有 statement-stage 预期的
  `sorry` 警告。未运行 `lake build`，generic 04YR 与深层历史 defeq 迁移仍是明确 residual。

## 2026-08-06：generic 04YR owner、domain congruence 分层与 Wiki 复核

- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O) 的中性四元组/兼容 `1`-cell/
  `2`-cell 模型、[003R](https://stacks.math.columbia.edu/tag/003R) 的 Cat triple 模型以及
  [04YR](https://stacks.math.columbia.edu/tag/04YR) 的左腿对角结论，新增并收口
  `Bicategory.PseudoPullbackCone.LeftLegDiagonal`。`Construction` 拥有 `transform`、
  `map`、两个 relative diagonal lift、投影比较和 common cone；`Presentation` 拥有两条
  walking-cospan presentation、`lift.uniqueIso` 比较、最终 `iso` 与 `square`；
  `Computations` 提供组件和逆向读出；`Bilimit` 提供稳定性结论。旧 `Basic` 与根文件只作
  薄聚合，公共名字保持不变，没有增加 alias 或第二个 apex owner。
- `square.isBilimit` 使用任意双范畴上的 represented `PseudoCone.IsBilimit`，这是对 Wiki
  `(2,1)` biterminal 叙述的合适中性推广；在 `[IsLocallyGroupoid B]` 下新增
  `square.isBiterminal_of_isBilimit`，恢复源语义桥。这样 statement 的假设没有被 Cat 特化
  偷换，也没有把 stronger canonical theorem 冒充唯一的源入口。
- `CategoricalPullback.Equivalences.LeftDomain` 与 `RightDomain` 均拆为
  `Basic`（确定性 map/属性实例）、`Computations`（对象/态射结构读出）和 `Equivalence`
  （unit/counit、quasi-inverse、最终 equivalence），历史根入口改为薄聚合。左右方向拥有
  对称、独立 universe 的 API，迁移域等价时下游只导入需要的层；深层旧消费者仍可能依赖
  历史 defeq，这属于迁移债务，不通过兼容 alias 解决。
- 对照 [02XF](https://stacks.math.columbia.edu/tag/02XF)，`DiagonalModels/Equivalence`
  已按 construction/computations/properties 分层；`Diagonal/Equivalence/Computations`
  进一步拆出 `Inverse`、`Unit`、`Counit`，而 `OuterProjection/{Basic,Computations}` 独立
  承担 square-to-square transport。所有这些叶子均复用既有 equivalence、comparison 和
  projection owner，未复制数据。
- 本轮 focused leaves、generic `PseudoPullback` 根入口、左右 domain aggregate、主要
  `Lemma_4_31_*` 消费者及完整 `stacks_project/Chap04.lean` 均通过 `lake env lean`；仅有
  statement-stage `sorry` 警告，未运行 `lake build`。复用评级：generic 04YR、diagonal
  equivalence、domain congruence 和 projection computation 层均为 **A**；残余仅是旧下游
  的 universe/definitional-equality 迁移。

## 2026-08-06：003O compatible 2-cell 入口与 transport leaf 收口

- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O) 的兼容 `2`-cell 定义，generic
  full-subbicategory map 侧确认 `map₂.hom/base/fst/snd/naturality/ext` 已由
  `Functoriality/{Map, Naturality}` 直接导出。fixed `CategoryOver` 侧把 `map₂` 从透明
  `abbrev` 收成 opaque `def`，并保留稳定的 `map₂.base/fst/snd` 归约；完整的 underlying、
  naturality 与 extensionality API 由其 aggregate 已导入的中性 `LocallyInduced` owner
  提供。曾尝试在应用层重复包装 `map₂.hom/naturality/ext`，但冷启动默认 heartbeat 会在
  完整 induced endpoint 展开上超时，故没有保留这组不稳定 wrapper。这个边界同时避免
  alias 和重复 elaboration，复用评级 **A**。
- `CategoryOver.TwoFibreProduct.pseudofunctor.map₂` 与 `mapFunctor.map` 继续使用 `≍`：
  induced/full-subcategory 的 hom endpoints 含有选择数据，普通 equality 并非语义正确的
  归约。普通 equality 只在 explicit `BasedCategory.PseudoPullback` carrier 上提供；这是
  对 dependent endpoint 的形式化，而不是 computation 缺失。
- `CategoricalPullback/Equivalences/Computations` 已物理拆成
  `Base`, `Legs`, `Swap`, `LeftDomain`, `RightDomain` 五个 focused leaves；左右 domain
  equivalence 又拆成 `Basic`, `Computations`, `Equivalence/Construction`,
  `Equivalence/Computations`, `Equivalence/Projections`。历史 aggregate 保留原导入路径，
  没有 alias 或重复数据 owner，单文件均控制在约 120 行以内。
- Wiki 003O 的中性 quadruple/compatible-cell 与 003R 的 Cat triple 模型由上述两层分别
  承担；04YR 的 generic represented bilimit 与 locally-groupoidal bridge 仍保持中性 owner。
  generic 04YR leaves、two-fibre-product map/pseudofunctor aggregates、categorical-pullback
  equivalence aggregate、七个代表性 `Lemma_4_*` 消费者及完整 `Chap04.lean` 均已通过
  `lake lean`；输出只含 statement-stage `sorry` 警告和预期的 `#check` 类型。

## 2026-08-06：Wiki inertia 路由与 universe 合约复核

- 对照 [034H](https://stacks.math.columbia.edu/tag/034H)、
  [034I](https://stacks.math.columbia.edu/tag/034I)、
  [04Z4](https://stacks.math.columbia.edu/tag/04Z4)、
  [04Z6](https://stacks.math.columbia.edu/tag/04Z6) 与
  [042I](https://stacks.math.columbia.edu/tag/042I)，确认 neutral `Inertia`/`RelativeInertia`
  carrier、relative-diagonal comparison、absolute/relative `1`/`2`-cell action、relative-inertia
  square与 groupoid-fibred closure 的 owner 层级正确；各层已有 object/map、naturality、
  inverse naturality、verticality 与 extensionality readouts，不应再建立平行 carrier 或 alias。
- 新增无声明的综合入口 `ReasLib.CategoryTheory.Fibered.Inertia`，完整导出 inertia subtree；
  `CHAP04.md` 同时列出 04Z5、04Z6、042I 的 focused imports。总 `Fibered.lean` 通过这一
  aggregate 导出完整 inertia 层；focused consumers 仍应按 `CHAP04.md` 选择窄入口，
  `lake lean` 会按依赖构建缺失的 `.olean`。
- `BasedCategory.RelativeInertia.Square.cone.isBilimit` 明确评级为“同一 homogeneous ambient
  universe 下 **A**”：声明本身对 universe levels 多态，`cone.{pt,fst,snd,iso}` 已充分，但
  目前没有独立 source/target universe 的 resize bridge。
  审计不再把它描述成 arbitrary-universe theorem，也不以包装 theorem 隐藏这一真实边界。
- 新 inertia aggregate、原 `Fibered.lean`、generic 04YR leaves、代表性 Chap04 消费者与完整
  `Chap04.lean` 均通过轻量 `lake lean`；未运行 `lake build`。

## 2026-08-06：source facade 与 naturality owner 再收口

- 重新检查发现旧的 `4_34_2_3.lean` 已从 source recall 膨胀成跨专题 discovery 清单（38 个
  import、数百条无标签 `#check`）。现已收回为 04Z4 原文的两个原子 clause：
  `RelativeInertia.map` 与 `Inertia.map`；中性/typed computation、naturality、verticality 和
  strong-trans 路径继续由 ReasLib focused leaves 与 `CHAP04.md` 路由，不再由章节文件充当
  第二个聚合 owner。文件从 822 行降至 42 行，数学量词、对象与方向没有改变，复用评级 **A**。
- `Lemma_4_34_1.lean` 同样只保留 034H 的 comparison-equivalence 与 projection-fibredness
  两个 source 条款，删除 27 条内部 component probe；`Lemma_4_35_12.lean` 改用
  `Groupoids.Objects.Computations` 的窄入口；2-Yoneda 与 `Remark_4_43_12` 分别只保留主
  equivalence / source-level right-internal-Hom clauses。实现探针仍在对应 ReasLib owner 的
  `#check` 与 architecture 文档中，不污染 source-facing statement。
- `PseudoPullback.pseudofunctor.map₂.naturality` 的重复声明已消除：点式 component 与
  `IsHomLift` 在 `Computations.Action`，naturality/extensionality 在新建的
  `Computations.Naturality`；历史 `Pseudofunctor.Naturality` 只作导入路由。这样每个声明有
  唯一 owner，focused consumer 不再遇到 duplicate declaration，且 003O 的兼容 `2`-cell
  语义保持普通 equality。
- `Inertia.LocalEquivalence` 补入 `Projection.Fiberedness.Based`，使异构
  `CartesianBasedFunctor.Inertia.map` 的局部等价性定理能由 source/target fibredness 实例
  自动闭合；没有新增假实例或弱化假设。上述改动的 focused `lake lean` 检查均通过，输出仅为
  statement-stage 既有 `sorry` 警告。随后完整 `stacks_project/Chap04.lean` 与
  `ReasLib.CategoryTheory.Fibered.lean` 均以 exit 0 通过轻量 `lake lean`；未运行
  `lake build`。

本轮最终回归覆盖了新的 `Inertia` 综合入口、04YR generic LeftLegDiagonal leaves、04Z6
square bilimit leaves、two-fibre-product map/pseudofunctor aggregates、五个 source facade
以及七个代表性 Chap04 消费者。结果均为 exit 0；日志中的 `sorryAx` 只来自现有
statement-stage 命题/相容性字段，不是新增的 concrete data placeholder。历史审计段落保留
为变更记录，以上述本节和当前源码为准。

## 2026-08-06：04Z7 diagonal 物理分层

- Wiki 04Z7 的 source criterion 现在由 `Groupoids/Diagonal/Equivalence` 单独拥有；通用
  universal-lift 数据在 `Diagonal/Construction`，`fstIso`/`sndIso` 的 vertex-component
  归约在 `Diagonal/Computations`。原 `Groupoids/Diagonal` 仅保留三层的无声明聚合，因此
  04Z7 source facade 仍可使用旧 import，而需要单个 diagonal map 的下游可以避开
  `CategoricalPullback.Diagonal` 和 fibrewise criterion 的依赖。
- `Groupoids` 聚合现正式导出 `Diagonal`，`Fibered` 根入口移除重复导入；声明名、namespace、
  universe 参数和 04Z7 语义均未改变。`Lemma_4_35_10` 已改为直接导入
  `Diagonal.Equivalence`，三个 focused leaves、兼容聚合、该 source facade 与
  完整 `Chap04`/`Fibered` 回归均已通过 `lake lean`，只保留 statement-stage 预期警告。
- `4_34_2_4.lean` 也已从 5 个专题 import 和实现探针收回为单一 04Z5 source recall，直接
  导入 `ToInertia.Construction`；对象/箭头/naturality 计算继续由 `ToInertia.Computations`
  及其 typed bridges 所有，章节文件不再承担第二个聚合 owner。
- 同一原则已应用到 `4_34_2_1.lean`、`4_34_2_2.lean`：两者分别只保留 042H、04Z3 的
  两个 source clauses，并改用 `Based.Construction`、`Section.Construction` 的窄入口；
  `4_34_2_3.lean` 改用 `Functoriality.Map`。三文件均由 `lake lean` exit 0，删除的
  stable/Cartesian 探针不属于教材 statement，也没有从 ReasLib owner 移除任何 API。

## 2026-08-06：source facade 的第二轮收口

- `Definition_4_34_2.lean` 现只回顾 034I 的 relative/absolute inertia 两个 canonical
  owners，直接导入 `Inertia.Projection.Objects`；定义数据仍由 neutral ReasLib carrier
  持有，章节文件不再复制对象构造或投影探针。
- `Lemma_4_34_3.lean` 现只回顾 04Z6 的 relative-inertia bilimit。它显式导入
  `CategoryOver.Fiber` 与 `Inertia/Square/Bilimit/Construction`：前者提供
  `FiberedCategoryOver`/`toBasedFunctor` 的 source-facing 类型，后者提供唯一 bilimit
  owner。这是必要的窄依赖，不是回退到 `Fibered` 大聚合。
- `Lemma_4_41_2_2_Yoneda_lemma.lean`、`Remark_4_43_7.lean`、`Lemma_4_2_18.lean`
  分别收回为 004B、0FFR、05SG 的 source clauses；实现层的 internal-Hom、duality 与
  objwise-iso-lift readouts 继续在 focused ReasLib leaves 中提供。三者均通过目标文件的
  `lake lean` 检查，未引入别名或额外假设。

## 2026-08-06：Wiki 原子条款与高频下游入口再收口

- 本轮按 Wiki 的语义粒度重新检查 4.14、4.18、4.20、4.21、4.22、4.27、4.31、4.35、4.38
  和 4.40 的 source facade。`Remark_4_21_3`、`Remark_4_21_6`、`Lemma_4_14_10`、
  `Lemma_4_18_1`、`Definition_4_19_1`、`Definition_4_20_1`、`Example_4_22_6`、
  `Remark_4_27_3`、`Definition_4_31_2`、`Example_4_31_3`、`Lemma_4_31_10`、
  `Example_4_35_4`、`Example_4_35_5`、`Lemma_4_35_7`、`Lemma_4_35_12`、
  `Lemma_4_35_15`、`Definition_4_40_1`、`Lemma_4_40_3`、`Example_4_38_7` 现在只保留
  与各自标签相邻的原子 `#check`/recall 条款；实现目录、构造器和计算探针回到
  ReasLib 的唯一 owner。这样分别对应 Wiki 的反对称化/过滤性 [0CN1](https://stacks.math.columbia.edu/tag/0CN1)、
  finite-directed 与 filtered [09P8](https://stacks.math.columbia.edu/tag/09P8)、Fubini [002M](https://stacks.math.columbia.edu/tag/002M)、
  localization comparison [05Q1](https://stacks.math.columbia.edu/tag/05Q1) 与 [05Q5](https://stacks.math.columbia.edu/tag/05Q5)、
  2-fibre product [003Q](https://stacks.math.columbia.edu/tag/003Q)、representability [0046](https://stacks.math.columbia.edu/tag/0046)、
  groupoid-fibred examples [003U](https://stacks.math.columbia.edu/tag/003U)、以及 representable-elements/slice [0044](https://stacks.math.columbia.edu/tag/0044)。
  这些 source 文件逐一通过 `lake lean <file> -- -q`，没有新增 alias、假数据或弱化原假设。
- `4_27_7_1`/`4_27_15_1` 现在分别直接消费 `LeftFractionColimit.Comparison` 与
  `RightFractionColimit.Comparison` 的 Hom-colimit comparison；`Definition_4_40_1` 直接消费
  `Representable.Slice` 的 `IsRepresentable`。这使“存在/等价”由 canonical owner 表达，章节
  facade 不再重复展开 colimit 或 slice 的实现细节，复用评级 **A**。
- `DiagonalComparison/Comparison/Construction` 进一步拆为 `Basic`（唯一 concrete object owner）、
  `Naturality`（bundled functor 与 `map.comm`/`map.naturality`）和 `Computations`（base/fst/snd、
  automorphism 及逆向 readouts）。旧 `Construction` 与 `Computations` 路径仅聚合导出；其余
  `Inverse/Unit/Counit/Equivalence` 只依赖这些中性层。该分层对应 Wiki 034H 的 relative-inertia
  diagonal comparison 与 04Z7 的 groupoid-fibred diagonal criterion，见 [034H](https://stacks.math.columbia.edu/tag/034H)
  和 [04Z7](https://stacks.math.columbia.edu/tag/04Z7)，避免在 fixed/groupoid specialization
  中复制 carrier 或 comparison data。所有新叶及 `Chap04`/`Fibered` 聚合检查通过，复用评级 **A**。
- `Relative/StrongTrans/IdentitySection/Construction` 拆为 `Component` 与 `StrongTrans`：前者
  提供 component、双向 naturality、`IsHomLift`，后者只组装 `Pseudofunctor.StrongTrans` 的
  coherence。下游只需计算组件时不再引入完整强变换；旧路径仍是无声明聚合。这与 Wiki 042H/04Z3
  的 identity-section structure-map 语义一致，见 [042H](https://stacks.math.columbia.edu/tag/042H)
  和 [04Z3](https://stacks.math.columbia.edu/tag/04Z3)。
- 原先暴露的 `RelativeInertia.Implementation.Comparison.obj` 已改名为唯一的中性 concrete owner
  `BasedFunctor.RelativeInertia.diagonalComparisonObj`；`Implementation` 只保留私有装配细节，
  不再泄漏 scaffolding 名称，也没有添加 alias。`diagonalComparison.obj_eq` 给出对象映射与该
  owner 的规格桥；公共下游优先使用 `BasedFunctor.RelativeInertia.diagonalComparison` 及其
  `.obj/.map/.aut` 计算 API。这样既保留跨叶所需的确定性数据，也符合 mathlib 的
  data-owner/namespace 分层。
- 04Z7 的主判据不再用 `∃ e, e.hom = Hom.diagonal F` 暴露 equality transport，而直接使用
  `BasedFunctor.IsEquivalence (toBasedFunctor (Hom.diagonal F))`。这是项目已有的固定 morphism
  等价性质，可直接接入 `asQuasiInverse`、`asEquivalenceOf` 和 fibred bicategory 的通用 packaging
  bridge；source facade 同步使用该 statement。`Groupoids/Diagonal/Equivalence.lean` 与
  `Lemma_4_35_10.lean` 均通过 `lake lean -- -q`，Wiki 04Z7 的“fully faithful 当且仅当 diagonal
  为等价”语义保持不变，同时下游不再手动消去等价对象中的 forward-map 等式。
- 左右分式 Hom-colimit 的 canonical comparison 现在双向都可在 coprojection 上计算：
  Left 的 `homColimit.iso.{hom_ι,inv_hom_ι}` 和 Right 的
  `homColimit.quotientIso.{hom_ι,inv_hom_ι}` 直接读写显式 `homMk` quotient；Right 的
  `homColimit.iso.{hom_ι,inv_ι}` 对应 mathlib canonical `W.Q` 中的 `mapQ`。这些都是现有
  isomorphism 的 computation statements，没有引入新代表元选择、alias 或平行 owner；两个 focused
  `Comparison` leaves 逐文件通过 `lake lean`。

## 2026-08-06：004B choice-free owner 与显式 Yoneda section 分层

- 对照 [Stacks 004B](https://stacks.math.columbia.edu/tag/004B)，主命题只断言恒等切片求值
  `BasedCategory.Yoneda.evaluation p U` 是等价；证明中选取 pullback 只是构造逆的方式，不应成为
  主 statement 的导入负担。现将 `evaluation.isEquivalence` 迁入窄叶
  `BasedCategory/Yoneda/Equivalence`，而基础求值数据继续由 `Yoneda/Basic` 唯一拥有。
- cleavage-selected inverse 已按 `Section/{Construction,Naturality,Equivalence}` 拆分：构造叶拥有
  `sectionOfCleavage` 及 object/map、unit/counit component；naturality 叶拥有双向自然性、打包
  natural isomorphism 及 component 计算；equivalence 叶只负责 quasi-inverse/equivalence 打包。
  公共声明直接迁移，名字和类型未变，没有 alias、平行数据 owner 或 raw choice 暴露。
- [Stacks 0GWI](https://stacks.math.columbia.edu/tag/0GWI) 的一般 fibred-category 版本仍由
  `FiberedCategoryOver.YonedaSlice` 的 cartesian-functor owner 承担；本次没有把 004B 的普通
  `Cat/C` Hom-category statement 过度推广成另一种对象。`Lemma_4_41_2_2_Yoneda_lemma` 已改用
  `Yoneda.Equivalence` 窄入口，五个新叶/聚合与 source facade 均通过 `lake lean -- -q`。

## 2026-08-06：通用 cone、Fubini 与 two-Yoneda 的下游分层

- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O) 中任意兼容 cone morphism/
  `2`-cell 的数据，以及 [Stacks 003Q](https://stacks.math.columbia.edu/tag/003Q) 中另行施加的
  biterminal universal property，通用 `PseudoCone.{map,fac,homMk,map₂,hom₂Mk}` 及其计算、extensionality
  API 已迁到中性 owner `Bicategory/Limits/PseudoCone/Hom`。`PseudoPullback/Hom` 进一步拆成
  `Basic/Construction/Computations/Functoriality/Bilimit`；旧入口均为无声明 aggregate，没有 alias。
  下游可只为 readable cone 数据或 computation lemmas 付出对应依赖，只有 universal-property
  consumers 才导入 `Bilimit`。
- [Stacks 002M](https://stacks.math.columbia.edu/tag/002M) 的 Fubini statement 将存在性、canonical
  comparison 与投影/余投影上的计算分成不同使用层。因此极限和余极限两侧均已拆为
  `Basic/Comparison/Computations`，`Colimits`、`Limits` 旧路径只聚合；Chap04 的 4.14.10 facade
  只导入 comparison 层，不再借传递导入取得实现细节。
- 对照 [Stacks 076J](https://stacks.math.columbia.edu/tag/076J) 的“构造 identity-evaluation comparison，
  再由 fiberwise equivalence 推出 total equivalence”，`TwoYoneda/Comparison` 已拆成
  `Construction` 与 `Equivalence`。前者唯一拥有 `splitToOriginal` 及 `comm/obj/map`，后者拥有
  fiberwise/total/bicategorical packaging；旧路径不保留别名。
- 第三轮 source-facade 收口覆盖 4.18.4、4.18.6、4.18.7、4.19.9、4.22.3、4.26.2、4.36.3、
  4.38.2、4.39.2：各文件只保留对应标签的原子 source clauses，删除实现 owner 的发现性探针，
  没有删除 ReasLib API、改变数学假设或引入平行 owner。九个文件逐一通过轻量检查。
- 模块拆分后全量检查准确暴露了 `LocallyInducedTwoFibreProduct/Fibered/Pith` 对
  `Bicategory.IsBiterminal` 的隐式依赖；consumer 现直接导入中性 `Bicategory/Biterminal` owner，
  而不是重新扩大 aggregate。该文件的 focused `lake lean` 检查通过。
- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O) 的三顶点/两生成箭头兼容数据与
  [Stacks 003Q](https://stacks.math.columbia.edu/tag/003Q) 的最终性层，
  `CospanTransform` 的等价 API 已拆为 `Equivalence/{Basic,Components,Construction,Computations}`。
  `Basic` 只保留三顶点等价及 comparison isomorphism 的 concrete owner，`Components` 只提供
  vertexwise inverse/unit/counit 读出，`Construction` 提供 `equivalenceOfComponents`、
  `pointwiseEquivalenceMk`、`equivalenceMk`，`Computations` 提供 endpoint/mate 公式；旧
  `Cospan/Equivalence` 是纯 aggregate。这样 source-facing 的完整输入仍是显式数据，逆自然性和
  coherence 复用 generic pointwise-equivalence owner，复用评级 **A**，且 constructor-only 下游
  不必加载全部 computation 叶。

## 2026-08-06：003O/003Q 的 object、1-cell、2-cell 与 finality 分层

- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O)，2-commutative diagram 的
  object 是 apex、两条腿与可逆 comparison；其 `1`-cell 是 apex map 加两条 compatible
  comparison cells，`2`-cell 是 apex `2`-morphism及两条生成相容式。当前中性 API 分别由
  `PseudoPullbackCone`、`PseudoCone`/`PseudoPullbackCone` Hom、`CospanTransform` 和
  `CospanTransform.Hom` 承担，没有另建 source-specific carrier。
- 对照 [Stacks 003Q](https://stacks.math.columbia.edu/tag/003Q)，2-fibre product 的 finality
  不是 square data 的字段。原 `PseudoPullback/PseudoCone.lean` 已拆为
  `PseudoCone/{Construction,Computations,Bilimit}`：前两层只处理显式 normalization 及其顶点、
  生成元和 round-trip 公式，只有 `Bilimit` 引入 `PseudoPullbackCone.IsBilimit` 与 preservation/
  reflection bridge；旧路径为纯 aggregate。该层级与 003O/003Q 的数学边界完全一致，复用评级
  **A**。
- walking-cospan API 进一步按长期下游职责拆分：`Cospan/Hom` 处理 `1`-cell，
  `Cospan/Modification` 处理 `2`-cell，`Cospan/Map` 分离 pseudofunctor 对两者的作用，
  `Cospan/Equivalence` 只处理 pointwise-equivalence packaging。各根路径均为无声明 aggregate，
  public declaration 的名字与类型直接迁移，没有 alias；constructor、computation、naturality、
  identity/composition 与 hom-functor 层可以分别导入。
- 全量回归暴露并修正了若干旧传递依赖：`Hom/Bilimit` 与 `ChangeCospan/Equivalence` 现在直接导入
  `PseudoCone.Bilimit`；两个 two-fibre-product forgetful consumers 直接导入 `Map.Modification`；
  `Swap/Transform`、`Equivalence/Construction`、`mapCospan` identity/composition leaves 也直接导入
  各自使用的 `Hom` owner。没有用扩大根 aggregate 来掩盖缺口。
- 新叶、代表性直接消费者、完整 `stacks_project/Chap04.lean` 与
  `ReasLib/CategoryTheory/Fibered.lean` 均以 `lake lean -- -q` exit 0 通过。输出只含
  STATEMENT 阶段已有的 `sorry`/`sorryAx` 提示；未运行 `lake build`。

## 2026-08-07：ChangeCospan action 的中性 Hom 层与 Wiki 复核

- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O)，changed-cospan 的 Hom 不是新的
  square 对象：其 `1`-cell 仍是 readable cone 的 apex map 加 comparison modification，其
  `2`-cell 仍是 apex `2`-cell 加兼容性。原 `ChangeCospan/Hom.lean` 将 component assembly、三个
  concrete constructors 和六个 readout 混在一起；现迁为 `Hom/Construction` 与
  `Hom/Computations`。构造层直接导入中性的 `PseudoPullback.Hom.Construction`，并在同一 owner
  内封装 presentation-conjugation 的 private component/naturality，避免跨模块私有声明失效。
  旧 `Hom.lean` 仅作聚合入口，没有 alias 或第二个数据 owner。
- 对照 [Stacks 003Q](https://stacks.math.columbia.edu/tag/003Q)，finality/biterminality 仍只在
  `PseudoPullback.PseudoCone.Bilimit` 与 `Hom.Bilimit` 层出现；changed-cospan action 不携带
  universal-property 字段。对照 [Stacks 04YR](https://stacks.math.columbia.edu/tag/04YR)，
  diagonal/base-change consumer 因而只需导入 presentation、action 和 coherence，不会被迫
  取得 finality 证明。这是对数学含义的正确 generalization，而非把 Chap04 的 source facade
  文字直接复制为局部结构。
- `Cospan/Map/Coherence` 同步拆为 `Construction/Computations`，`Modification/Iso` 拆为同样的
  两层，且 Identity/Composition 及 bundled consumers 已收紧到实际使用的 owner。`Cospan/Equivalence`
  保持 `Basic/Components/Construction/Computations` 四层；进一步切分没有收益，因为剩余声明
  都是同一 pointwise-equivalence 的 Prop readouts，且没有独立直接消费者。该判断以“下游最小
  import + concrete data 唯一 owner + proposition readout 可选”为复用标准，当前评级 **A**。
- changed-cospan 的 presentation 比较现在也按 `Presentation/{Construction,Computations}` 分层：
  readable/generic cone 比较与 modification isomorphism 只在 Construction 建立，vertex/component
  公式在 Computations 中按需导入。普通 cospan modification action 进一步按
  `Modification/{Construction,Functoriality,Computations}` 分层，identity/反向 vertical-composition
  laws 不再污染 constructor-only imports；`TransformationFunctor/{Construction,Computations}`
  只负责把该 action 提升到 transformation hom-category。
- readable pseudofunctor 的 concrete assembly 与字段公式现分为
  `Pseudofunctor/{Basic,Computations}`；沿 cospan modification 的反变 strong transformation
  单独放在 `Pseudofunctor/Modification/{Construction,Computations}`，并进一步拆成
  `Construction/{Component,StrongTrans}` 与 `Computations/{Action,StrongTrans}`。这保留了
  003O 的 object/1-cell/2-cell 数据边界，也不把 003Q finality 误塞进 action carrier；下游只
  需要普通 changed-cospan action 时不再加载 modification coherence。当前这些层的复用评级仍为 **A**。
- 额外修正了 `StackOver.Hom.IsEquivalence` 的 owner：原先未限定的 `.IsEquivalence` 因 coercion
  解析成普通 `Functor.IsEquivalence`，不符合 stack morphism 的 based-equivalence 数学含义。现由
  `BasedFunctor.IsEquivalence (FiberedCategoryOver.toBasedFunctor (toMor F))` 直接持有，并补上
  `BasedCategory/Equivalence/Basic` 的窄 import；这使 `Stack/Over/Hom` 与其 bicategorical
  packaging 共用同一个中性 predicate。
- 本轮 focused `lake lean` 已覆盖上述所有 Construction/Computations/aggregation leaves；
  `stacks_project/Chap04.lean` 与 `ReasLib/CategoryTheory/Fibered.lean` 全量检查均已 exit 0
  （Fibered 聚合 4139/4139）。输出仅有 statement-stage 的 `sorry` 警告，不使用 `lake build`。

## 2026-08-07：三顶点 comparison、换图 2-cell 与局部诱导分层

- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O) 的三顶点 walking-cospan 数据，
  readable cone morphism 现在不仅公开 `fstFac`/`sndFac` 与相应 isomorphism，也公开中心顶点的
  `baseFac`/`baseIso`。二者直接投影 generic `PseudoCone.fac` 在 `WalkingCospan.one` 的分量，不是
  第二份 coherence data。`lift.{baseIso,hom.baseFac,hom.baseIso}` 同步暴露 universal map 的中心
  comparison，因此下游不再展开 `lift.comparisonIso` 或手写 walking-cospan 顶点。
- 对照 [Stacks 02XA](https://stacks.math.columbia.edu/tag/02XA) 中由两侧 comparison isomorphism
  诱导 2-fibre-product map，以及 [Stacks 0H1A](https://stacks.math.columbia.edu/tag/0H1A) 中沿
  2-cartesian square 拼接 dotted-arrow comparison 的实际用法，`mapCospan.baseIso`、
  `mapCospan.map₂.base`、identity/composition comparison 的 `.hom_base`/`.inv_base` 已补齐。
  现在 left/right/base 三个顶点都有相同粒度的 computation surface；这显著减少下游以 generic
  modification component 手工恢复中心公式的代码量，同时没有引入新选择。
- changed-cospan 的公开名字已直接迁入角色 namespace：
  `changeCospan.modification.{map,naturality,strongTrans}`、
  `changeCospan.presentation.modification.iso` 与 `changeCospan.transformation.functor.iso`。
  所有直接消费者、docstring 与审计探针同步迁移，旧名无残留，也没有 compatibility alias。
  这使每段声明名保持短而可导航，并把 datum、naturality、bundled strong transformation 明确分层。
- `PseudoPullback/LocallyInduced` 已拆为 `Basic`、`Computations`、`Bilimit`：前者只拥有 forgetful
  cone 与 pseudofunctor，第二层拥有字段、`1`-/`2`-cell、identity/composition 读出，最后一层才
  引入 `IsBilimit` 提升条件；旧路径仅聚合。这与 [Stacks 003Q](https://stacks.math.columbia.edu/tag/003Q)
  把 finality 放在原始 2-交换图之外的边界一致。
- readable symmetry 统一使用 `PseudoPullbackCone.swap` namespace；显式性质传递为
  `swap.isBilimitOf`，canonical typeclass 入口为 `swap.isBilimit`，双向判据为
  `swap.isBilimit_iff`。均为直接改名或 Prop API，没有别名和新数据 owner。
- 上述 focused leaves、`PseudoPullback`、`Cospan`、`Chap04` 与 `Fibered` 聚合均通过轻量
  `lake lean -- -q` 检查；当前复用评级 **A**。该评级基于唯一 generic data owner、三顶点完整
  computation API、2-cell/naturality/coherence 分层和 finality 的独立 import，而不是仅以当前
  Chap04 是否少写几行为标准。

## 2026-08-07：HomProperty 闭包与 universal-map structured API

- 对照 mathlib `ObjectProperty.IsClosedUnderIsomorphisms`，中性
  `Bicategory.HomProperty` 现在提供 bundled `IsClosedUnderIsomorphisms`，并补齐
  `prop_of_iso`、`prop_iff_of_iso`、`prop_of_isIso`、`prop_iff_of_isIso` 四个 transport lemma。
  这把成对端点的闭包条件提升到统一的 reusable assumption `[Q.IsClosedUnderIsomorphisms]`，不再
  让每个 locally induced 下游重复写 `∀ X Y, (Q X Y).IsClosedUnderIsomorphisms`。具体 owner
  已同步到 fibred categories over a base、普通/异宇宙 relative representability 和 tight
  pseudo-comma morphisms；没有增加自动桥接 instance，以避免 typeclass loop。
- `MapCospan` 增加独立的 `Hom` 叶：`mapCospan.hom` 直接复用 `PseudoPullbackCone.lift.hom`，
  并提供 `.map`/`.fac` 规格；`Projections` 现在同时提供 `hom.{fstFac,sndFac,baseFac}` 以及
  三个方向的 `.fstIso/.sndIso/.baseIso`。这将 02XA 所需的诱导 map 表达为可直接传给后续
  cone/pasting API 的结构化 morphism，而不是让下游重新组装 comparison modification。
- `MapCospan/Functoriality/Computations` aggregate 现在显式导出基础 `MapCospan.Computations`，
  因而一个 computation 入口完整覆盖 `map₂` 的三顶点、identity/composition 与 functoriality
  projection；同时补上 presentation comparison 的逆向 naturality，便于从 neutral
  `PseudoCone.mapDiagram` 结果回到 readable `mapCospan`。
- 这些改动对应 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O) 对 object/1-cell/2-cell
  分层和 [02XA](https://stacks.math.columbia.edu/tag/02XA) 的 diagram-induced map；仍需在
  neutral `PseudoCone.mapDiagram` 层评估两侧 modification 的 horizontal naturality（不应在
  `MapCospan` 中复制一套证明）。当前新增/变更叶的复用评级 **A**，该待办不降低现有 API 的
  语义正确性，但会影响复杂 pasting 下游的 proof 代码量。

## 2026-08-07：neutral mapDiagram whiskering 与对称投影 API

- 上述待办已在 generic `PseudoCone` composition leaf 收口：新增
  `mapDiagram.map₂.whiskerLeft` 与 `mapDiagram.map₂.whiskerRight`，以
  `comp.iso.inv ≫ (...) ≫ comp.iso.hom` 的正确方向表达 universal-map action 对左右
  whiskering 的兼容性。它们是 neutral pseudofunctor-style `2`-cell API，MapCospan 只需
  复用，不再复制 cospan-specific paste。
- `Symmetry/Biterminal` 新增局部群胚下 `swap.isBiterminalOf`、`isBiterminalOfSwap` 与
  `swap.isBiterminal_iff`；`Pith/Basic` 提供 `toPith.iso.{hom,inv}`，`Pith/Symmetry` 提供
  `toPith.swap`。这些均是已有四字段数据/既有 bilimit bridge 的 readout，没有新增逆或
  选择。`ProjectionEquivalence/Right` 现在以 `fstEquivalence.homIso.{hom,inv}` 对称暴露
  左侧 `sndEquivalence.homIso` 的 projection alignment，unit/counit 也保持同一粒度。
- Wiki 003Q 的 finality 与 003O 的 square data 仍严格分层：biterminal leaf 只作局部群胚
  bridge，Pith/Symmetry 只作 data computation。当前这些 focused leaves 串行检查通过，复用
  评级 **A**；尚未构造不存在的 generic swap pseudofunctor，因为当前 `swap` 仍是四字段
  presentation operation，强行推广会引入不真实的 cone-map/2-cell 数据。

## 2026-08-07：locally-induced membership 闭包与 projection-equivalence 原子化

- 对照 [Stacks 003O](https://stacks.math.columbia.edu/tag/003O) 的三顶点兼容数据，
  `LocallyInduced.TwoFibreProduct.Projections` 现在提供
  `fst_mem`、`snd_mem`、`mem_of_comp_fst_snd` 与 `mem_iff`。前两者只需要选定投影证书；
  后两者才需要 detection。这样构造 selected map 时不必引入不相关的
  `IsClosedUnderIsomorphisms`，而重建 apex membership 时可以直接使用一个标准 iff。
- `LocallyInduced.TwoFibreProduct.map.{fst_mem,snd_mem,mem}` 的假设按同样顺序分层：两条
  projection membership 只需要 bundled hom-property closure，完整 map membership 才增加
  detection。`pseudofunctor.ambientBase.obj_mem`/`ambient` 的签名也已收窄到实际需要的
  multiplicativity 与 relative pseudo-pullback closure；这避免把并未参与对象构造的实例
  暴露给后续 statement。
- `ProjectionEquivalence/Computations` 新增四个原子规则
  `ofLeftEquivalence.iso.{hom,inv}` 与 `ofRightEquivalence.iso.{hom,inv}`。它们只是已有
  comparison `Iso` 的方向性投影，不添加新的数据 owner；兼容 aggregate 已导出该叶。
  这对应 Wiki 02XA 中反复使用的 comparison-cell pasting，且保持 003Q 的 bilimit 条件在
  独立 proposition 层，不会因导入 computation 而改变泛化层级。
- generic `LocallyInducedBicategory.equivalenceMk` 现在公开 whole `unit`/`counit` 以及各自
  `.hom`/`.inv` 的原子计算规则；ambient 公式统一经过 `Iso.toAmbient`，不再把内部
  `.hom.hom` 表示泄漏到 public statement。two-fibre-product 的 `graph.equivalence` 与
  `swap.equivalence` 只补 whole unit/counit bridge，右端复用已有 ambient equivalence 和
  `Q.isoMk`。因此这一层提供的是 computation API，而不是第二套 equivalence data。
- 本轮串行检查覆盖 `HomProperty`、locally-induced Basic/Map/Pseudofunctor Construction、
  `LocallyInduced/Computations/Lift`、`ProjectionEquivalence/Computations`、generic
  `LocallyInduced/Equivalence` 以及 graph/swap equivalence leaves；均 exit 0，输出仅为
  statement 阶段既有 `sorry`/`sorryAx` 提示。
