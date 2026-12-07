# Chap05 statement / API 抽象层级审计（mathlib 4.32）

更新时间：2026-07-29

## 当前决策

本轮按真正的数学 owner 将可复用部分迁入 `ReasLib.Topology`，同时保留 Chap05 中带 source
label 的薄 `@[stacks] #check` 表面。迁移门槛不是“教材中出现过”，而是以下至少一项：Mathlib
没有合适 owner、多个 item/章节会消费、或下游已重复构造同一 data/transport/computation API。

当前依赖层级是：

```text
mathlib canonical owner
  → ReasLib.Topology 中性数学 owner
  → Chap05 source compatibility surface 和任意下游 consumer
```

`ReasLib` 不反向 import `stacks_project`。声明继续使用中性的数学对象、mathlib 命名和足够
一般的参数；原文的编号、额外 setup 和 presentation 只停留在 source-facing companion。

## 本轮共享层迁移

| 数学层 | ReasLib owner | Chap05 source 范围 | 设计判断 |
|---|---|---|---|
| maps | `Maps/{Equalizer,Open,OpenQuotient,ClosedQuotient}` | 5.3, 5.6, 5.21 | 复用 Mathlib map predicates；只补 equality locus 与真实缺失的 subset transport。 |
| locally closed / constructible | `LocallyClosed/FiniteUnion`、`Constructible/{FiniteUnion,Irreducible,Neighborhood,Specialization}` | 5.15, 5.16, 5.18, 5.19 | 用 `Set.Finite`、`IsConstructible` 和 irreducible trace，避免以 source-specific `Fintype` 或 wrapper 建模。 |
| irreducible / sober | `IrreducibleCloseds/*`、`Sober/*` | 5.8, 5.11 | `IrreducibleCloseds` 是 carrier；soberification、generic point、Kolmogorov reflection 分成 data、computation 和 universal-property leaves。 |
| Noetherian / dimension | `Noetherian`、`IrreducibleComponents`、`KrullDimension/*`、`Specialization/*`、`Catenary` | 5.9--5.12, 5.20 | Mathlib 继续拥有 canonical space/order objects；ReasLib 增加局部性、transport、interval-codimension、dimension-function torsor 与局部 existence surface。 |
| compact-open / spectral | `CompactOpen/{Intersection,Difference}`、`Spectral/*` | 5.24 | 先给无谱性假设的 directed-intersection data，再在 spectral leaf 加专用结论；`W \\ E` 不错误绑定为 `nhdsKer E \\ E`。 |

所有关键 source-derived owner 都带相应 `@[stacks]` tag；每个主题的聚合文件只做短导入，方便
discoverability，而不是新的 API owner。日常下游应优先 import 最窄 leaf。

## 每个 item 的五项评价

1. **已有库复用**：先找 canonical owner、已有 theorem 和标准 bundled object。重复定义
   mathlib predicate、只改名的 wrapper、平行 carrier 都视为负债。
2. **数学 generality**：去掉只属于原文排版的参数和编码，但不删除数学假设，也不把局部假设
   偷换成全局 typeclass。canonical theorem 若更强或更弱，保留 source-faithful statement，
   另加 bridge。
3. **形式化表达**：表达数学数据和 universal property，而不是逐字翻译自然语言。例如直接给出
   `generateFrom B`，用 equality locus 表示 fiber product 子集，用 canonical map/cone 表示
   极限图式。
4. **mathlib 建模一致性**：优先使用 `Set`、subtype、`Opens`、`CompactOpens`、
   `IrreducibleCloseds`、`TopCat`、`IsProperMap`、`Setoid.Partitions` 等既有 owner。
5. **长期复用和粒度**：把 data owner、`_iff`/spec、map/coe 计算定理、source specialization
   分开。下游不应展开 structure、重造 coercion equality，或从一个巨型 conjunction 中反复
   拆字段。

## 高中心性 owner 审计

本轮不再按教材顺序平均用力，而是先做源码交叉引用，重点检查跨章出现频繁、或已经诱发
下游私有重复证明的定义。结论如下：

| owner | 复用信号 | 本轮补齐的 canonical surface | 暂不做的工作 |
|---|---|---|---|
| `topologicalKrullDimAt` | 跨 Chap10、Chap28、Chap29、Chap33 高频使用；Chap10 两处各自重证 open-subtype invariance 和 homeomorphism invariance | 新增 specialization 单调性、`topologicalKrullDimAt_subtype_eq_of_isOpen` 和 `[simp] topologicalKrullDimAt_ne_bot`；已有 homeomorphism theorem 继续作为拓扑不变量接口 | Chap10 两条私有 transport 链已删除，直接消费 owner；不另造一个 `ℕ∞` 值局部维数 owner |
| `toIrreducibleCloseds` / soberification map | 5.8.16 是点到不可约闭集、连续映射作用和后续 universal property 的共同入口；Chap15 私有重证 point closure 在含该点的不可约闭集之下 | 除 coercion 与 `mapContinuous` 自然性 `[simp]` theorem 外，新增 `toIrreducibleCloseds_le_iff_mem`、self-membership 和 inclusion/specialization `_iff`；basic-open preimage 注册为 `[simp]` | Chap15 的单向私有投影已改为直接用 `_iff.mpr`；不扩张成新 wrapper/functor package |
| `LocallyNoetherianSpace` | 后续章节依赖该 class，但 subspace 和 homeomorphism transport 原先缺少 owner API | 新增 `IsOpen.locallyNoetherianSpace`、任意 `Set` subtype 的 inherited instance 和 `Homeomorph.locallyNoetherianSpace_iff`；一般 instance 复用 mathlib 的 `NoetherianSpace.set`，严格强于只处理 `Opens` | 已迁至 `ReasLib.Topology.Noetherian`；Chap05 只保留标签 surface |
| `irreducibleComponentNeighborhood` | Chap10 多处把“不经过给定点的不可约分支之并的补集”重复展开，并私有重造 membership、self-membership、openness 和 `OpenNhdsOf` 数据；旧调用还误放在 `IsDimensionFunction` 命名空间 | owner 只依赖不可约分支本身；membership 使用 bundled `irreducibleComponents X`，openness 先对任意 finite family 陈述，再给 Noetherian specialization；Noetherian 情形另有确定的 `OpenNhdsOf` 数据及 `[simp]` coe theorem | Chap10 的两组展开已改为直接消费 owner；只保留 finite-type 实例 pin，不保留平行 carrier/API |
| `EquidimensionalSpace` | Chap10、Chap28、Chap29、Chap33 反复以“所有不可约分支同维”消费 | 新增由共同维数直接构造 class 的 theorem，以及 `Homeomorph.equidimensionalSpace_iff` | Chap10 的同义私有 constructor 已删除；不把共同维数选择成 class data |
| `IrreducibleCloseds.restrict` / `codimBetween` / `CatenarySpace` | Chap10、Chap15、Chap28 复用；Chap15 已出现 interval order-isomorphism 与 catenarity transport 的重复实现，Chap10 私有重造 subtype restriction、closed-subspace interval 余维等式；5.11.5 是高频 locality owner | 对任意包含 `T` 的 subtype 提供 `T.restrict S hTS`、carrier、map-back 和 monotonicity API；另有不可约闭集 `OrderIso` 与 closed embedding 下的 codimension invariance、closed-subspace 便捷等式、定向 `Homeomorph.catenarySpace` 和 homeomorphism `_iff`，并给 bundled `Opens` 配置 inherited instance | Chap10/Chap15 的 subtype restriction、closed-subspace、homeomorphism 和 order-transport 私有重证已删除；closedness 只留在真正需要它的 codimension transport，纯 interval order isomorphism 仍保持为局部证明细节 |
| `IsFiniteUnionOfLocallyClosed` | 5.18.7 曾私有重做 empty/union/finite union/continuous preimage/difference 等闭包性 | owner 新增 finite `iUnion`、finite `sUnion`、continuous `preimage`、`sdiff`；5.18.7 已删除八个重复 helper，直接消费 owner methods | 已迁至 `ReasLib.Topology.LocallyClosed.FiniteUnion`；不为旧私有名字保留 alias |
| `IsImmediateSpecialization` / `IsDimensionFunction` | 跨 Chap05、Chap10、Chap15、Chap29、Chap33 使用；5.20.3/5.20.4 需要 open-subspace 限制，Chap10 又手工重做常数归一化 | 保留 `CovBy`/`GradeOrder` bridges；新增 open embedding 对 immediate specialization 的双向 bridge、dimension-function pullback/homeomorphism API、“局部常值函数沿 specialization 取同值”、加减局部常值函数的单向与 `_iff` transport、减常数归一化，以及沿 specialization 的弱单调和等值判别接口 | 不把 topology-specific source predicate 替换成裸 order grading，也不建立额外 torsor/package；source/core/action 三层保持原子接口 |
| `IsCompactOpenDirectedIntersection` | 5.24.7–5.24.8 集中使用，已有 membership、TFAE、diagram、cone、lift、`IsLimit` 和 source universal property | 数据与性质边界已经细粒度；补充 stable-subset transition、compact-open stage projection、difference inclusion/projection 的 ambient-value 计算 theorem，及有效的 compact-open-to-opens `[simp]` 规则 | 不因声明体量大而再造 package；`TopCat.ofHom` 经 `ConcreteCategory.hom` 的 subtype projection theorem 保持显式调用，不虚标为不会触发的 `[simp]` |
| constructible topology lemmas | 5.23.2 的 compact/T₂ bridges 被多个 spectral-space lemma 和 Chap10 直接消费 | 保留 `WithConstructibleTopology` 作为 instance owner；在显式 topology surface 上补充 `IsConstructible s ↔ IsClopen[constructibleTopology X] s` | 不为显式 topology 注册可能干扰 ambient topology search 的全局实例 |

这次选择的不是“所有常用名字都加 lemma”，而是要求至少满足一个明确标准：跨章高频、
下游已有重复实现、或 canonical owner 缺少最基本的计算/transport 接口。`IsGood`、
`LocallyClosedPartition` 等原始 token 命中含有命名空间碰撞或主要局限于单个 item，暂不据此
扩大公共 API。

同样重要的是拒绝错误泛化：没有加入“任意 Noetherian 空间在点处的局部维数等于经过该点
的不可约分支维数上确界”。Chap10 已记录两点 Noetherian 局部谱的 generic point 反例；
finite-type/Jacobson 条件在相应应用中是数学内容，不能为了把 theorem 提前到 Chap05 而删掉。

## 下游压力测试与边界结论

- Chap10 已直接消费 `topologicalKrullDimAt` 的 open-subtype/homeomorphism API、
  `irreducibleComponentNeighborhood` 的 membership/openness/`OpenNhdsOf` API、
  `EquidimensionalSpace.of_forall_topologicalKrullDim_eq`、`IrreducibleCloseds.restrict` 和
  closed-subspace codimension API。`Lemma_10_105_7` 已由 closed zero locus 经过
  `IsClosed.isLocallyClosed` 直接消费 `IsLocallyClosed.catenarySpace`；`Lemma_10_105_8` 已删除
  私有 restriction 构造，并以 owner 的 map-back/monotonicity surface 完成余维 transport。
- Chap15 已直接消费 point-closure order bridge 和 `Homeomorph.catenarySpace_iff`；为此删除的
  私有 order/catenarity transport 链不再有 consumer。
- 压力测试表明 ring equivalence 不应进入 Chap05：Chap05 只 own
  `CatenarySpace` 在 homeomorphism 下的 transport，`IsCatenaryRing` 和
  `UniversallyCatenaryRing` 的 ring-equivalence bridges 分别放在 Chap10 的 ring owner。
- universal-catenarity bridge 需要三个独立 universe：源环 carrier、目标环 carrier 和有限型
  代数量化层。将后两者绑定会迫使 consumer 重建私有 theorem，现已解耦。
- 压力测试也确认了“不进入 Chap05”的三类事实：连通性沿同胚直接复用 mathlib
  `Homeomorph.connectedSpace_iff`；quotient spectrum 的维数和不可约分支的 vanishing-ideal
  bridge 由 Chap10 的 affine/ring owner 承担；field 的 universal catenarity 是 Chap10 ring-layer
  instance。没有为这些事实再造 topology wrapper。
- 仅在单个 item 内被复用的 proof helper（例如 prime-spectrum point membership）继续保持
  `private`；没有因一个局部 consumer 而扩张 Chap05 公开 API。

## 本轮逐 item 精读结果

| item | canonical reuse | generality / formal modeling | fine-grained API | 结论 |
|---|---|---|---|---|
| 5.3.2 | 以 `isClosed_eq` 为核心 | 使用 `Set.univ.graphOn f`，而非另造 graph carrier | 保留 closed-graph specialization | 层级合适 |
| 5.3.4 | 以 `isClosed_eq` 为核心 | fiber product 只作为 `{p \| f p.1 = g p.2}` equality locus | 不建立第二套 bundled pullback | 层级合适 |
| 5.4.1–5.4.4 | 复用 `IsSeparatedMap`、closed-diagonal API 与 `IsSeparatedMap.pullback` | canonical predicates/core 不需要连续性；带标签 bridges 保留原文连续 map 与 base-change map setup | definition、closed-diagonal view、Hausdorff-source bridge、pullback bridge 分开；pullback bridge 以 `hf : IsSeparatedMap f` 为 method receiver | source/core 边界与调用表面均已修正 |
| 5.5.2 | 复用 `IsTopologicalBasis` 与 `generateFrom` | canonical generated-topology theorem 与原文的唯一拓扑存在性分层 | 只有 `existsUnique_topology_with_basis` 承担 source label；core 不重复贴标签 | owner 与 label 层级合适 |
| 5.5.4 | 复用 `TopologicalSpace.generateFrom`、`IsTopologicalBasis` | 标签直接落在 source 本体 `IsTopologicalBasis (finiteInterClosure B)`；不再让 generated-topology characterization 代替定义 owner | `eq_generateFrom_iff_isTopologicalBasis_finiteInterClosure` 保留为无标签精确 bridge | owner/characterization 层次已修正 |
| 5.5.5 | 直接复用 `generateFrom B` | 删除无信息的 `∃! t, t = generateFrom B` 包装 | 直接暴露 topology datum | 层级合适 |
| 5.5.6 | 目标 carrier 复用 membership-pattern quotient，拓扑复用 `generateFrom` | 显式存在 `Y` 与连续映射是 source 的真实构造，不用 wrapper 隐藏 | canonical 两条件 core 无标签；含三个原文性质的 theorem 独占 source label | 层级合适 |
| 5.6.1–5.6.2 | topology datum 与三个刻画分别直接复用 `induced`/`coinduced` 及 mathlib order/open/closed API | canonical core 保持对任意函数成立；带标签 companions 分别显式保留原文的 `Injective f`/`Surjective f` | topology owner、一般刻画、source specialization 三层分开，避免把“可特化得到”误当 source statement 已含原假设 | generality 与 source fidelity 已同时修正 |
| 5.6.3 | strict map 复用 `Topology.IsStrictMap`，submersive map 复用 `Topology.IsQuotientMap` | source 的“strict 且 surjective”只作为 canonical quotient-map owner 的等价刻画 | 两个 Definition 标签均落在 predicate owner；`isQuotientMap_iff_isStrictMap_surjective` 为无标签 companion | owner/characterization 层级已修正 |
| 5.6.4 / 5.21.6 | `IsOpenQuotientMap` 是共同 owner | closed-set reflection 最早在 5.6.4 建立，nowhere-dense 后项直接 import 消费 | 删除 5.21.6 的同名重复 theorem，避免平行 API 和聚合 import 冲突 | 跨 item owner 已统一 |
| 5.7.3 | closure/closedness 直接 recall canonical theorem，component 继续用 `connectedComponent` 与 `Maximal IsConnected` 接桥 | 第 (3)、(4) 条分别保留“任意 connected subset”与“每点唯一 component”的准确 `∃!` 量词 | `mem_connectedComponent`、相交时相等、不同则不交降为无标签 elimination companions；不再伪造第 (5)、(6) 条 | 四个 source clauses 与细粒度 API 已对齐 |
| 5.7.9 | 复用 `ConnectedComponents` 与 canonical lift | source 的 factorization 用显式 lift及其 continuity/factor equation 表达，而不是退化成匿名存在量词 | `connectedComponentsLift_spec` 是第 (2) 条唯一 source bundle；data、两个原子 facts 与 uniqueness 均为无标签 companions | 两条 source assertions 与 universal-property API 已分层 |
| 5.8.3 | 四条结论直接复用 closure、component closedness/extension 与 union owner | 第 (4) 条用 `sUnion_irreducibleComponents` 精确表达“每点属于某 component” | canonical point witness 的 membership/component facts 无标签保留，不再把一个 source clause 重复贴三次标签 | source clause 与 witness API 已分层 |
| 5.8.6 | 复用 `IsGenericPoint`、`T0Space`、`QuasiSober` | generic-point owner 对任意子集保持一般；带标签 `_iff` 固定 `IrreducibleCloseds X` 并保留 membership | generic-point spec 与 sober unique-generic-point bridge 分开 | source/core 边界已修正 |
| 5.8.10 | 复用 cofinite topology、singleton cover 与 discrete-subtype API | statements 对应当前原文的 Kolmogorov、非 quasi-sober、singleton sober cover | 删除旧版“singletons 是 irreducible components”的过时说明 | 与 2026-05 修订后原文一致 |
| 5.8.12 | topology datum 仍由 `generateFrom` 显式给出 | 闭集刻画和 sobriety 的一般 core 不需 infinitude；source companions 保留 `[Infinite Z]` | general core 与三个 source clauses 分开 | source 边界已修正 |
| 5.8.15 | 复用 `irreducibleComponentsEquivOfIsPreirreducibleFiber` | 仅补“每个 fiber irreducible”这一真实 specialization；由 fiber 非空推出 surjective | 显式 `OrderIso` 数据，正向 preimage、逆向 image 计算定理均为 `[simp]` | 层级与 computation surface 合适 |
| 5.8.16 | carrier 复用 `IrreducibleCloseds X`，Kolmogorov reflection 复用 `SeparationQuotient X` | soberification topology 是该 carrier 上的 canonical instance；连续映射通过 `IrreducibleCloseds.map` 函子性作用，不另造 wrapper type；point closure 的 order 不再由下游展开 `closure {x}` | 显式 `mapContinuous`、point-closure coercion/membership/order/specialization 与 map naturality API、basic-open `FrameHom`、opens `OrderIso`、sober target lift、sober-space homeomorphism、range/quotient homeomorphism与 T₀ target lift；`∃!` 仅保留 source-facing packaging | owner 位于 `ReasLib.Topology.IrreducibleCloseds` 与 `ReasLib.Topology.Sober`，source item 只保留兼容层 |
| 5.9.1–5.9.2 | global 情形复用 `NoetherianSpace` 及其任意 subtype instance；mathlib 暂无 local owner；有限不可约分支继续复用 canonical `irreducibleComponents` | primitive local 条件取 open Noetherian subspace，而非任意 filter witness；heredity提升到任意 set-subspace；component neighbourhood 的集合本身不要求 Noetherian，只有 openness 使用有限性 | class、完整 `_iff`、open/filter neighborhood bridges、global-to-local instance、set-subspace/homeomorphism transport；另有 `irreducibleComponentNeighborhood`、bundled-component membership、self-membership、finite/Noetherian openness、canonical `OpenNhdsOf` 与 coe computation | API 位于 `ReasLib.Topology.Noetherian` 与 `IrreducibleComponents`，source item 只保留兼容层 |
| 5.10.1 | 维数复用 `Order.krullDim`、`IrreducibleCloseds`、`Specializes` 与 open-embedding API | 点处维数保持为邻域 infimum；沿 specialization 单调；每个邻域非空，所以局部维数排除 `⊥`；不把需要 Jacobson 条件的 component 公式错误前移 | neighborhood bounds、attainment、specialization monotonicity、open-embedding/open-subtype/homeomorphism equality、nonnegative 与 `[simp] ne_bot` 分开 | 高频 owner 的 order/locality/transport surface 已补齐 |
| 5.10.5 | 复用 `irreducibleComponents` 与 `topologicalKrullDim` | 只要求各 component 维数相同，不额外要求维数有限，也不选择一个 class field dimension | intrinsic class field、整体 `_iff`、set-membership bridge、irreducible instance、共同维数 constructor、`Homeomorph.equidimensionalSpace_iff` 分开 | 层级合适 |
| 5.11.4–5.11.5 | 复用 interval、`Order.coheight`、`Order.krullDim`、不可约闭集 order isomorphism、closed embedding 与 `IsOpenCover` | `IrreducibleCloseds.restrict` 只要求 ambient irreducible closed set 包含于 subtype，不错误要求 subtype closed；不引入任意 grading；catenary 只保存 finite codimension 与 maximal-chain length；locality 通过 open/locally-closed subtype 表达；closedness 只用于 embedding 的 codimension invariance | restriction data、coe/map/mono computation，`codimBetween`、canonical comparison、order-isomorphism/closed-embedding invariance、closed-subspace bridge、class、整体 `_iff`、catenarity transport、homeomorphism `_iff`、additivity、open-cover criterion、locally-closed theorem、`Opens` instance 分开 | 高频 owner 的 subtype/order/topology/locality surface 已由真实 consumer 补齐 |
| 5.12.1–5.12.15 | 逐项对照 tags `005A`–`08ZP`；空间准紧复用 separation-free `CompactSpace`，准紧映射复用 `IsSpectralMap`，retrocompact 复用 `IsRetrocompact`，其余优先 direct recall canonical theorem | 5.12.4/5 只在原文要求处使用 `T2Space`；5.12.10/12 以 `CompactSpace + PrespectralSpace + QuasiSeparatedSpace` 精确表达“准紧、准紧开基、准紧开交仍准紧”，未偷加 `T₀`/Hausdorff；5.12.15 的 finite refinement statement 形式化为有限 cover 逐项落入原 cover member，且足以推出 canonical finite subcover | `Compactness/{Closed,ClosedPoints,Alexander}` 提供 compact-Hausdorff iff、闭点与 finite-refinement bridge；`Maps/Spectral` 提供值域 retrocompact；`ConnectedComponents/Clopen` 提供 `Set.IsIntersectionOfClopens`、component saturation 与非 Hausdorff clopen criterion；`Noetherian/Compactness` 提供任意 subset retrocompact。Chap05 均只保留带标签 `#check`。 | 已迁入 ReasLib；无反向 Chapter import，leaf 可直接供下游 import。 |
| 5.13.1–5.13.7 | 逐项对照 tags `0068`、`08ZR`、`0CQN`、`09UV`、`09UW`、`09UX`、`0CY5`；local quasi-compactness 直接复用 `LocallyCompactSpace`/`WeaklyLocallyCompactSpace`，Baire 结论复用 canonical `BaireSpace` theorem，shrinking statements 复用 `IsOpenCover`、`IsCompact` 与 `Opens` | 5.13.1 是 exact canonical recall；5.13.2 保留 Hausdorff source boundary；5.13.3 只保留原文的 `ℕ`-sequence bridge，删除无 consumer 且重复 `dense_iInter_of_isOpen` 的任意 countable-family alias；5.13.5 以 `Fin (p + 1)` 表示 tuple，并在交为空且 prescribed cover index 也为空时显式允许 empty branch；5.13.6 保留 locally compact Hausdorff ambient 与 compact `Z`；5.13.7 只要求 `Z` 内点对在 ambient 中可分，不加强整个 `X` 为 Hausdorff | 5.13.4 的 same-index shrinking 被 5.13.5 消费，5.13.6 的 compact-subset owner 被 5.13.7 消费；三个多条件输出 predicate 均有字段与整体 `_iff`，扫描未发现值得增加的新 owner | 七项严格语义对照完成；删除一项真实重复 API，其余保持 |
| 5.14.1–5.14.6 | 逐项对照 tags `08ZT`、`0A2P`、`0A2Q`、`08ZU`、`08ZV`、`0A2R`；limits、forgetful preservation、Tychonov 与 cofiltered-limit basis 优先复用 mathlib owner | 5.14.2 的全指标族表述以空 open 吸收原文的指标子集，数学内容等价；5.14.3 将 set-limit 与 preimage-basis 条件先变成 topology equality，再以 identity homeomorphism 比较 cones，并直接构造 `IsLimit c`；5.14.5 的 category hom universe 与 object universe 解耦；5.14.6 带标签 owner 精确保留 `[IsCofiltered J]` 且面向 categorical `limit F`，允许空索引的 mathlib `IsCofilteredOrEmpty`/`TopCat.limitCone` 定理只作更强 proof-engine companion | 5.14.2 被 5.24.4 直接 import，并与 5.23.12 的既定证明接口吻合；5.14.3 的 homeomorphism/cone-isomorphism 是显式 `IsLimit` 数据所需的 computation surface；5.14.6 补足 5.24.2 等后续公开 statement 统一面向 `limit F` 时所需的 transport bridge；扫描未发现第二套 projection-basis 或 cone-lift public owner | source/core、universe polymorphism 与 consumer 表面已修正；除此之外不新增 owner |
| 5.15.1–5.15.15 | 逐项对照 tags `005G`、`005H`、`005I`、`005J`、`09YD`、`053W`、`09YE`、`09YF`、`09YG`、`09YH`、`09YI`、`09YJ`、`0F2K`、`09YK`、`005K`；定义和 Boolean 闭包直接复用 `Topology.IsConstructible`/`IsLocallyConstructible` 及 mathlib closure API，open/closed embedding 条目复用 canonical pullback/image owners | `PrespectralSpace` 在此精确表示“quasi-compact opens form a basis”，未混入 quasi-separated/T₀ 条件；5.15.10 是 mathlib 尚缺且被后项真实消费的 constructible→retrocompact owner；5.15.13 与 5.15.15 将可去除的 ambient 假设放入无标签 sharper core，同时 labeled companion 保留原文 setup；5.15.14 修正为 labeled theorem 要求有限 constructible family 覆盖整个 `X`，只覆盖 `E` 的更强结论降为无标签 reusable core | 5.15.8→5.15.11、5.15.10→5.15.11/12、5.15.11/12→5.15.14 形成实际依赖层；5.18.8 的 closed-point trace 是其 Jacobson constructible-bijection 的 `MapsTo` 投影，非第二套一般 subtype owner；全仓扫描没有发现需再造 owner 的平行公开实现 | 十五项 source/core/consumer 严格对照完成；修复一处真实 label/generalization 漂移，其余保持 |
| 5.17.2 | closed/proper/separated 全部复用 `IsClosedMap`、`IsProperMap`、`IsSeparatedMap` | `IsClosedMap` 直接承担第 (1) 条；删除带未使用 continuity 参数、右侧定义性等同于 owner 的 `_iff` wrapper；`IsQuasiProperMap` 只承载真正不同的 compact-preimage 条件 | proper-to-quasi、closed bridge、pullback projection bridge 分开 | 删除真实重复实现，owner 与 source 边界合适 |
| 5.17.5 | 以 `IsProperMap` 为中心 clause | 四种教材表述保留为 `List.TFAE`，未再建四个 owner | 每个等价方向可消费 5.17.2 的原子 bridge | 层级合适 |
| 5.17.7 | 复用 `Continuous.isProperMap` 和 proper base-change API | source 结论直接陈述任意 pullback second projection closed | 不引入 `IsUniversallyClosedMap` wrapper | 层级合适 |
| 5.18.4 | 复用 `IsOpenCover.jacobsonSpace_iff` 与 `closedPoints` | closed-point union 用 `Subtype.val` 表达 cover member inclusion，不在 public surface 暴露 raw coercion | locality criterion 与 closed-point formula 分开 | 层级与表面均合适 |
| 5.18.5 | 复用 `IsLocallyClosed`、`IsConstructible`、`JacobsonSpace`；共同 support owner 为 `IsFiniteUnionOfLocallyClosed` | 用“locally on `X` 为 locally closed 之并”表达原文最弱第六种情形；constructible 与 locally constructible 只作 specialization，不反向替代 arbitrary union | pointwise characterization、finite/constructible/local bridges、local-neighborhood accessor、Jacobson 与 closed-point结论分开；恢复 Chap10 实际消费的两个 locally-constructible corollary | source owner 最弱且准确，常用 specialization 可直接消费 |
| 5.18.7–5.18.8 | finite-locally-closed correspondence复用 support owner，constructible correspondence复用 5.18.7 与 `Topology.IsConstructible` | trace 始终使用 `closedPoints X ↓∩ E`；open-retrocompact 与其 complement 分成两个 source clauses | 5.18.7 的八个本地闭包性实现已迁回 support owner；5.18.8 的 bijection、inclusion、maps-to 与两类 Boolean subfamily 分开 | 无平行闭包 API；005Y 旧 review 的两项语义缺口均已吸收 |
| 5.19.1 / 5.19.6 | 直接复用 `Specializes`、stability predicates、`SpecializingMap`、`GeneralizingMap` | 5.19.1 严格按原文三项编号，`Specializes` 是第 (1) 项 owner，closure theorem 是无标签 source characterization；5.19.6 保留 source continuous setup，同时指出 canonical image lemma 不需 continuity | 三项 Definition 标签落在 predicates；image lemmas 原子化并使用 lowerCamelCase method 名 | owner、编号和 mathlib 命名表面已修正 |
| 5.19.3–5.19.4 | 复用 closed-family union owner、`SpecializingMap`、`GeneralizingMap` | directed closed-family 正是原文括号内加强；map predicates 保持任意函数 generality，带标签 specs 保留连续 map 与显式 lifting quantifiers | directed bundled-closeds view、specialization/generalization 两个 `_iff` 分开 | source/core 边界已修正 |
| 5.19.10 | core 复用 `QuasiSober` generic-point API | 较强 core 只需 quasi-sober；带标签版本按原文保留 `[T0Space X] [QuasiSober X]` | closed/open 两个 source clauses 原子化，各有无标签 core | source 边界已修正 |
| 5.20.1 | immediate specialization 通过 `CovBy (Specialization X)` 对接 order API | primitive 仍是原文两条整数值条件；`T0Space` 与 `GradeOrder` 都是 derived；open restriction 与局部常值平移都是自然 transport 而非新增公理 | relation projections、`_iff`、沿 specialization 的弱单调与等值判别、open-embedding bridge、dimension-function pullback/homeomorphism、局部常值函数沿 specialization 的 constancy、加减 action 及 `_iff`、常数归一化、T₀ bridge、显式 grade construction 分开 | 高频 owner 的 elimination/local/transport/normalization API 已补齐 |
| 5.20.2–5.20.3 | 复用 `IsDimensionFunction.t0Space` 得到 sharper core，并复用 5.20.1 的局部常值 action | dimension function 可推出 T₀，原文 sober（QuasiSober ∧ T₀）只是 quasi-sober owner 的实例应用，带标签 recall 直接指向 quasi-sober owner；固定一个 dimension function 后，以“差局部常值”刻画所有其他 dimension functions | catenarity、codimension、locally-constant 各只有一个 quasi-sober owner（RL-0955 删除了只多 `[T0Space X]` 的 `_of_sober` 重复声明）；另有不新建 package 的 torsor-style `_iff` | generality、source fidelity 与长期复用层级已分开 |
| 5.21.3 / 5.21.5 | 复用 `IsNowhereDense.image_val` 与 `Topology.IsInducing.isNowhereDense_image` | source-facing bridges 保留 open-subspace inclusion 与 closed-embedding/continuity setup，canonical core 不被这些附加假设污染 | `hT : IsNowhereDense ...`、`hf : IsClosedEmbedding f` 分别位于首个显式参数，支持自然点记法 | source/core 边界与调用表面均已修正 |
| 5.22.4 | 复用 mathlib 的 finite nonempty disjoint clopen refinement | 非空 pieces 是更强 canonical core；带标签 theorem 只保留原文 finite/disjoint/clopen/refinement | source theorem 与 downstream-friendly nonempty recall 分开 | 结论强度与标签层级已修正 |
| 5.23.1 | 复用 `SpectralSpace` 与一般 `IsSpectralMap` | map owner 保持任意 topological spaces；带标签 `_iff` 固定 spectral source/target 并展开 continuity、compact-open preimage 条件 | space owner 与 map source spec 分开 | source/core 边界已修正 |
| 5.23.2 | 复用 constructible topology 与 spectral-space API | 先建立比 Hausdorff/total disconnected 更本质的 total separation；constructible 集合以 patch-clopen 得到内在刻画 | constructible→clopen projection、完整 `_iff`、`WithConstructibleTopology` canonical instance、显式 topology bridges 分开 | 高频 lemma owner 的 Boolean/topological surface 已补齐 |
| 5.23.9 | 复用 `ConnectedComponents`、5.22.5 与 `Profinite.of` | source 标签直接落在 `Profinite.of (ConnectedComponents X)`；existential homeomorphism 只作无标签 source-shaped companion | `ConnectedComponents.t2Space_of_spectralSpace` 让下游可直接形成 canonical bundled object | owner/characterization 与下游 typeclass surface均已修正 |
| 5.23.13 | 复用 Sierpiński product 与 `CompactOpens X` | 不再只存在量化某个 embedding；直接采用 compact-open membership map | continuity、`[simp]` apply、inducing、injective、embedding、spectrality、constructible-closed range 分开 | canonical map owner 与 computation surface 已显式化 |
| 5.24.1 | 复用 `TopCat` limits、`CompactOpens`、constructible topology | “稳定子集”图式不依赖 spectrality，先作为一般 data construction；紧致性另述 | map、ambient-value computation、identity/composition law、functor、两种 compactness theorem 分开 | API 合适，位置暂留 item |
| 5.24.2 | 复用 5.24.1 的 `stableSubsetDiagram` 和 mathlib compact-Hausdorff cofiltered-limit engine | `Nonempty (limit ...)` 正是 source 的纯存在性结论；不存在 canonical compatible family，因而不公开任意 chosen point | stable-subset 与 ambient 两个 source clauses 原子化；limit projections 已提供任意 witness 的计算 API | 层级合适，不应人为增加 choice datum |
| 5.24.5 | 复用 cofiltered `TopCat` cone/limit API | 对任意 limiting cone `C` 陈述，而非只绑定 chosen `limit F` | spectrality 与 projection spectrality 分开 | 泛化层级合适 |
| 5.24.7 | 复用 `CompactOpens`、`Opens.toTopCat`、`nhdsKer` | directed intersection 是独立 Prop owner；五种 presentation 用 `List.TFAE` | `_iff`、membership、cofiltered bridge、compact-open-to-opens `[simp]`、stage projection computation、diagram、cone、显式 lift、`IsLimit`、spectrality、source universal property、neighborhood-stage theorem 分开 | data owner 与 source presentation 均已完成 |
| 5.24.8 | 复用 5.24.7 的 presentation 和 spectral-limit API | 直接建模 `nhdsKer E \ E`，没有另造“specializing-points space” carrier | inclusion/projection ambient-value computation、functor、cone、显式 lift、`IsLimit`、stage spectrality、transition spectrality、source universal property 分开 | data owner 与 source presentation 均已完成 |
| 5.26.8 | 直接复用 `StoneCech X` 与 `Profinite.of` | 删除无信息的本地 `StoneCech.profinite` alias | canonical instance 加直接 owner recall | 层级合适 |
| 5.26.9 | 比较映射复用 `CompHaus.lift` | inverse function 使用反向 canonical lift，不从 `IsHomeomorph`/存在性证明中选择 | left/right inverse、显式 `Homeomorph`、`[simp]` apply、over-base equality分开；带标签 source 结论精确为 `Nonempty (Y ≃ₜ Z)`，over-base existential 是无标签强 companion | 非 Prop comparison data、计算 API 与 source 强度均已修正 |
| 5.27.1 | 两个 source hypotheses 分别由 `PrespectralSpace` 与 `QuasiSeparatedSpace` owning；局部准紧、retrocompact 与 compact-intersection facts 复用 canonical API | 不再把 source 的第二个假设误编号为第三个结论；一般 prespectral finite-refinement theorem保留为无标签 core，带标签 companion 同时保留两类假设并陈述 compact pairwise overlaps | 原文有数学内容的三项结论连续编号；“add more here” 不制造空声明 | source premise/conclusion 边界与更一般 core 已分层 |
| Remark 5.26.10 | cardinal core 复用 dense-range bound | general minimal-surjective core 与原文 compact Hausdorff Stonean cover、无限 cardinal setup 分层 | source theorem 保留 bundled `CompHaus`/`Stonean` 与 `ℵ₀ ≤ κ` | source 边界已修正 |
| 5.28.1 | decomposition data 复用 `Setoid.Partitions` 与其 refinement order | 只增加 parts 的 `IsLocallyClosed` proof，不复制 partition carrier；底层 `⊥ : Setoid.Partitions X` 的 helper 不再冒充 singleton owner 的公开 API | `toSet`、ext、membership accessor、partition theorem、order bridge、singleton data 与正确的 `[simp]` membership theorem 分开 | 层级合适，singleton abstraction leak 已修正 |
| 5.28.2 | goodness 是 `LocallyClosedPartition` 上的 frontier predicate | 保留“相交非空蕴含包含闭包”的 source 方向 | projection 与整体 `_iff` 分开 | 层级合适 |
| 5.28.3 | source owner 允许冗余 empty strata；删去空 strata 后再复用 `IndexedPartition`，unindexed view 回到 5.28.1 | 移除原先错误加强的逐 stratum 非空字段；closure 条件仍保持 source 的单向 `closure strata[j] ⊆ ⋃ i ≤ j, strata[i]` | 四字段 spec、`NonemptyStratumIndex`/`nonemptyStrata`、reduced indexed/unindexed views、唯一索引、membership iff/constructor 与 index-order bridge 分开 | source generality 与 canonical nonempty-partition 层已解耦 |
| 5.28.5 | closed initial family不与 stratification carrier 混为一体 | local finiteness只出现在需要它的双向 bridge | 三字段整体 `_iff` 与 frontier data 分开 | statement 层级合适 |
| 5.28.8 | 输入复用 `Setoid.Partitions`，输出复用 `LocallyClosedPartition` 与 5.28.2 的 `IsGood` | 不把 source 输入错误加强为 locally closed partition；finite/refines/good 抽成普通 Prop relation `IsFiniteGoodRefinement` | 三字段 projection 与整体 `_iff` 分开，主 theorem 只保留一个数学上有意义的 existential | 层级合适 |
| 5.30.2 | self-map 使用 Pi topology，automorphism carrier 复用 `Equiv.Perm` | compact-open topology 作为 induced topology，而非另造 automorphism group | topology abbrev、evaluation/composition/inversion/group laws分开；public induced-map surface 使用最小 type ascription | 建模与 coercion surface 合适 |
| 5.30.3–5.30.12 | group objects 使用 `Grp TopCat`，交换拓扑环使用 `TopCommRingCat`，拓扑模使用 `TopModuleCat` | 只在 mathlib 缺少的 `Grp TopCat ⟶ GrpCat` concrete/forgetful bridge 和 limit/colimit instances 上补项目声明；已有 module instances 保持 recall | 独立 limit/colimit/preservation clauses 分开，不建立平行的 TopologicalGroup/TopologicalRing wrapper category | 本轮精读未发现应继续抽象或迁移的 owner |

### 关于公开 method 表面

对 namespace theorem，抽象层级正确还不够：作为 namespace 接收者的数学事实或对象应位于
首个可用的显式参数，使 `h.foo ...` / `e.foo ...` 真正成立。本轮统一了 separated pullback、
constructible subtype image、nowhere-dense transport 和 catenarity transport 的参数顺序；
homeomorphism 不变量则进入 `Homeomorph` namespace。只做参数顺序或 namespace 修正，不增删
任何 source 假设，也没有为点记法另建 alias。

### 关于 non-Prop 数据

以下数据都显式给出了 carrier/map，而不是用整项 `sorry`、`Exists` 或 public
`Classical.choice` 隐藏：

- 5.8.15 的 irreducible-components `OrderIso`；
- 5.11.4 的 `IrreducibleCloseds.restrict`，其 carrier 是 subtype inclusion 下的显式 preimage；
- 5.8.16 的 soberification topology、functorial map、opens `OrderIso`、canonical lifts 和
  `SeparationQuotient` range homeomorphism；
- 5.14.3 的 `IsLimit`、identity homeomorphism 和 cone isomorphism；
- 5.24.1 的 stable-subset transition map 和 diagram；
- 5.23.13 的 compact-open membership `ContinuousMap`；
- 5.24.7 的 compact-open diagram、cone、chosen-stage-independent lift 和 `IsLimit`；
- 5.24.8 的 stage-difference functor、cone、chosen-stage-independent lift 和 `IsLimit`；
- 5.26.9 的 canonical comparison `Homeomorph`，其正反函数分别是两个 `CompHaus.lift`。

`#print axioms` 已覆盖 `IrreducibleCloseds.restrict`、5.24.7/5.24.8 的 lift value、lift、
`IsLimit` 和 5.26.9 的 `Homeomorph`。`restrict` 只依赖 `propext`、`Classical.choice` 和
`Quot.sound`，没有 `sorryAx`。其余这些 declaration 整体会因 continuity、functor law、naturality、
membership、inverse law 等 Prop proof fields 出现 `sorryAx`；但 carrier、ambient value、
forward map、inverse map 与 lift function 都是显式 term，没有 whole-data `sorry`。

## 全章剩余逐项队列

下面不是“迁移清单”，而是下一轮应逐 item 精读的 abstraction-risk 队列。

### P1：statement 粒度和 presentation 风险

当前没有已知的 P1 compile blocker。5.24.4、5.24.6 已改为消费 5.23.2、5.24.5
现有 API 的 statement-only declarations，均通过轻量检查。

### P2：已基本 canonical，仍需逐 item 做语义对照

5.3–5.7、5.12、5.14–5.16、5.21–5.23、5.25–5.27、5.29–5.30 的多数条目已经是
canonical recall、薄 bridge 或直接 source theorem。后续检查重点不是继续抽象，而是逐条确认：

- recall 的 assumptions、方向和 source clause 完全一致；
- source 使用“quasi-compact”时没有误加 Hausdorff；
- `CompactSpace`、`IsSpectralMap`、`IsSeparatedMap`、`Profinite`、`TopCat` 等 canonical
  模型没有被局部 wrapper 稀释；
- 多 clause item 的 docstring suffix 连续，且没有把三个以上独立结论塞进一个 conjunction；
- examples 仍是 specialization，不反向成为一般 API owner。

## 验收状态

- 通用拓扑基础设施现归属 `ReasLib.Topology`；Chap05 的 source files 只向前 import 窄 ReasLib leaf，ReasLib 不反向依赖 Chap05。
- 上表本轮精读 item 已重新落在各自 Chap05 文件，并完成单文件轻量检查。
- `LocallyNoetherianSpace`、`IsQuasiProperMap`、`IsCompactOpenDirectedIntersection` 的
  Prop owner/spec 中没有 non-Prop payload。
- 8 个 deprecated `Mathlib.Tactic.Recall` / `Mathlib.Tactic.StacksAttribute` import 已改用
  `StacksCheckRecall`，对应文件此前均单文件通过。
- 静态检查未发现 `axiom`、`:= by sorry`、`Nonempty (IsLimit ...)`、公开前导下划线
  hypothesis 或 whole-data `def := sorry`。
- 聚合轻量检查 `lake lean stacks_project/Chap05.lean` 在本轮最新的 owner、source
  specialization、label 和 5.27.1 重构后再次通过。期间发现的唯一聚合错误是 5.6.4 与
  5.21.6 的重复 owner；后者现已直接 import 并复用前者。
- 独立消费端 `#check` 已验证本轮 `Homeomorph`、`CatenarySpace`、`IsSeparatedMap`、
  `IsConstructible`、`IsNowhereDense` 与 `IsClosedEmbedding` declarations 均可用自然点记法
  调用，且 5.15.5/5.15.9 的 `Opens`/`Closeds` owner 可由 constructible subset 的类型推断。
- 另一个独立消费端 `#check` 已验证 `x ∈ Z` 可直接产生
  `toIrreducibleCloseds x ≤ Z`，point-closure self-membership 与
  inclusion/specialization `_iff` 的两个方向均可直接消费；canonical data 的安全求值规则已
  注册为 `[simp]`。
- 本轮独立消费检查还覆盖了 dimension-function 的 method-style 单调/等值接口、
  singleton partition 与 stratification view 的有效 `[simp]` 规则、5.24 的显式 ambient-value
  computation，以及 finite/Noetherian irreducible-component neighbourhood 的自然调用表面。
- 实际 consumer 迁移后，`Definition_5_10_1.lean`、`Definition_5_10_5.lean`、
  `Definition_5_11_4.lean`、`Lemma_10_105_2.lean`、`Definition_10_105_3.lean`、
  `Lemma_10_105_4.lean`、`Lemma_10_105_5.lean`、`Lemma_10_105_7.lean` 和
  `Lemma_10_105_8.lean` 均通过单文件轻量检查。
- `Lemma_10_105_6.lean` 中因 universal-catenarity 原先 universe 绑定而出现的
  instance failure 已消失；该文件尚有与本轮 owner 迁移无关的既有局部化/ideal-order
  elaboration 错误，不应用弱化 Chap05 statement 的方式规避。

## 本次下游 API 补强（2026-07-29）

这一轮不再为 source item 增加平行 wrapper；Chap05 保留带 `@[stacks]` 的窄
`#check` surface，而可复用 owner 都位于 `ReasLib.Topology`。下游应按所需的最小
数学概念 import leaf，而不是 import `Chap05` 或依赖某个编号文件。

| 下游需求 | 直接 import | 关键 owner / computation API |
| --- | --- | --- |
| 对任意有限 tuple 控制 shrinking | `ReasLib.Topology.Shrinking.Controlled` | `TopologicalSpace.IsTuplewiseOpenCover`；prescribed/relative shrinking 都通过它给出 `subset` 与 `closure_inter_subset` |
| 有限 index 的 tuplewise refinement | `ReasLib.Topology.Shrinking.Tuplewise` | `IsCompact.exists_finite_tuplewise_shrinking_refinement` 的输出固定为 `Fin n`，无需下游补 `Fintype` 或 `letI` |
| locally closed family 的全局或局部并 | `ReasLib.Topology.LocallyClosed.Union.Basic` 或 `.Finite` | `IsUnionOfLocallyClosed`、逐点 iff、`union`/`inter`/`iUnion`/`sUnion`/continuous `preimage` 与 local bridge；`LocalUnion` 不再为有限并引入不必要依赖 |
| Jacobson closed-point trace 的双向搬运 | `ReasLib.Topology.Jacobson.ClosedPoints` / `.Constructible` | `finiteUnionTraceEquiv h`、`constructibleTraceEquiv h` 及其 apply/membership API；`h` 显式传入，故非 Prop equivalence data 不依赖 statement proof debt |
| stable-subset 图式与其 ambient comparison | `ReasLib.Topology.Category.TopCat.StableSubset` | diagram object/map 与 inclusion app 的 `[simp]` computation，以及 `stableSubsetDiagramInclusion_naturality` |
| 从 type cone 与 basis 识别 TopCat limit | `ReasLib.Topology.Category.TopCat.Limits.Recognition` | `TopCat.Cone.isLimit_of_forgetIsLimit_of_preimageBasis`、identity homeomorphism、cone isomorphism 和 vertex-map computation |
| 任意 limiting cone 的 compactness | `ReasLib.Topology.Category.TopCat.Limits.Compact` | `TopCat.IsLimit.compactSpace_of_compactSpace_t2Space`；它是 theorem 而非误导性的全局 instance，且不要求 `IsCofiltered` |
| minimal Stonean covers 的 canonical comparison | `ReasLib.Topology.Category.Stonean.Minimal` | `MinimalStoneanCover.stoneanIso`、`stoneanIso_hom`、`stoneanIso_hom_fac`；`iso` 是其 `CompHaus` image companion |
| finite stratification refinement | `ReasLib.Topology.Stratification.Refinement` | `LocallyClosedPartition.IsFiniteGoodRefinement` 及 universe-polymorphic refinement/subordinate-cover theorems |
| compact totally disconnected group 的 finite-limit presentation | `ReasLib.Topology.Category.ProfiniteGrp.Recognition` | `CofilteredFiniteLimitPresentation.ofCompactTotallyDisconnected` |

这次重新检查的设计约束如下：

- `ReasLib` 没有 `import stacks_project...`；Chap05 source 文件只依赖 ReasLib leaf。
- 不以 source wording 复制 owner。比如 compact Hausdorff limit cone 的紧致性是一般
  limiting-cone theorem，cofilteredness 只保留在 open/compact-open descent；stable subset 是
  一般 TopCat data construction，构造性条件仅在真正需要时才
  位于相应的 constructible leaf。
- 5.18.4 的 locality criterion 直接使用 Mathlib 的
  `TopologicalSpace.IsOpenCover.jacobsonSpace_iff`；不为已存在的 canonical theorem 建
  ReasLib alias。
- 不为可自动推断的有限 index 或拓扑群结构制造局部 `letI`。当输出本质上是有限族时，API
  直接使用 `Fin n`；当一个结论依赖特定 diagram 时，保持为 theorem 而不是污染 typeclass
  search 的 instance。
- 所有新 non-Prop owner 都有显式的 carrier/map；在 trace equivalence factory 上以
  `#print axioms` 确认只依赖 `propext`、`Classical.choice`、`Quot.sound`，不依赖
  `sorryAx`。
- `MinimalStoneanCover.lift` 与 `stableSubsetDiagramMap` 的 `#print axioms` 同样没有
  `sorryAx`。`stoneanIso` 与 type-cone comparison homeomorphism 的整体项会因连续性和
  cone-compatibility proof fields 暂含 `sorryAx`，但其 forward/inverse function 都是上述
  显式 map；这属于 statement-stage proof debt，而非 choice-hidden 的非 Prop 数据。
- source-facing 文件继续只做标签化检查，不把 textbook 编号、过长名称或原文叙述固化为
  通用库的 public owner。
