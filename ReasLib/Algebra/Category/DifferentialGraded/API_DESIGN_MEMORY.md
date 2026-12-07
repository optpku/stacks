# Chap22 ReasLib API design memory: differential graded categorical owners

本文档审核 [Chap22 master index](../../../../stacks_project/Chap22/API_DESIGN_MEMORY.md) 中属于
`ReasLib.Algebra.Category.DifferentialGraded` 和
`ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded` 的 28 个直接叶子。
它是 API 记忆文件，不是 Lean aggregation module。Chap22 可以通过上层 ReasLib 模块到达
这些 owner，但 `ReasLib` 不得反向依赖 `stacks_project.Chap22`。

## Review vocabulary

每一行给出一个主 action 和一个复用等级。等级是 API 判断，不是 proof 完成度：

- `reuse_existing`: 已有数学 owner 的接口已正确，消费者直接复用，不再复制 wrapper。
- `promote`: 该 owner 和命名 API 具有跨章节数学复用价值，应作为稳定共享入口持续维护。
- `keep_source`: 保留原文/Stacks 语境的薄 bridge；核心数据和定理由更一般 owner 提供。
- `keep_item_local`: 一次性 proof/model staging，不能成为下游的基础入口。
- `remove`: 重复、空洞或迁移后无消费者的 wrapper；不应继续新增。

复用等级含义：**A** 可直接作为长期公共 API，**B** 可复用但需要明确的 bridge/spec 边界，
**C** 主要是 source facade 或具体 model，**D** 不应成为下游入口。

参数 shorthand：

- `DG(R,A,C)` 表示底环 `R`、对象类型 `A` 和独立的 homogeneous-hom universe `C`，
  由 `[CommRing R]` 和 `[DifferentialGradedCategory R A]` 推出。
- `Cone(R,A)` 还包括 `[HasShift (Comp R A) ℤ]`；进入 `K R A` 的叶子再需要
  `CommShift`、零对象、shift-additivity 或 `Pretriangulated` 实例，按声明实际需要添加。
- `Site(C,J,O)` 表示 `[Category C]`、`GrothendieckTopology C`、
  `J.HasSheafCompose ...` 和 `O : Sheaf J CommRingCat`；section/module carriers 使用
  `max u v`，不应人为再引入 site-specific universe。

## Direct leaves: enrichment, closed and homotopy layers

| Import leaf | 数学 owner / 代表 API | Action | Grade | 参数、实例、宇宙判断；下游入口与禁止重建 |
|---|---|---|---|---|
| `DifferentialGraded` | DG enrichment owner；`DifferentialGradedCategory`、`castHom`、`X ⟶[n] Y`、`d_comp_*` | reuse_existing | A | `R`、object universe 和 hom universe 独立；`R` 是 class 的 `outParam`，保持 typeclass 推断。下游从 `DifferentialGradedCategory`/`castHom` 进入，禁止另定义 graded hom、differential 或 sign arithmetic。 |
| `DifferentialGraded.Closed` | closed degree-zero owner；`Comp`、`CompHom`、`CompHom.id/comp`、`compCategory`、`compPreadditive`、`compLinear`、`Comp.forgetToDegreeZero` | reuse_existing | A | `D : DifferentialGradedCategory R C` 是唯一 ambient instance；`Comp` 的对象数据显式而 category/preadditive/linear 实例自动推出。下游不要把闭性拆成额外参数，也不要手写 `Comp` category laws。 |
| `DifferentialGraded.Homotopy` | homotopy quotient owner；`K`、`Homotopic`、`HomotopyClass`、`Comp.inKFunctor`、`homotopyEquivalences` | reuse_existing | A | quotient 的 setoid、加法和 category instance 由 owner 提供；只传 morphism/property，不选择 quotient representative。禁止 Chap22 重建 `K`、`kComp` 或 `Classical.choice` representative。 |
| `DifferentialGraded.Functor` | DG functor owner；`DgFunctor`、`DgFunctor.mapLinear` | reuse_existing | A | source/target object universes 可不同，hom universe 由两个 DG instances 共用；map、linearity、differential law 是 bundled fields。下游用 `DgFunctor`，不要传一组散落 compatibility proofs。 |
| `DifferentialGraded.Functor.Homotopy` | induced closed/homotopy functors；`DgFunctor.mapComp`、`DgFunctor.mapK`、`mapComp_*`、`mapK_*` | reuse_existing | A | `mapComp`/`mapK` 是唯一 quotient bridge，additive/linear instances 自动注册。禁止按对象重新构造 functor 或手动证明 map-id/map-comp。 |
| `DifferentialGraded.Functor.Triangulated` | cone-relative triangulated bridge；`MapsCones`、`IsTriangulatedFor`、`mapK_isTriangulated`、`mapK_isTriangulated_of_coneSystems` | promote | B | 需要两边 shift/zero/pretriangulated 环境，但这些是 ambient instances；调用者只提供 cone-system predicate，不展开 Mathlib 的 `@Functor.IsTriangulated` 参数。禁止复制 `inferInstance` pin 或重建 distinguished set。 |
| `DifferentialGraded.Representable` | enriched representable module/functor；`representableModule`、`representableMap`、`representableFunctor` | promote | A | `x : C` 是真正的 base object，endomorphism DGA 和 module action 从 `x` 推导；不要把 action、differential 作为强制参数。下游从 `representableFunctor x` 进入。 |
| `DifferentialGraded.Representable.Derived` | generic derived enriched representable owner；`sourceFunctor`、`HasDerivedFunctor`、`derivedFunctor`、`derivedUnit`、`derivedForgetIso` | promote | B | 任意 localization `L`、morphism property `S` 和目标 category `E` 是数学输入；`IsLocalization`/definedness 走 instances。优先使用 `HasUnderlyingDerivedFunctor` 自动桥接，不在 Chap22 同时手工建立两套 definedness instance。 |

## Direct leaves: admissible cones and triangulation

这些叶子中的 `CompBoundaryAssignment` 与 `AdmissibleCones` 是可观察的非 canonical data，不能
用 `Nonempty` 或公共 `Classical.choice` 隐藏。存在 canonical enriched shift 时，普通下游应优先
用 `AdmissibleBoundary.assignment`/`ConeSystem`；只有研究另一套 cone system 时才显式传递 assignment。

| Import leaf | 数学 owner / 代表 API | Action | Grade | 参数、实例、宇宙判断；下游入口与禁止重建 |
|---|---|---|---|---|
| `DifferentialGraded.Admissible.HomotopyExact` | split-short-complex exactness；`comp_eq_zero`、`homotopic_comp_zero` | promote | B | `S : ShortComplex (Comp R A)` 和 graded splitting 是显式数学输入；不要把 splitting 变成全局 instance。下游直接用 `CategoryTheory.ShortComplex.GradedSplitting.homotopic_comp_zero`，禁止重复展开 boundary witness。 |
| `DifferentialGraded.Admissible.Strictification` | admissible mono/epi square strictification；`IsAdmissibleMono.exists_homotopic_rightMap`、`IsAdmissibleEpi.exists_homotopic_leftMap` 及 `*_inK` bridge | promote | B | `IsAdmissibleMono/Epi` 是 proposition，map 本身显式；`Comp`/`K` 实例自动推出。不要在每个 square 中局部选择同一 admissible factorization 或 homotopy representative。 |
| `DifferentialGraded.AdmissibleCone` | boundary/cone data owner；`CompBoundaryAssignment`、`AdmissibleCone`、`AdmissibleCones`、`AdmissibleBoundary.assignment`、`ConeSystem` | promote | B | `boundary` 与 cone object/map 是 Type 中的真实数据，homotopy independence 是 Prop field；`HasShift`/`ShiftCompatibility` 只在 canonical assignment 层推断。下游禁止用匿名 structure、`Nonempty` 或 `letI` 重建 cone system。 |
| `DifferentialGraded.AdmissibleCone.Comparison` | comparison of cone presentations；`exists_rotateRotateIso`、`exists_triangleIso_toShortComplex`、`exists_triangleIso_fromFactorization` | promote | B | 这些是存在性 bridge，保留 `∃` 的 source-faithful 语义，不把任意 iso choice 升格为 canonical def。调用 named theorem，禁止 `Classical.choice` 暴露比较对象。 |
| `DifferentialGraded.AdmissibleCone.Contractible` | identity-cone contractibility；`id_homotopic_zero`、`exists_contractingHomotopy` | promote | B | 仅需 `HasShift (Comp R A) ℤ` 和 explicit admissible cone；contracting homotopy 是 theorem witness，不是 instance。不要在章节中再定义 contractible triangle。 |
| `DifferentialGraded.AdmissibleCone.Factorization` | admissible mono factorization；`exists_admissibleMonoFactorization`（单 cone 与 cone family 版本） | promote | B | `HasBinaryBiproducts (Comp R A)` 是必要环境，factorization 的 chosen maps 保持 existential；下游使用 theorem/spec，不构造局部 biproduct instance。 |
| `DifferentialGraded.AdmissibleCone.Functoriality` | homotopic-map cone transport；`exists_map_of_homotopic`、`exists_homInK_of_homotopic` | promote | B | `Comp` 层 map 与 `K` 层 map 分开，`CommShift` 仅在后者需要；不要把 homotopy equality 强化为 definitional equality 或 local natural transformation。 |
| `DifferentialGraded.AdmissibleCone.Octahedron` | cone octahedron data/production；`ConeOctahedron`、`nonemptyOctahedron`、`ConeOctahedronInK`、`nonemptyConeOctahedronInK` | promote | B | octahedron 是可观察结构，存在性 theorem 不应选择一个 global witness；需要 zero object、shift additivity 和 `CommShift` 的环境由 typeclass 提供。下游直接消费 `nonempty*` 或显式 `ConeOctahedron`。 |
| `DifferentialGraded.AdmissibleCone.Pretriangulated` | cone-generated pretriangulation；`distinguishedTrianglesInK`、`pretriangulated`、`TrianglesDistinguished`、`Presents` | promote | B | distinguished set 是 `Set (Triangle (K R A))` 的 concrete data；`Pretriangulated` 结构显式传递但不应在调用处拆字段。用 `C.pretriangulated`/`C.Presents`，禁止重建 rotation/cocone axioms。 |
| `DifferentialGraded.AdmissibleCone.Replacement` | finite-row admissible replacement；`exists_withRetracts`、`exists_admissibleMono` | promote | B | `ComposableArrows` 长度 `n` 是显式数学参数，replacement/ retract 为 existential data；不要把一个 chosen replacement 存成公共 instance。 |
| `DifferentialGraded.AdmissibleCone.Triangle` | triangle bridge from splitting/cone；`associatedTriangleInK`、`associatedTriangleIso`、`AdmissibleBoundary.triangleInK`、`AdmissibleCone.triangleInK`、`homInK` | promote | B | `Comp.inKFunctor` 和 `commShiftIso` 是 canonical bridge；只传 square proofs 和三张 map，禁止在 source 文件手写 triangle components 或 shift transport。 |
| `DifferentialGraded.AdmissibleCone.Triangulated` | triangulation criterion；`isTriangulated`、`isTriangulatedInK` | promote | B | 依赖 `Pretriangulated`、zero object、shift additivity；这些应由 named instances 推出。下游使用 theorem，不另注册一个竞争的 `IsTriangulated` instance。 |
| `DifferentialGraded.DirectSum` | DG closed-category biproduct bridge；`binaryBiproductDataOfTotal` | promote | B | 只把 `BinaryBicone` 与 total identity 转为 Mathlib `BinaryBiproductData`；biproduct carrier/maps 是输入，bilimit proof 是 Prop。不要在 Chap22 重写 componentwise biproduct。 |

## Direct leaves: ringed-site tensor and derived layers

所有下列 modulecat 叶子都采用 `Site(C,J,O)`。`max u v` 是 section/module carrier 的自然
宇宙；`O`、`J.HasSheafCompose` 和 module/category instances 应保持隐式。`K` 是显式的
complex datum，不能用一个未命名的 `let` 或 `Classical.choice` 代替。

| Import leaf | 数学 owner / 代表 API | Action | Grade | 参数、实例、宇宙判断；下游入口与禁止重建 |
|---|---|---|---|---|
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject` | sectionwise tensor/sheafification owner；`Complex`、`endDGA`、`Modules`、`tensorFunctor`、`objRegularIso`、`preservesCoproducts` | promote | B | section carrier 在 `max u v`，site/object universe 与 coefficient universe 不应混为一个参数。直接使用 `tensorFunctor K`、`tensorFunctor_obj/map`；禁止在 Chap22 重新组装 section action、presheaf differential 或 sheafification。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Adjunction` | derived tensor-representable adjunction；`representableFunctor`、`representableUnit`、`adjunction`、`homEquiv` | promote | B | derived localization/quasi-isomorphism 由 canonical `derivedQ`/`quasiIso` 和 instances 提供；`adjunction K` 是唯一入口。不要局部重建 derived unit/counit 或手工传 `IsLeftAdjoint`。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.FullyFaithful` | compact/self-Ext criterion；`FullyFaithful.regularShifts`、`fullyFaithful` | promote | B | `h_compact` 与 `h_ext` 是 proposition hypotheses，regular generator 是 canonical object；不要选择 generator 或复制 adjunction 的 `FullyFaithful` proof。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Functor` | total left-derived tensor owner；`tensorSourceFunctor`、`HasTensorFunctor`、`tensorFunctor`、`tensorCounit`、`tensorComputesAt`、`tensorCounitAppIso`、`tensorModelIso` | promote | B | `HasTensorFunctor`/`IsLeftDerivedFunctor`/`CommShift`/`IsTriangulated` 由 named instances 搜索；property-P module 是显式输入，证明是 Prop。下游优先 `tensorFunctor` 和 `tensorModelIso`，禁止 `letI` 重建 derived localization。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Hom.Cohomology` | cohomology comparison facade；`sourceFunctor`、`targetFunctor`、`comparison`、`cohomologyMap`、`sourceLinearEquiv`、`targetLinearEquiv` | keep_source | C | 该层绑定 ringed-site `RHom` 与一个具体 Stacks comparison；cohomology functor/abstract comparison 的 owner 在 `Derived.Hom` 和 generic RHom。下游只需此标签化桥时导入它，禁止把 `source/target` aliases 当成新的 derived Hom model。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Hom.Model` | property-P/K-injective explicit computation；`source`、`target`、`targetModelIso`、`cochainMap`、`comparison`、`cohomologyMap` | keep_item_local | C | `I : KInjectiveResolution ...`、`hM`、`hN` 和 resolution comparison map 是 proof/model data，不应成为长期 theorem 的强制参数。优先调用 abstract `Derived.Hom.comparison`；只有需要展开计算时才在 item/model 层使用此叶子，禁止 `Classical.choice` 选 resolution。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Triangulated` | tensor homotopy/shift/triangulated owner；`TargetHomotopy`、`shiftIso`、`homotopyFunctor`、`homotopyShiftIso`、`homotopyCommShiftIso`、`homotopyFunctor_isTriangulated` | promote | B | shift integer 是显式数学参数，`CommShift` 与 triangulated instances 自动生成。下游使用 `homotopyFunctor K` 及 named iso，禁止重复定义 `Cocycle` shift maps 或局部 shift notation。 |

## Immediate transitive category leaves

这些模块不在 28 个主清单条目中，但被主叶子以 `public import` 直接带入，不能当作不存在；它们
应保持稳定 owner，并在主叶子中通过 canonical API 消费。更深层的 Mathlib/其他 ReasLib
imports 不在本表重复展开。

| Transitive leaf | 数学 owner / 代表 API | Action | Grade | 参数、实例、宇宙判断；下游入口与禁止重建 |
|---|---|---|---|---|
| `DifferentialGraded.Admissible` | admissible predicates；`Comp.IsAdmissibleMono`、`Comp.IsAdmissibleEpi`、`GradedSplitting`、`IsAdmissibleShortExact` | reuse_existing | A | mono/epi/short-exact 是 Prop/MorphismProperty，不携带 chosen factorization；使用 `admissibleMonomorphisms`/`admissibleEpimorphisms`，不要在 theorem 中强制传同一 proof。 |
| `DifferentialGraded.DegreeZero` | all degree-zero category；`DegreeZero`、`degreeZeroPreadditive`、`degreeZeroLinear` | reuse_existing | A | `D` 是唯一 DG instance，degree `0` 不应再参数化；下游通过 `Comp.forgetToDegreeZero` 做闭子类到普通类的 bridge。 |
| `DifferentialGraded.Endomorphism` | homogeneous Hom complex and endomorphism DGA；`homComponent`、`homComplex`、`endomorphismDGA` | reuse_existing | A | object universe `v` 与 hom/module universe `w` 独立；`endomorphismDGA x` 从 `x` 和 `D` 推导，禁止手工复制 multiplication/differential。 |
| `DifferentialGraded.Functor.HomComplex.DerivedMap` | derived Hom-complex map owner；`HomComplex.derived`、`derivedMap`、`derivedMapPostcomp`、`*_cohomology` | promote | B | 目标 derived category 与 `HasDerivedCategory` 是 ambient input；map/functoriality bundled，勿在 model 文件中重建 `Q.map` 和 postcomposition comparison。 |
| `DifferentialGraded.Homotopy.Preadditive` | homotopy category additive/linear structure；`kPreadditive`、`kLinear`、`Comp.inKFunctor_additive/linear` | reuse_existing | A | 由 quotient module instances 自动推出；禁止 local `Preadditive`/`Linear` pins。 |
| `DifferentialGraded.Representable.Functor` | graded representable DG functor；`representableGradedMap`、`representableDgFunctor`、`representableDgFunctor_mapK_*` | reuse_existing | A | `x` 是唯一显式 base object，graded degree `j` 是数学参数；不要把 `representableModule` 与 functor action 再包一层。 |
| `DifferentialGraded.Shift` | enriched shift compatibility；`ShiftCompatibility`、`toShiftLinear`、`cycleToShift` | promote | B | `ShiftCompatibility` 是 coherent class，`homEquiv`/differential/composition laws 是真实 fields；只有 canonical shift instance 才可由 inference 提供，非 canonical shift 必须显式传递。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Adjunction` | underived tensor-Hom adjunction；`curry`、`uncurry`、`homEquiv`、`homComplexIso`、`adjunction`、`homotopyAdjunction` | promote | B | `K`、`M` 是显式对象，sheaf/site instances ambient；优先使用 bundled adjunction/equivalence，禁止重做 sectionwise balanced pairing。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Hom` | abstract derived tensor-Hom comparison；`Source.functor`、`Target.functor`、`PropertyP.comparison`、`comparison`、`comparisonApp` | reuse_existing | A | 这是 cohomology/model 叶子的真正 abstract owner；derived objects 和 localization instances 自动推断。下游先用 `Derived.Hom.comparison`，不要直接依赖 chosen resolution。 |
| `ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.SelfExt` | regular self-Ext criterion；`regularShiftMap`、`regularSelfExt_comm`、`regularShiftMap_bijective_iff` | promote | B | self-Ext hypotheses 是 proposition，regular shifts 是 canonical family；不要在 fully-faithful proof 中另选 generator 或枚举 shifts。 |

## Declaration-level negative audit

- `DifferentialGraded` 中的 `zero_add_zero_succ_eq`、`negOne_*` 等整数等式是内部
  transport glue，不是长期数学入口；新代码不应继续依赖它们的名字，必要时保留为
  `keep_item_local` 级实现事实，稳定入口应是 `d_comp`、`castHom` 和 `simp`。
- cone 叶子中的 `shortComplex`、`splitting`、`*_obj`、`*_mor` 计算定理是 fine-grained
  bridge，可以保留在 owner；不要把它们再包装成 chapter-numbered aliases。一次性
  `exists_*` witness 的消费应停留在 theorem proof，不得用公共 `def := Classical.choice`。
- `TensorWithObject.Derived.Hom.Model` 的 `targetModelIso_hom/inv` 与 resolution-map
  naturality 是 model glue；它们不应取代 abstract `Derived.Hom.comparison`。当没有下游
  显式 model consumer 时，重复的 `source/target` aliases 应按 `remove` 处理，而不是继续
  扩大公开 API。
- 所选 28 个主叶子中没有 `local instance`、`local notation`、`letI` 或 `axiom`。两处
  `inferInstance`（`Closed` 的 canonical hom-group alias，以及 triangulated predicate
  内部的 instance argument）是 owner 内部实现，不应被下游复制成局部 pin。
- 结构数据（cone、octahedron、resolution、map、iso）必须在 `Type` 中显式；闭性、
  admissibility、definedness、compactness、self-Ext 和 naturality 等消费者性质保持
  `Prop`/typeclass。不要以 `Nonempty`、空 structure 或 dummy instance 隐藏 concrete data。

## Global reuse rules

1. Chap22 下游优先沿本表的 owner 入口导入：`DifferentialGradedCategory`、`Comp`、`K`、
   `DgFunctor.mapComp/mapK`、`AdmissibleBoundary.assignment`、`tensorFunctor`、
   `Derived.Hom.comparison`。不要按教材章节重新搭建同一对象。
2. `R`、`Category`、`Module`、`HasShift`、`CommShift`、`Preadditive`、`Linear`、zero
   object 和 triangulated facts 只在 coherent ambient 情况下走 typeclass；不可在证明中
   写 `letI := inferInstance`、重复 `let` carrier 或 local notation。
3. 非 canonical assignment、cone、resolution、comparison map 是显式参数；不能为了缩短
   theorem header 把它们注册成全局 instance，也不能用 public `Classical.choice` 固化选择。
4. `Comp`/`K` 的 coercion、`inKFunctor`、shift iso 和 tensor-Hom adjunction 是稳定全局
   notation/bridge；source-facing 文件只保留 Stacks 标签和必要 specialization，不创建
   更长的 namespace alias。
5. 所有 promoted owner 继续保持紧邻的 `stacks` tag、`#check` 和 spec/apply/naturality
   companion；这些检查是 public API smoke test，不是 proof 内容。

## Coverage

主清单由 [Chap22 master index](../../../../stacks_project/Chap22/API_DESIGN_MEMORY.md) 的 143 个 ReasLib imports 生成；本文覆盖其中
28 个 category-level 直接叶子，并单列 10 个立即传递 category leaves。其余 105 个 imports
属于 DG module、bimodule、homology、graded/module 或 generic category-theory owners，应由
对应 API memory 文件审核。当前检查确认 `ReasLib` 没有反向 import `stacks_project/Chap22`；
本文只修改记忆文档，不触发 `lake build`。
