# Chap22 ReasLib API design memory

本文档审核 Chap22 直接导入的 53 个
`ReasLib.Algebra.Homology.DifferentialGradedModule` 非 `Bimodule` 叶子，并记录 42 个
直接支撑这些叶子的 DGA、complex 与 DGModule owner。直接覆盖清单以
`stacks_project/Chap22/API_DESIGN_MEMORY.md` 为准；共享支撑叶子的重复行与其更低层
owner 文档保持同一判断。表中的复用等级含义为：**A** 可直接作为长期公共 API，**B**
可复用但需要一个薄 bridge/spec，**C** 主要是章节语义或构造细节，**D** 暂不应成为
下游入口。`reuse_existing` 表示优先直接复用现有声明，`promote` 表示应把稳定的
内部构造提升为命名 API，`keep_source` 表示保留章节忠实表述，`keep_item_local` 表示
只保留局部胶水，`remove` 表示不应再新增包装别名。参数中的线性/环/微分结构都应
优先走 typeclass；不要在下游用 `letI`、`local instance` 或 `let ... := inferInstance`
重新拼装已可推导的实例。

## 基础对象与 DGA

| 模块 | 数学 owner / 代表 API | 动作 | 复用 | 参数、实例、宇宙判断；下游入口 |
|---|---|---|---|---|
| `CochainComplex.DifferentialGraded` | DG differential identities；`complexesDgDifferential_sq`、`complexesDgComp_assoc` | promote | A | 以 `CochainComplex` 和 graded map 的 typeclass 为主；直接用 identity lemmas，禁止重建 differential law。 |
| `CochainComplex.Functor.DifferentialGraded` | DG cochain-complex functoriality | promote | A | functor/map compatibility 由 bundled functor 提供；下游不要再传 differential-preservation proof。 |
| `CochainComplex.HomComplex.Differential` | Hom-complex differential | promote | B | `HomComplex` 的 degree/sign/differential 应成为唯一 owner；使用其 apply/comp API，禁止局部重写 Koszul sign。 |
| `CochainDGAlgebra.Free.Words` | graded word owner；`wordDegree`、`WordsOfDegree`、`emptyWord`、`appendWords` | promote | A | Word combinatorics is independent of differentials and resolutions.  The generator universe is explicit, while degree arithmetic stays in `ℤ`; all word data is concrete and no witness is hidden behind `Nonempty`. | Build free presentations from `WordsOfDegree`; use `wordDegree_append`/`appendWords` instead of local list-degree lemmas. |
| `CochainDGAlgebra.Free.Presentation` | free graded-algebra presentation；`Presentation`、`generator`、`lift`、`hom_ext` | promote | A | The presentation stores a real graded basis and multiplication/unit laws; `GeneratorMap` is an inferred family of homogeneous values, and only differential/multiplicative laws remain Prop proof debt. | Use `generatorMap`, `IsCompatible`, `lift`, and `existsUnique_lift`; do not expose word-basis casts in source-facing statements. |
| `CochainDGAlgebra.Free.Resolution` | free/K-flat resolution owner；`KFlatResolution`、`self`、`nonempty` | promote | B | Resolution carrier, comparison map, presentation, quasi-isomorphism, and K-flatness are separate fields.  The presentation universe `w` is independent of the DGA carrier; the existence theorem intentionally returns the canonical constructed `w = v` universe rather than claiming arbitrary-witness existence. | Use `KFlatResolution` as the explicit model and `nonempty` for the genuine existence statement; use `self` when a supplied presentation is already available. |
| `CochainDGAlgebra.Free.Derived` | optional derived equivalence attached to an explicit free resolution；`triangulatedEquivalence` and its forward/inverse functor specs | keep_source | B | This is a thin model bridge over `CochainDGAlgebra.Hom.Derived`; it does not duplicate localization or choose a hidden resolution, and Chap22 has no direct consumer. | Keep it as optional method-style API on `KFlatResolution`; import `Free.Resolution` for the 0BZ7 existence statement and use `CochainDGAlgebra.Hom.Derived` for the general equivalence owner. |
| `CochainDGAlgebra.Hom` | DGA morphism；`CochainDGAlgebra`、`toCochainMap`、`comp`、`ext_map` | reuse_existing | A | 使用 bundled hom，避免把 map、mul/differential compatibility 拆成强制参数；下游从 `toCochainMap` 进入。 |
| `CochainDGAlgebra.Hom.QuasiIso.Derived` | restriction/extension derived equivalence；`extension_isEquivalence`、`equivalence_functor` | promote | A | derived category 对象和 `IsIso` 由实例搜索；不要局部 pin equivalence。 |
| `CochainDGAlgebra.Hom.Restriction` | restriction of scalars；`restrictModule`、`restrictHom`、`restrictFunctor` | promote | A | 仅要求环同态和现有 DG-module instance；优先 `restrictFunctor`，不用手写 action。 |
| `CochainDGAlgebra.Hom.Restriction.Derived.Adjunction` | derived extension/restriction adjunction；`extension` | promote | A | adjunction 应以 canonical functors 为输入，避免显式传递同构证明；下游直接导入 adjunction。 |
| `CochainDGAlgebra.KFlat.DegreeZero` | degree-zero K-flat criterion；`ofAlgebra_isKFlat_iff` | reuse_existing | A | degree-zero embedding 作为规范 bridge；底环实例隐式，避免 `letI` 复制。 |
| `CochainDGAlgebra.Opposite` | opposite DGA signs；`oppositeSign`、`oppositeSign_mul_self` | promote | A | 使用 `ᵐᵒᵖ` 与全局 sign API；禁止章节内另定义 opposite notation。 |
| `CochainDGAlgebra.TensorProduct` | tensor-product DGA totalization；`totalDegree`、`baseTensor`、`mulHom` | promote | A | 总次数和 Koszul sign 应由统一 graded indexing 参数推导；入口为 `baseTensor`/`mulHom`，不要局部 `let` 总次数。 |
| `CochainDGAlgebra.Ulift` | carrier-only DGA universe lift；`ulift`、`uliftLinear`、`uliftMul`、`uliftHom`、`downHom`、`uliftHomEquiv`、`uliftFunctor`、`fullyFaithfulUliftFunctor` | promote | B | 只改变 DGA carrier，系数环和 grading 不变；`uliftLinear` 的两端、`uliftMul` 的三个原始 carrier universe 相互独立，lift level 才是共享 transport 参数。`ULift` 是显式 bridge，不是任意 source/target carrier 的隐式 coercion。优先使用 apply/spec 与 `downHom`，不要把 `ULift` 暴露到 source-facing textbook statements。 |
| `DerivedCategory.Resolution.Hom` | resolution-induced derived Hom comparison | promote | B | comparison map/iso 是 bridge API；resolution choice 不应成为下游强制参数，性质通过 `*_spec` 使用。 |
| `DifferentialGradedAlgebra` | DGA owner；`ChainDGAlgebra`、`leftLeibnizIndex`、`leibniz_apply`、`comp` | reuse_existing | A | DGA carrier、multiplication、differential 均 bundled；使用 `ChainDGAlgebra`，不要为章节对象加 wrapper。 |
| `DifferentialGradedAlgebra.Commutative` | strict graded commutativity；`IsCommutative`、`IsStrictlyCommutative` | reuse_existing | A | commutativity 是 proposition/typeclass；通过实例搜索取得，不在 theorem 中强制显式传入。 |

## DGModule 与基本函子

| 模块 | 数学 owner / 代表 API | 动作 | 复用 | 参数、实例、宇宙判断；下游入口 |
|---|---|---|---|---|
| `DifferentialGradedModule.Module` | DG-module owner；`DifferentialGradedModule`、`Hom`、`id`、`comp` | reuse_existing | A | 左作用与 differential laws bundled；底环宇宙和模宇宙应独立，实例隐式。 |
| `DifferentialGradedModule.DifferentialGraded` | graded morphisms and submodules；`GradedHom`、`gradedHomSubmodule` | reuse_existing | A | graded index 仅保留数学必要参数；用 `GradedHom` API，禁止在下游重建 degreewise maps。 |
| `DifferentialGradedModule.DegreeZero` | degree-zero extraction；模块到 ordinary module 的 canonical map | promote | B | 零度对象应由 grading instance 推出；提供 apply/coe bridge，避免显式 `let` carrier。 |
| `DifferentialGradedModule.Regular` | regular DG module；`regularModule_X`、`leftRegularModule` | reuse_existing | A | regular object 是规范 owner；直接使用其 action/differential，不复制底环。 |
| `DifferentialGradedModule.Endomorphism` | endomorphism DGA/action；`endomorphismDGA`、`toEndomorphismDGAHom` | reuse_existing | A | endomorphism carrier 由 `M` 推导；不要手工提供 algebra/module instances。 |
| `DifferentialGradedModule.Endomorphism.Right` | right-action endomorphism interface；`WithFixedUnderlying`、`equivActionOn` | promote | B | 右作用方向是 bridge 层；保持 underlying module 单一来源，禁止局部 opposite instance。 |
| `DifferentialGradedModule.Ulift` | carrier-only DG-module universe lift；`ulift`、`uliftSmul`、`uliftRightSmul`、`uliftGradedHom`、`downGradedHom`、`gradedHomLinearEquiv`、`uliftHom`、`downHom`、`uliftFunctor`、`fullyFaithfulUliftFunctor`、`uliftDgFunctor` | promote | B | 只提升模块 carrier，系数 DGA 固定；目标 carrier 是 `max v l`，因此调用者必须显式选择能吸收该 universe 的边界。`uliftSmul`/`uliftRightSmul` 对称地处理 curried action 的左右输入，并各自提供 `[simp]` apply 公式；`gradedHomLinearEquiv` 支撑 enriched/graded 下游，`downHom`/`fullyFaithfulUliftFunctor` 提供普通态射桥；普通 `uliftFunctor` 同时提供 additive 与 `R`-linear 实例，但不能用 `ulift` 假装任意模块自动落入 `max uA uS`。 |
| `DifferentialGradedModule.InternalHom.Adjunction` | internal-Hom adjunction；`functor`、`curryCochain`、`map` | reuse_existing | A | adjunction/functor 是公共入口；参数按 source/target 分组，实例由 module structures 推导。 |
| `DifferentialGradedModule.InternalHom.Evaluation` | evaluation pairing；`evaluationPairing`、`evaluation`、`evaluation_transpose` | reuse_existing | A | 使用 bundled evaluation；下游不要定义 pointwise `let` pairing。 |
| `DifferentialGradedModule.InternalHom.Shift` | shifted internal-Hom actions；`shiftedActionCochain`、`shiftedRight` | promote | B | shift index 是显式数学参数，其余实例隐式；与 `Shift` 的全局 notation 对齐。 |
| `DifferentialGradedModule.MappingCone` | mapping cone owner；`mappingCone`、`inclusion`、`projection`、`map` | reuse_existing | A | cone data 与 differential 由一个 canonical constructor 提供；不要在章节重做 sign。 |
| `DifferentialGradedModule.MappingCone.Admissible` | cone short exact sequence；`shortExact`、`isAdmissibleShortExact` | reuse_existing | A | admissibility 用 proposition/typeclass；直接复用 `shortComplex`，避免局部 admissible instance。 |
| `DifferentialGradedModule.MappingCone.Triangle` | cone triangle；`triangle`、`triangleMap` | reuse_existing | A | triangle object 是 pretriangulated owner；下游从 `triangle` 取分量。 |
| `DifferentialGradedModule.MappingCone.Triangulated` | cone triangle isomorphism；`triangleK_isIso` | reuse_existing | A | 只依赖已有 triangulated instance；不要显式构造零对象或 shift 实例。 |
| `DifferentialGradedModule.Opposite` | opposite module actions；`opSmul`、`opSmulRight` | reuse_existing | A | 使用 canonical `ᵒᵖ`；sign/action bridge 统一从此模块导入。 |
| `DifferentialGradedModule.Shift` | shift of DG modules；`shift`、`shiftMap`、`shiftCommD` | reuse_existing | A | shift integer/index 显式，其余由 graded/module instances 推导；禁止局部 shift notation。 |
| `DifferentialGradedModule.Triangulated` | DG-module triangulated structure；`distinguished`、`mem_distinguished` | reuse_existing | A | triangulated class 是全局 instance owner；下游不重建 cone/shift laws。 |
| `DifferentialGradedModule.Abelian` | abelian/preadditive categorical structure | reuse_existing | A | 结构由 category instance 搜索；本模块只作 import boundary，不增加包装类型。 |
| `DifferentialGradedModule.Preadditive` | preadditive structure and additive homs | reuse_existing | A | 使用 category-level instances；不要 `letI` 传递同一 preadditive instance。 |
| `DifferentialGradedModule.Graded` | graded underlying category | reuse_existing | A | graded object category 为底层 owner；保持 degree index universe 泛化。 |
| `DifferentialGradedModule.Graded.Limits` | graded limits/finite projectives | reuse_existing | A | limit cones 由 category instances 提供；下游只引用 canonical limit API。 |
| `DifferentialGradedModule.Graded.FiniteProjective` | degreewise finite projective | promote | B | finite-projective property 应是可搜索 proposition；避免把选择的 bases 作为参数。 |
| `DifferentialGradedModule.Biproduct` | DG biproduct | reuse_existing | A | biproduct injections/projections 是 canonical maps；不要手工声明 componentwise `let`。 |
| `DifferentialGradedModule.Limits` | categorical product/coproduct | reuse_existing | A | 走 `Limits` instance 与 `coproduct`/`product`；不在章节重复 universal property。 |
| `DifferentialGradedModule.Limits.Coproduct` | explicit coproduct constructor | reuse_existing | A | 使用 canonical coproduct object/map；参数仅 index family 和 ambient category。 |
| `DifferentialGradedModule.Limits.Product` | explicit product constructor | reuse_existing | A | 同上；避免局部 product cone 以及 `inferInstance` 的 let 包装。 |

## Property P / Property I 与 resolutions

| 模块 | 数学 owner / 代表 API | 动作 | 复用 | 参数、实例、宇宙判断；下游入口 |
|---|---|---|---|---|
| `DifferentialGradedModule.PropertyP` | property-P predicate | reuse_existing | A | 作为 proposition/typeclass 使用；优先 `isKFlat` 等 spec，勿显式传递可推导实例。 |
| `DifferentialGradedModule.PropertyP.KFlat` | K-flat predicate；`isKFlat` | reuse_existing | A | 量化 acyclic test object，避免固定某个 resolution；底环实例隐式。 |
| `DifferentialGradedModule.PropertyP.KProjective` | K-projective predicate；`kProjective`、`hom_eq_zero_of_acyclic` | reuse_existing | A | 由 homotopy category criterion 表达；不要用章节专有 existential wrapper。 |
| `DifferentialGradedModule.PropertyP.Cover` | property-P cover；`Cover`、`source_hasPropertyP` | promote | B | cover 的 source/map 是数据，P 条件是 spec；下游入口为 `Cover` projections。 |
| `DifferentialGradedModule.PropertyP.Resolution` | P-resolution；`Resolution`、`propertyP_obj` | promote | B | resolution chain 与 augmentation 显式，性质分离为 fields/theorems；不要重复选择对象。 |
| `DifferentialGradedModule.PropertyP.Telescope` | telescope short exact sequence | reuse_existing | A | 由 sequential colimit/telescope owner 生成；直接用 `telescopeShortComplex`。 |
| `DifferentialGradedModule.PropertyI` | property-I predicate | reuse_existing | A | 与 P 对偶的 proposition API；保持同样参数顺序以便 dual reuse。 |
| `DifferentialGradedModule.PropertyI.KInjective` | K-injective predicate；`kInjective` | reuse_existing | A | acyclic-to-zero criterion；不要局部指定 injective instance。 |
| `DifferentialGradedModule.PropertyI.Embedding` | I-embedding; `Embedding`、`target_hasPropertyI` | promote | B | embedding data 与 I spec 分开；下游通过 projections/`nonempty` 使用。 |
| `DifferentialGradedModule.PropertyI.Resolution` | I-resolution；`Resolution`、`propertyI_obj` | promote | B | 与 P-resolution 对齐的字段命名和 universe；禁止匿名 existential 作为公共 owner。 |
| `DifferentialGradedModule.PropertyI.Milnor` | Milnor short exact complex | reuse_existing | A | `milnorShortComplex` 作为 telescope bridge；实例由 admissible API 推导。 |
| `DifferentialGradedModule.Homotopy.KProjective` | homotopy K-projective subcategory；`IsKProjective`、`subcategory` | reuse_existing | A | criterion 与 PropertyP.KProjective 对齐；下游直接 import，不构造 local class。 |
| `DifferentialGradedModule.Homotopy.Limits` | homotopy limits | reuse_existing | B | 仅提供 category-level limits；具体 cone 由调用者给出，避免固定选择。 |
| `DifferentialGradedModule.KFlat` | K-flat base predicate | reuse_existing | A | 使用 `IsKFlat`/`isKFlat` 作为公共判定；不要重复定义 derived tensor 的假设。 |
| `DifferentialGradedModule.KFlat.Monoidal` | monoidal closure of K-flat | promote | B | monoidal instance 应全局可推导；不在证明中 `letI` 叠加 closure。 |
| `DifferentialGradedModule.KFlat.Isomorphism` | K-flat invariance under iso | reuse_existing | A | 以 `IsIso`/transport API 表达；避免携带具体 iso witness 的 wrapper。 |

## Derived、compact、cohomology 与 Morita

| 模块 | 数学 owner / 代表 API | 动作 | 复用 | 参数、实例、宇宙判断；下游入口 |
|---|---|---|---|---|
| `DifferentialGradedModule.Derived` | derived category localization；`acyclic`、`Q`、`Category`、`homologyFunctor_unique` | reuse_existing | A | `Q` 是唯一 quotient owner；derived morphisms 直接用 category API，禁止重新 localize。 |
| `DifferentialGradedModule.Derived.Kernel` | kernel of quotient | reuse_existing | A | 用 `Q_kernel_eq_acyclic`、`Q_obj_isZero_iff`；不暴露 quotient witness。 |
| `DifferentialGradedModule.Derived.Limits` | derived product/coproduct | reuse_existing | A | 走 derived category limits instances；不要局部构造 cones。 |
| `DifferentialGradedModule.Derived.Amplitude` | homology amplitude/window | reuse_existing | A | `homologyVanishesOn` 与 `hasFiniteHomologyWindow` 是 fine-grained spec；区间参数显式。 |
| `DifferentialGradedModule.Derived.Compact` | compact object predicate | reuse_existing | A | `isCompactObject` 作为唯一 predicate；避免按章节复制定义。 |
| `DifferentialGradedModule.Derived.Compact.FiniteCell` | finite-cell characterization | promote | B | `finiteCell_iff`/retract closure 是长期入口；filtration 数据显式、证明 deferred。 |
| `DifferentialGradedModule.Derived.Compact.KProjective` | finite K-projective characterization | promote | B | 与 homotopy KProjective 共用 predicate；不要强制传 K-projective instance。 |
| `DifferentialGradedModule.Derived.CountableGeneration` | countable cohomology/generation | reuse_existing | B | countability 是 typeclass/proposition，不要在每个定理中 `let` 出枚举。 |
| `DifferentialGradedModule.Derived.Generator` | regular generator | reuse_existing | A | `regularObject_isCompact`、`regularObject_isWeakGenerator` 直接支撑下游。 |
| `DifferentialGradedModule.Derived.Colimit.Sequential` | sequential homotopy colimit | reuse_existing | B | `isOf` 是构造接口；index category/shift 实例隐式。 |
| `DifferentialGradedModule.Derived.DeltaFunctor` | delta functor from cones | reuse_existing | B | functor/triangle comparison 用 canonical cone API；避免显式传 naturality proofs。 |
| `DifferentialGradedModule.Derived.RHom.Cohomology` | RHom-to-cohomology comparison | promote | B | `qis`、`iso_naturality` 应作为下游直接入口；domain 参数最小化。 |
| `DifferentialGradedModule.DerivedMorita` | DG Morita realization；`regularObjectFor`、`bimoduleObjectFor`、`exists_bimodule_of_localizations`、`exists_bimodule` | promote | B | `exists_bimodule_of_localizations` owns the localization-polymorphic theorem and `exists_bimodule` is its canonical-derived specialization consumed by Proposition 22.37.6. The current same-carrier boundary is shared with SelfExt/FullyFaithful and must not be bypassed by local `ULift` casts. |
| `DifferentialGradedModule.DerivedMorita.Kernel` | reusable Morita-kernel predicate；`IsMoritaKernelFor`、`isMoritaKernelFor_iff`、`IsMoritaKernel`、`isMoritaKernel_iff` | promote | A | This leaf owns the compactness, weak-generation, and self-extension certificate shared by realization and tensor equivalence. Its common carrier `v` is inherited from SelfExt and the regular-object/FullyFaithful chain. |
| `DifferentialGradedModule.DerivedMorita.KernelEquivalence` | kernel criterion for equivalence | reuse_existing | A | `nonempty_equivalence_iff_exists_kernel` 是 theorem-level API；不包装 equivalence data。它消费 `DerivedMorita` 的 realization witness 与 `Kernel` 的 predicate，而不是重新拥有二者。 |
| `DifferentialGradedModule.DerivedMorita.Ordinary` | tilting/ordinary Morita | reuse_existing | A | `isTiltingFor_iff` 与 `nonempty_equivalence_iff_exists_tilting` 为入口；该 ordinary 层已允许独立 algebra carriers，保持对象参数隐式。 |
| `DifferentialGradedModule.DerivedMorita.Tensor` | tensor Morita equivalence | reuse_existing | A | `isEquivalence_of_compactGenerator` 等 criterion 直接消费 `IsMoritaKernel`；当前与 Kernel/SelfExt/regular-object 链共享 carrier `v`，不要用 local tensor functor 或 `ULift` cast 假装 mixed-carrier closure。 |
| `DifferentialGradedModule.BaseChange` | ordinary ground-ring base change；`obj`、`dgFunctor`、`comparisonIso`、`comparisonK` | promote | A | `A` 与 `S` 的 carrier 独立，ordinary module/comparison boundary 是 `max uA uS`；这是有意的 canonical common-carrier owner。跨 boundary 的 module 必须先有明确 lift/transport spec，不能在条目端加 `letI` 或 coercion。 |
| `DifferentialGradedModule.BaseChange.Derived.Basic` | left-derived base-change owner；`sourceFunctor`、`derivedFunctor`、`derivedIso` | reuse_existing | A | `A : uA`、`S : uS`，DG module/derived category carrier `max uA uS`；下游直接用 `derivedIso`/`derivedIso_fac`，不要重建 localization lift。 |
| `DifferentialGradedModule.BaseChange.Derived.Right` | right-derived base-change owner；`rightDerivedFunctor`、`rightDerivedUnit`、`leftRightComparison` | reuse_existing | A | 与 Basic 共用 independent `{uR,uS,uA}` boundary；Property-I existence 是实例 owner，调用者只提供数学假设，不重建 derived functor。 |
| `DifferentialGradedModule.BaseChange.Derived.KFlat` | K-flat base-change comparison | reuse_existing | B | comparison iso 由 K-flat hypothesis 驱动；`A`、`S` carrier 独立，module carrier `max uA uS`；勿 pin 实例。 |
| `DifferentialGradedModule.BaseChange.Derived.Restriction.Ordinary` | ordinary restriction/extension on derived | reuse_existing | B | 仅作 bridge，入口 `ordinaryRestrictedDerived`/`ordinaryExtendedDerived`。 |

## Admissible、triangles 与辅助叶子

| 模块 | 数学 owner / 代表 API | 动作 | 复用 | 参数、实例、宇宙判断；下游入口 |
|---|---|---|---|---|
| `DifferentialGradedModule.Admissible` | admissible mono/epi/short exact | reuse_existing | A | `IsAdmissibleMono/Epi/ShortExact` 为 proposition owner；使用 `admissibleMonomorphisms` 等实例。 |
| `DifferentialGradedModule.Admissible.Distinguished` | associated/distinguished triangle | reuse_existing | A | `distinguished_iff_associated` 是 bridge；禁止另建 distinguished predicate。 |
| `DifferentialGradedModule.Admissible.Factorization` | admissible factorization | reuse_existing | B | `inclusion`/`projection`/`section_` 是 canonical components；局部选择只留在 proof。 |
| `DifferentialGradedModule.Admissible.HomotopyExact` | homotopy exact consequences | reuse_existing | A | `comp_eq_zero_inK` 与 null-homotopy lemmas 直接使用。 |
| `DifferentialGradedModule.Admissible.MappingConeComparison` | cone comparison/deshift | promote | B | comparison iso/connecting map 应命名稳定；避免暴露 chosen nonempty witness。 |
| `DifferentialGradedModule.Admissible.Octahedron` | cone octahedron | reuse_existing | B | `ConeOctahedron`/`AssociatedOctahedron` 是数据 owner；证明字段不参与参数。 |
| `DifferentialGradedModule.Admissible.Replacement` | admissible replacement existence | reuse_existing | B | 使用 `exists_admissibleMono`，不要把 choice 结果伪装成 canonical def。 |
| `DifferentialGradedModule.Admissible.Strictification` | strictification of homotopy maps | reuse_existing | B | theorem API 复用；homotopy witness 只在 theorem 中显式。 |
| `DifferentialGradedModule.Admissible.Triangle` | associated triangle constructor | reuse_existing | A | `associatedTriangle` 为入口，component lemmas 为 fine-grained API。 |
| `DifferentialGradedModule.MappingCone.Homotopy` | cone homotopy maps | keep_item_local | C | 只保留章节胶水，优先回到 `MappingCone` 与 homotopy category API。 |
| `DifferentialGradedModule.MappingCone.Contractible` | contractible cone criteria | reuse_existing | B | 作为 corollary 层，不能成为 mapping-cone owner。 |
| `DifferentialGradedModule.PontryaginDual.Representability.Naturality` | Pontryagin dual representability naturality | promote | B | 以任意 `CommRing R`、DGA 与次数 `k` 提供 `ModuleCat`-值 functor、组件和 `NatIso`；下游直接消费 `homCyclesIso`/`homotopyHomologyIso`，并用 `PontryaginRepresentable.Functor.hom/cycles/homotopy/homology` 避免与通用 DG functor 同时 `open` 时的歧义。组件自然性带 `reassoc` API，不暴露代表元选择。 |
| `DifferentialGradedModule.PontryaginDual.TensorHom` | dual tensor-Hom pairing | promote | B | `pairing`/`ofPairing` 是可复用桥；balanced/differential laws 分离为 spec。 |
## 统一重构规则

1. 跨文件公共对象的 owner 必须位于上述 ReasLib 层，Chap22 只 `import` 并给出标签化
   入口；ReasLib 不得反向依赖章节文件。
2. 任何带 carrier、map、filtration、resolution 或 comparison morphism 的定义都先暴露
   非 `Prop` 数据，再用 `*_spec`、`*_iff`、`*_apply`、`mem_*` 和 uniqueness/independence
   定理封装证明债务；不得用 `Nonempty`/`Classical.choice` 隐藏数据。
3. 结构参数按数学角色分组，底环、系数模、degree index 使用独立 universe；可由
   `Module`、`SMul`、`Differential`、`Category` 推导的实例不应出现在公共 theorem 的
   强制参数中。
4. 下游只从表中“下游入口”导入；不得用局部 `letI`/`local instance`/`let := inferInstance`
   重建同一结构。若 `rfl`/`change` 确实需要 definitional pin，应建立命名 bridge 并记录
   原因，而不是扩散局部实例。
5. 声明名保持 2--3 段语义 namespace，优先短的数学名（如 `Q`、`isCompactObject`、
   `kProjective`）；避免把章节编号、载体细节和证明策略编码进公共名称。
