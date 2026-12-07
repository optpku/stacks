# Chap22 Bimodule ReasLib API Design Memory

这份文档是 Chap22 直接依赖的 Bimodule API 审核记录。它不是新的
Lean owner，也不应被下游 import；它记录每个 owner 的复用层级、宇宙边界和
下游入口，供后续 statement/refine 重构时保持同一套设计。

审核范围：

* [Chap22 master index](../../../../../stacks_project/Chap22/API_DESIGN_MEMORY.md) 中直接或间接进入 Chap22 的
  DifferentialGradedModule.Bimodule 叶子（当前树中共 51 个 Lean 文件）。
* 同一导入链中实际消费 Bimodule API 的 BaseChange、DerivedMorita、
  Sheaf/TensorWithObject、Free/Resolution 和 DerivedCategory/Morita 叶子。

## 0. 判定约定

复用等级：

* A：canonical owner。下游应直接 import 此叶子并使用列出的名字；不再包一层
  同义 def。
* B：稳定桥接或特化。可以复用，但数学对象的根 owner 在相邻 A 层；新 API
  应优先回到 A 层。
* C：source-facing 或证明路线专用。保留标签和语义，但不把实现细节当作
  长期接口。
* D：兼容聚合或重复实现。现有文件可以保留兼容性，新的代码不应依赖它，也
  不应再增加类似文件。

动作分类：

* reuse_existing：按现有 owner 直接复用。
* promote：这是应被长期稳定、短名化、加 spec/naturality API 的关键 owner。
* keep_source：保留教材/来源表达，但根对象由别的 owner 提供。
* keep_item_local：只在单个条目或证明路线中使用，不扩散为公共数据 owner。
* remove：不再作为新依赖或公共入口；若已有下游，暂时只保留兼容 import。

参数记号：

* U0：R : Type u；A : CochainDGAlgebra.{u,x} R、B :
  CochainDGAlgebra.{u,y} R；source module carrier 是 v，bimodule carrier 是 w，
  tensor 输出 carrier 是 max v w。
* U1-module：`R : Type u`，`A : CochainDGAlgebra.{u,a} R`、
  `B : CochainDGAlgebra.{u,b} R` 可以有不同的代数载体；但进入当前
  `GradedHom`、`HomComplex`、`Comp`/`K` 的所有 DG 模块（包括 bimodule 的
  underlying carrier）都在 `DifferentialGradedModule.{u,v}`。这是当前严格
  Tensor-Hom/内部 Hom 共享层的真正载体边界。
* U1-algebra：当前公开的 strict/derived TensorHom 与 InternalHom sibling
  闭包还把代数载体也实例化为 `a = b = v`，因而常见签名写成
  `CochainDGAlgebra.{u,v}` / `DifferentialGradedModule.{u,v}`。这不是数学上
  必须的假设；混合代数宇宙的 core currying 可以成立，但 strict naturality、
  shift/triangulated、homotopy 和 derived sibling 尚未作为一个闭包迁移，暂时
  不应只推广单个入口。
* U2：ordinary/degree-zero 层使用 uA、uB 和 max uA uB；不要把它强行压回 u。
* U3：外部 site/derived 类别的独立宇宙；通过已有 functor/iso 传递，不在
  Bimodule 层重新造 instance。

实例记号：

* I0：canonical global instance（Linear、CommShift、Triangulated、Faithful 或
  Derived）；下游直接让 typeclass search 推出。
* I1：数学假设作为显式 h 参数（K-projective、K-flat、Property P/I 等）；
  不用 local instance 伪装成数据。
* L0：本叶没有需要下游重建的 local instance/local notation。raw quotient、
  cycle representative、resolution map 都通过命名 owner 取得。

### 总体不变量

1. DifferentialGradedBimodule 的根模型是右模块 over
   A.opposite ⊗[R] B；toRightModule、toLeftModule 和 Hom 都是 restriction，
   不是第二套结构定义。具体地，左侧对象、态射和 forget functor 分别沿
   `Enveloping.leftHom` restriction 后复用 `LeftDifferentialGradedModule.unop`、
   `Hom.unop` 和 `unopFunctor`；根层不再保存另一份 module/functor law fields。
2. quasiIso A B 是右侧 restriction 后的 quasi-isomorphism，并且有
   quasiIso_eq_enveloping；所有 derived localization 都复用这一 MorphismProperty。
3. Tensor.obj/dgFunctor、InternalHom.internalHomDgFunctor 和
   TensorHom.adjunction 是 strict 层唯一的 tensor/Hom 链。
4. Derived.Category/Q/object 与 rightDerivedObject 是两个有意不同的目标：
   前者保留完整 bimodule，后者只忘掉左作用。不得用一个别名混淆两者。
5. Core GradedHom、homComplex、TensorHom 和 InternalHom 已允许独立的代数
   carriers，并把共享的 module/bimodule carrier 作为显式 universe 参数；derived
   adjunction 的参数化层相应复用同一 carrier。仍保留的边界是由具体数学对象造成的：
   regular-object evaluation/representability 需要 `T : DGBimodule.{u,w,w,x} A B`，
   而 Property-I/FullyFaithful 路线上还有自己的 same-carrier owners。下游不应
   通过 `letI`、cast 或复制 statement 假装这些边界已经消失。
6. Bimodule 叶子中没有重复的 local instance；任何新增 local instance 都必须
   解释 definitional equality 的固定需要。sheaf 层的局部短 notation 只为长的
   ringed-site 类别表达式服务，不是 Bimodule 对象重建。

### Proof/data and source-facade gate

本表的 A/B/C/D 结论是 API 设计结论，不是 proof-complete 标记。Bimodule
owner 中的 carrier、action、tensor map、comparison object、resolution datum
和 functor 必须是显式的 `Type` 数据；允许暂留的 `sorry` 只能落在
`Prop`-值的 associativity、differential、naturality、coherence 或 instance
law 字段，并由对应的 integration/proof-debt manifest 逐项登记。特别是
`ofLeftEnvelopingComponent` 与 `ofLeftEnvelopingHom` 的 map 数据不能以
`sorry`、`Nonempty` 或公开 `Classical.choice` 代替。

`#print axioms` 对这些 map 可能显示来自既有 `fromBase`、tensor 或
restriction owner 的 `sorryAx`；这里的审计结论是：本叶的非 `Prop` 字段没有直接
写入 `sorry`，显示出的债务只来自那些 canonical owner 的 law fields，不能把它
误报成新的 concrete-data placeholder。

Chap22 的 tagged facade 直接检查这里的 canonical owner，并直接导入
`StacksCheckRecall`。当给应用项写完整目标类型会把 U0/U1 边界错误固定到
某个 universe 时，才使用 `@owner` 的 declaration-level check；其他情况让
tagged command 完全应用数学输入并输出完整结果类型，不能改成只检查一个
部分应用、chapter alias 或 `recall`。U1 的 InternalHom/TensorHom 边界和 OfLeft 的 ground contraction
都属于这里记录的稳定设计决策，而不是下游可以用局部 cast 绕过的 proof glue。

## 1. Bimodule 根与 strict 层

| 模块 | 数学 owner / 代表 API | 动作 | 等级 | 参数、实例、宇宙判断 | 下游入口与禁止事项 |
|---|---|---|---|---|---|
| Bimodule.lean | DifferentialGradedBimodule；toRightModule、toOppositeLeftModule、toLeftModule、Hom、三个 forget functor | promote | A | U0；right/left factor 都由 `restrictModule` 提供，左模块再走 canonical `unop`；I0 Faithful；L0 | 入口是 DifferentialGradedBimodule.Hom 与 restriction/unop functor 链。禁止手写第二个 LeftAction/Bimodule structure、morphism/functor laws 或 letI 传 carrier instance。 |
| Bimodule/Enveloping.lean | envelopingEquivalence | keep_source | B | U0；module carrier `v` is independent, while `max w x` is the carrier of the enveloping DGA; the equivalence is definitionally reflexive because the root bimodule type is an abbrev | Keep this as the source-facing categorical presentation of 0FQJ. Object-level code should use the root abbrev directly, and no second `Equivalence.refl` wrapper should be added. |
| Bimodule/QuasiIso.lean | quasiIso、quasiIso_iff、quasiIso_eq_enveloping | promote | A | U0；A/B carrier 独立；I1 只传 MorphismProperty，不传选择 | Derived.Q、derivedBifunctor 和自然性都以 quasiIso A B 为入口；禁止按左作用另造 quasi-isomorphism。 |
| Bimodule/Endomorphism.lean | LeftAction、toEndomorphismDGAHom、equivEndomorphismDGAHom、ofBimodule、toBimodule | promote | A（U0） | `A`/`B`/module carriers are independent for `LeftAction`, the endomorphism-DGA equivalence, and `ofBimodule`. Repackaging by `toBimodule` uses the canonical module carrier `max w x`, matching `A.opposite ⊗[R] B`; I0 needs no local instance. | 左作用的唯一 owner。优先 equivEndomorphismDGAHom；禁止在 Tensor/ChangeOfRings 中复制 action laws 或 letI End。 |
| Bimodule/InternalHom.lean | internalHom、internalHomMap、internalHomMapClosed、internalHomDgFunctor | promote | A | U1 是 GradedHom 的真实边界；I0 DG functor laws 全部由 owner 提供 | 入口 internalHomDgFunctor N、internalHomMap；禁止下游重建 Hom differential、pre/post-composition。 |
| Bimodule/TensorProduct.lean | Tensor.obj、tmul、map、mapClosed、dgFunctor | promote | A | U0：M carrier v、N carrier w，输出 max v w；A/B carrier x/y 独立；I0 | 入口 Tensor.obj M N 和 Tensor.dgFunctor N；禁止直接复制 rawComplex、relations、liftQ 证明。 |
| Bimodule/TensorHom.lean | homEquiv、homComplexIso、adjunction、homotopyAdjunction | promote | A（U1） | U1 不是遗漏：curry/uncurry 依赖同 carrier GradedHom；I0 Closed/Homotopy adjoint | 入口优先 adjunction/homEquiv，不直接用 curryValue/uncurryComponent。待 GradedHom 支持异宇宙后再推广，不用显式 universe pin 绕过。 |
| Bimodule/InternalHom/Naturality.lean | postcomp、precomp、precompComp、precompK、Closed.bimoduleFunctor、Homotopy.bimoduleFunctor | reuse_existing | A（U1） | U1 同 concrete InternalHom；I0 Additive/Linear；L0 | 目标自然性直接用 precompComp/precompK；禁止每个条目重新定义 contravariant parameter functor。 |
| Bimodule/TensorProduct/Naturality.lean | mapBimodule、sourceComp、sourceK、Closed/Homotopy.bimoduleFunctor | reuse_existing | A（U0） | U0 的 v/w/max 传播已稳定；I0 Additive/Linear | 下游自然变换从 sourceComp/sourceK 进入；禁止对纯 tensor 再写 map 和 quotient descent。 |
| Bimodule/InternalHom/Triangulated.lean | mapKShiftIso、mapKCommShiftIso、shift compatibility instances | reuse_existing | A（U1） | concrete InternalHom 的 U1；I0 CommShift/IsTriangulated 全局注册 | 直接让 typeclass 推导，不在条目中写 local instance 或重复 shiftIso。 |
| Bimodule/TensorProduct/Triangulated.lean | Tensor.mapKShiftIso、mapKCommShiftIso | reuse_existing | A（U0） | U0 的输出 max carrier；I0 CommShift/IsTriangulated | 入口是 Tensor.dgFunctor N 的全局实例；禁止在下游临时定义 shift comparison。 |
| Bimodule/Shift.lean | internalHomShiftIso、Tensor.shiftIso | promote | B | InternalHom 部分 U1；Tensor 部分 U0；无 local instance | 用这两个 sign-free comparison 作为所有 shift 证明的唯一来源；禁止按条目再造 sign/cast 版本。 |
| Bimodule/TensorProduct/Unit.lean | regularEvaluation、regularCoevaluation、regularTensorIso | promote | A | A/B carriers 可独立；regular module forces the module/bimodule carrier to be `w`, so `N : DGBimodule.{u,w,w,x} A B`; I0 Iso 数据 | 入口 Tensor.regularTensorIso；禁止把 unit 证明写成 ad-hoc eqToIso 或另选 regular object。 |
| Bimodule/ChangeOfRings.lean | ChangeOfRings.extension、restriction、`extensionUlift`、`restrictionUlift`、restrictionTensorIso、evalOneIso | promote | A | `extension`/`restriction` 保留 literal regular carrier 的 U0 max-target owner：`A` 的 carrier 为 `a`，`B` 为 `max a b`，bimodule carrier 为 `max a b`。对于真正异构的 `A : a`、`B : b`，显式 `extensionUlift`/`restrictionUlift` 使用 `DifferentialGradedModule.ulift` 把 regular/restricted module 搬到 `max a b`；这不是隐式 coercion。regular-object evaluation/tensor bridges use the A-anchored `{u,w,w,x}` owner. | BaseChange and derived restriction import the max-target extension/restriction owner; genuinely heterogeneous consumers import the explicit Ulift bridges. Do not duplicate left actions, evaluation, or coevaluation, and do not claim arbitrary target carriers without choosing `extensionUlift`/`restrictionUlift`. |
| Bimodule/OfLeft.lean | ofLeft、ofLeftFunctor、ofLeftEnvelopingHom、ofLeft_toLeftModule | promote | B | A 与 base DGA 在 u、模块 carrier v；`LeftAction.toBimodule` requires the module carrier `max u u = u`, so it does not cover an arbitrary carrier `v`. The ground-factor contraction is therefore the explicit bridge owner. An A-carrier generalization still needs a named ULift/contraction owner and must not be faked by casts; I1 仅 CommRing R. | 把左模块包装成 (A,R)-bimodule 时用 ofLeft/ofLeftFunctor；一般下游只消费其 spec/apply API，禁止手写 base-ring right action、复制 contraction 或暴露 ULift 实现。 |
| Bimodule/DegreeZero.lean | DegreeZero.ofBimodule、ofBimoduleFunctor、ofBimoduleZeroIso | reuse_existing | B | U2：ordinary algebra carriers uA/uB，module carrier max uA uB；I0 | ordinary derived specialization 只通过 ofBimodule/zeroIso；禁止重新实现 single complex 或 pureAction。 |
| Bimodule/TensorProduct/Algebra.lean | Tensor.algebra、algebraRight、algebraLeft | promote | A | U1：A、B、enveloping regular module 同 carrier；I0 regular module | 代数 tensor kernel 的 canonical owner；Derived Composition.AlgebraTensor 只引用它，禁止复制 enveloping regular action。 |
| Bimodule/TensorProduct/Algebra/Composition.lean | AlgebraTensor.tripleBimodule、groundContraction、contraction、bimoduleContraction、contractionOnK | keep_source | B | U1；大量 degree/cast 是具体三重 tensor 实现；I1 无额外 instance | 仅由 Derived.Composition.AlgebraTensor 使用；下游不要直接依赖 contractionSummand/Raw，优先 comparison。 |
| Bimodule/TensorProduct/Composition.lean | Tensor.bimodule、associator、mapCompAssociator、mapKAssociator | promote | B（U1） | 当前 composable A/B/C 全同 carrier；应在 Tensor/GradedHom 泛化后再升 U0；I0 associator | 入口 Tensor.bimodule N N' 与 associator；禁止按括号重建 quotient associator 或 local categorical Iso。 |
| Bimodule/Dual.lean | dual、Dual.dual_toRightModule、Dual.evaluation、comparisonComp、comparisonK | promote | B（U1） | Hom_B(T,B) 继承 concrete InternalHom U1；`dual_toRightModule` 是非定义等的 `[simp]` 结构桥；I0 tensor-Hom adjunction | 22.33.9 及后续用 dual/evaluation；通过 `dual_toRightModule` 搬运底层右模态射，禁止重新写 Hom_B(T,B) 的左右作用和 evaluation。 |
| Bimodule/Dual/Derived.lean | derivedComparison、derivedComparison_isIso_of_compact | keep_source | B（U1） | 依赖 compact/selfExt 与 derived adjunction；I1 compact 假设显式 | 只用 derivedComparison 及其 isIso 判据；不把 Classical.choice 的 compact witness 暴露为公共数据。 |
| Bimodule/SelfExt.lean | leftActionHomotopy、selfExtMap、HasSelfExtComparison、selfExtLinearEquiv | promote | A（U1） | Q 的 Additive/Linear/CommShift 用 I0；cycle representative 由 homologyCycle owner 提供 | Morita/FullyFaithful 的唯一 self-Ext 入口；禁止下游选择 cycle、localize 后再手写 shift map。 |
| Bimodule/PropertyP.lean | PropertyP.Piece、Filtration、HasPropertyP、HasLeftPropertyP | promote | A（full U0；left bridge U1） | Full enveloping Property P allows independent `A : DGA.{u,v}` and `B : DGA.{u,w}` with bimodule carrier `max v w`; `HasLeftPropertyP` keeps only the bimodule/`A` carriers equal and leaves `B` independent. I1 hP remains an explicit Prop hypothesis. | Tensor derived localization uses `HasLeftPropertyP`; full-cell consumers use `HasPropertyP`. Do not hand-write filtrations or install Property P with `letI`. |
| Bimodule/PropertyP/Resolution.lean | PropertyP.Resolution、Resolution.propertyP_obj、Resolution.nonempty | promote | B（full U0） | The concrete resolution data remains owned by the general DG-module structure over the enveloping DGA. The bimodule leaf follows carrier `max v w` and owns the typed existence/property bridges needed by downstream bimodule proofs. | 下游直接 import 此 leaf 并使用 Resolution.nonempty/propertyP_obj；只有需要 general module internals 时才展开到底层 owner，禁止再包 Resolution2。 |
| Bimodule/Diagonal.lean | diagonal、Derived.diagonalObject | reuse_existing | A | U1；由 ChangeOfRings.extension (id) 定义；I0 | Hochschild 直接用 diagonalObject；禁止重新写 regular left/right actions。 |
| Bimodule/Hochschild.lean | Hochschild.CohomologyWith、Cohomology、linearEquivWith、linearEquiv | promote | A（U1） | 系数 M 与 A 同 derived carrier；shifted-Hom transport 显式要求 `e.functor.Additive`、`e.functor.Linear R` 与 `CommShift` | 系数优先的 CohomologyWith 是公共入口；不要把 textbook Ext 包成重复 wrapper 或固定选 resolution。 |

## 2. Derived strict/bifunctor/adjunction 层

| 模块 | 数学 owner / 代表 API | 动作 | 等级 | 参数、实例、宇宙判断 | 下游入口与禁止事项 |
|---|---|---|---|---|---|
| Bimodule/Derived.lean | Derived.Category、Q、homotopyObject、object、fromBimodules、rightDerivedObject、rightDerivedObjectFunctor | promote | A | U0：A/B 与模块 carrier 可独立；Derived.Category 由现有 localization owner 提供；I0 Category/HasZeroMorphisms | Chap22 的派生对象入口统一用 Derived.object 或 rightDerivedObject。禁止在条目中直接拼 Localization.Q、选择 representative 或重建 quotient。 |
| Bimodule/TensorProduct/Derived.lean | Tensor.derivedSourceFunctor、HasDerivedFunctor、derivedFunctor、derivedCounit | promote | A | U0；左派生只要求 source 的 HasDerivedFunctor；I0 LeftDerivedFunctor/Linear/CommShift | 先用 derivedFunctor 与 derivedCounit，再用 computes/iso API；禁止按一个 resolution 另造 derived tensor。 |
| Bimodule/InternalHom/Derived.lean | InternalHom.Derived.derivedSourceFunctor、derivedFunctor、derivedUnit | promote | A | A/B carriers and the module carrier are independent (`DGBimodule.{u,v,w,x}`); the regular-object specialization below intentionally fixes `v = w`; I0 RightDerivedFunctor/Linear/CommShift/Triangulated | RHom 入口是 derivedFunctor/derivedUnit。不要用 ULift、显式 universe pin 或局部 letI 伪造缺失的 regular-object API。 |
| Bimodule/TensorHom/Derived.lean | TensorHom.Derived.derivedPair、derivedAdjunction、derivedHomEquiv、derivedHomLinearEquiv | promote | A | strict/derived family API keeps independent algebra carriers and a shared module carrier; `Parametrized` exposes the bundled adjunction; I0 Adjunction/Linear | 下游优先 derivedAdjunction 或 derivedHomEquiv；禁止展开 pair 的 component 或手写三角恒等式。 |
| CategoryTheory/Shift/ShiftedHom/Adjunction.lean | `Adjunction.shiftedHomEquiv`、`Adjunction.shiftedHomLinearEquiv` | reuse_existing | A | The generic shifted-Hom adjunction equivalences are the sole owner; derived tensor-Hom code calls them through `derivedAdjunction N` without a fixed-parameter alias. | For a derived bimodule `N`, use `(derivedAdjunction N).shiftedHomEquiv M P n` or its linear form; do not add a staging wrapper. |
| Bimodule/TensorProduct/Derived/Naturality.lean | derivedSourceMap、derivedSourceIso、derivedNatTrans、derivedBimoduleFunctor、derivedNatIso | reuse_existing | A（U0） | U0；自然性沿 quasiIso 的 MorphismProperty 传递；I0 Additive/Linear parameter functor | comparison 与 base-change proofs use `derivedNatTrans` or the bundled `derivedBimoduleFunctor`; use `derivedSourceMap` only before total derivation. Do not recreate one natural transformation per map. |
| Bimodule/InternalHom/Derived/Naturality.lean | derivedSourceMap、derivedSourceIso、derivedNatTrans、derivedBimoduleFunctor、derivedNatIso | reuse_existing | A | independent algebra/module carriers; `derivedSourceMap` and `derivedNatTrans` are contravariant in the bimodule source; I0 Additive/Linear | Use the canonical contravariant direction and the bundled parameter functor; do not create an opposite functor merely to reverse a statement locally. |
| Bimodule/TensorHom/Derived/Naturality.lean | derivedHomEquiv_naturality_middle、derivedHomEquiv_symm_naturality_middle、linear companions、precomp_eq_conjugateEquiv | reuse_existing | A（U1） | U1；the middle-variable formulas identify tensor covariance with internal-Hom contravariance; I0 Adjunction/Linear | Consume the forward/symm middle-naturality theorem or the mate identity. Do not copy Hom-complex sign calculations or refer to nonexistent derived-adjunction naturality wrappers. |
| Bimodule/TensorProduct/Derived/Bifunctor.lean | derivedBifunctor、derivedBifunctorFactors、derivedBifunctorObjIso | promote | A（U0） | U0 参数化派生张量；`derivedBifunctorFactors` 是 strict-image bridge，`derivedBifunctorObjIso` 是对象级入口；I0 Bifunctor/Linear | 多变量派生张量统一入口。下游先取 derivedBifunctor，再用 factors/ObjIso；禁止把参数化 functor 降成局部 lift。 |
| Bimodule/InternalHom/Derived/Bifunctor.lean | derivedBifunctor、derivedBifunctorFactors、derivedBifunctorObjIso（反变第一变量） | promote | A | independent algebra/module carriers; first variable contravariant and second covariant are expressed in the type; I0 Bifunctor/Linear | RHom 参数化 functor 直接用该 owner；禁止把反变方向隐藏在 equality cast 或 local notation 中。 |
| Bimodule/TensorHom/Derived/Parametrized.lean | strictParametrizedAdjunction、parametrizedAdjunction、adjunction、homEquiv、homLinearEquiv | promote | A（U1） | U1；参数对象通过 bundled functor 传递，避免重复显式 carrier；I0 Adjunction/Linear | 需要固定参数时用 strictParametrizedAdjunction；一般下游用 parametrizedAdjunction。任意 derived bimodule 的 shifted-Hom 接口直接写 `(adjunction K).shiftedHomEquiv M P n` 或 linear companion；禁止再建无 consumer 的 exact-interface wrapper。 |
| Bimodule/TensorProduct/Derived/Unit.lean | derivedCounit_regular_isIso、regularObjectIso | promote | A | A/B carriers independent; regular object forces `N : DGBimodule.{u,w,w,x} A B`; I0 IsIso | Use `regularObjectIso` to identify the derived tensor image of the regular object with `rightDerivedObject`; do not rebuild it with `eqToIso` or a chosen resolution. |
| Bimodule/TensorProduct/Derived/Unit/Naturality.lean | regularObjectIso_naturality、regularObjectIso_inv_naturality | reuse_existing | A | A-anchored mixed universe boundary; the comparison is natural in the bimodule parameter; I0 | These are the canonical forward/inverse squares reserved for future BaseChange/Morita parameter-naturality consumers. When used, consume the square directly; do not unfold the construction of `regularObjectIso`. |
| Bimodule/TensorProduct/Derived/Localization.lean | derivedCounit_isIso_of_inverts、derivedSourceFunctor_isInvertedBy_of_hasLeftPropertyP、computesAt_of_hasLeftPropertyP、derivedCounit_isIso_of_hasLeftPropertyP | promote | A（通用判据 U0；property-P bridge left-carrier boundary） | `derivedCounit_isIso_of_inverts` keeps independent source/bimodule/A/B universes. The Property-P bridges use `N : DGBimodule.{u,v,v,w} A B`: the bimodule carrier agrees with the `A` carrier, while the right DGA and source-module carrier remain independent. The hypothesis is explicit, never a synthetic instance. | First use the U0 inversion criterion; with hP use the short left bridge. K-flat composition remains in `Derived.Composition.KFlat`, not this leaf. |
| Bimodule/InternalHom/Derived/Localization.lean | derivedUnit_isIso_of_inverts、derivedFunctorIsoLiftOfInverts、derivedSourceFunctor_isInvertedBy_of_kProjective、derivedUnit_isIso_of_kProjective、derivedUnit_isIso_of_hasPropertyP | promote | A | generic inversion criteria are carrier-independent; the K-projective/Property-P specializations retain their explicit model boundary; I1 | RHom 的模型替换只通过 unit 判据；Property-I resolution API 在 `Derived.Resolution`，禁止在 statement 中暴露 K-injective 代表的 Classical.choice。 |
| Bimodule/TensorProduct/Derived/FullyFaithful.lean | regularSelfExtMap、isFullyFaithfulOnSelfShifts_iff、regularSelfExtMap_bijective、map_bijective_of_*、fullyFaithful | promote | A（U1） | regular self-extension 继承 U1；compactness/self-extension comparison are explicit Prop hypotheses; I0 FullyFaithful | Use the self-shift criterion for intermediate arguments and `fullyFaithful` for the bundled endpoint; do not recompute endomorphisms of the regular object. |
| Bimodule/TensorProduct/Derived/Composition.lean | removed compatibility aggregation；formerly imported Basic/AlgebraTensor/GroundTensor/KFlat | remove | D | 无独立 owner、无新声明、无仓内 consumer | 直接 import 所需的 Basic、AlgebraTensor、GroundTensor 或 KFlat 窄叶；不要恢复无声明的聚合路径。 |
| Bimodule/TensorProduct/Derived/Composition/Basic.lean | ordinaryComparison、compositeCounit、comparison、comparisonIso、RepresentsComposite、ComputesEverywhere/After | promote | A（U1） | composable triple 当前 same-carrier；comparison 只要求两侧 computes 条件；I0 Iso/Linear | 复合派生张量的 canonical comparison owner。先调用 comparisonIso，再用 RepresentsComposite；禁止为每一对三元组手写 associator-counit。 |
| Bimodule/TensorProduct/Derived/Composition/AlgebraTensor.lean | AlgebraTensor.comparison、comparison_fac、existsComposite_of_comparison、representsComposite_of_comparison | keep_source | B（U1） | the derived leaf owns only the comparison and representation criteria; triple-tensor/contraction data belongs to the underived `TensorProduct/Algebra/Composition` owner | Use the general `Basic.comparisonIso` when no algebra-tensor specialization is needed. Do not re-export raw contraction data from this leaf. |
| Bimodule/TensorProduct/Derived/Composition/GroundTensor.lean | GroundTensor.algebra、comparison、RepresentsDerived、existsComposite | promote | B（U1） | the ground-ring monoidal model has `R` and the DGAs in one universe because the current `ModuleCat` derived-tensor owner is universe-aligned; this is an explicit infrastructure boundary, not a hidden local instance | Import this narrow leaf when a ground-ring comparison is needed. Use `GroundTensor.comparison` and `GroundTensor.RepresentsDerived` as the reusable criterion, then `existsComposite`; do not rebuild the derived-tensor counit or install a local monoidal instance. |
| Bimodule/TensorProduct/Derived/Composition/KFlat.lean | GroundTensor.representsDerived_of_isKFlat、AlgebraTensor.comparison_isIso_of_isKFlat、existsComposite_of_isKFlat、representsComposite_of_isKFlat | reuse_existing | B（U1） | K-flatness of the target DGA `hC` is the sole explicit Prop hypothesis; the composition carrier boundary is inherited from the two comparison owners | Use the `RepresentsDerived`/`RepresentsComposite` criteria or the explicit existence theorem; do not install K-flatness locally or expose a chosen composite witness. |
| Bimodule/TensorProduct/Derived/DegreeZero.lean | ordinaryDerivedFunctor and its Linear/CommShift/IsTriangulated instances | reuse_existing | B（U2） | ordinary algebra carriers `uA/uB`, source carrier `v`, and bimodule carrier `w` are independent; target carrier is `max v w` | The derived degree-zero entry is `ordinaryDerivedFunctor`; strict `DegreeZero.ofBimoduleZeroIso` remains in the strict owner. Do not cast complexes into ordinary derived categories by hand. |
| Bimodule/InternalHom/Derived/Resolution.lean | KInjective.computesAt/unitIso/replacementIso、PropertyI.computesAt/unitIso、Resolution.replacement/modelIso/comparisonIso | promote | A（U1；SameCarrier） | `PropertyI` currently fixes `B` and the target/module carrier in `v`, hence `T : DGBimodule.{u,v,w,v}`; this is a concrete model boundary, not a missing typeclass. I0 Resolution/Linear | Use `Resolution.modelIso` for a bundled resolution and `KInjective.replacementIso` for an explicit quasi-isomorphic target; mixed-carrier arguments should use the resolution-independent `InternalHom.Derived` owners. |
| Bimodule/InternalHom/Derived/Resolution/Naturality.lean | modelIso_hom_naturality_target/source、modelIso_inv_naturality_target/source | promote | A（U1） | consumes the shared bundled `PropertyI.Resolution.Map`; that map type and its category laws remain owned by the DG-module leaf | These four squares are the resolution-model naturality entry points; do not redefine resolution maps or their composition laws in the bimodule layer. |
| Bimodule/InternalHom/Derived/Cohomology.lean | homotopyLinearEquiv、derivedLinearEquiv、resolutionLinearEquiv | promote | A（U1） | Homology carrier 与 source 同 U1；I0 Linear/ShiftedHom | 余链/同调语句优先 derivedLinearEquiv；resolutionLinearEquiv 仅作模型桥；禁止把 cohomology representative 当公共数据。 |
| Bimodule/InternalHom/Derived/Cohomology/Representability.lean | linearEquiv、uliftIso、`uliftIso_naturality_target`、uliftBifunctor、shiftedHomBifunctor、uliftBifunctorIso | promote | A（A-anchored） | `A : {u,w}`, `B : {u,x}`, `T : DGBimodule.{u,w,w,x}`; output module universe is `max (max u (w + 1)) x`. ULift is hidden by `linearEquiv`; `ulift*` is the explicit functorial layer. | 新证明优先 `linearEquiv` 或 `shiftedHomBifunctor`; target naturality uses the named bridge (source naturality remains `uliftIso_naturality_source`). Do not expose nested ULift in source-facing statements or rebuild the regular comparison. |
| Bimodule/InternalHom/Derived/Cohomology/Resolution.lean | `Resolution.iso`、`Resolution.linearEquiv`、`Resolution.comparisonIso` 及自然性 | promote | B（U1；SameCarrier） | 具体 resolution 之间的比较；`PropertyI` 使 `B`、目标模块和 bimodule 右载体同处 `v`；依赖 bundled Resolution.Map；I0 Linear | 同载体模型证明可直接消费这些 comparison；mixed-carrier 证明优先 root `Cohomology.linearEquiv`/`uliftIso`/`uliftBifunctorIso`，不在此叶子添加 ad-hoc cast。 |

### 2.1 Remaining boundaries (有意保留)

The core strict/derived InternalHom and TensorHom owners now support independent algebra
carriers with an explicit shared module carrier.  The current regular-object tensor-unit owner
fixes that carrier, so the reusable representability API is intentionally A-anchored at
`DGBimodule.{u,w,w,x}` and lifts its output to
`max (max u (w + 1)) x`.  Property-I resolution and the SelfExt/FullyFaithful chain still
have narrower same-carrier owners.  These are mathematical/model boundaries, not reasons to
add local `letI`, `ULift` casts, or chapter-specific aliases.

Property-P 的 `HasLeftPropertyP` 不是模块载体边界的反例：它只要求左侧底层模块的
载体与 `A` 一致，右侧代数载体仍可独立；完整 enveloping `HasPropertyP` 则按
`max v w` 承载其 regular cells。

Fixed-right derived tensor has a separate categorical boundary: the representative-to-derived
source comparison `DerivedTensor.Right.sourceFunctorIso` uses the symmetry of the ambient
monoidal category.  Consequently `Model.counitOf` and its compatibility/comparison family
carry `[SymmetricCategory C]`, while the representative-level `sourceIso`, `counit`, and
`rightRepIso` remain available without that assumption.  This keeps the typeclass requirement
at the first API that mathematically needs it instead of polluting the whole fixed-right layer.

通用线性对象的宇宙运输由 `ReasLib.Algebra.Module.ULift` 负责，入口是
`LinearMap.ulift` 与 `LinearEquiv.ulift`；源、目标 lift level 可以独立选择，故同时覆盖
common-level 与 asymmetric-level 比较。ShiftedHom、伴随和 Representability 叶子只消费
这些 owner，不再定义同义的 `ShiftedHom.ulift*` 包装。尚缺的是更高层的
`DifferentialGradedBimodule.ulift` 以及 quasi-isomorphism、homotopy/derived functor、
shift/homology compatibility。后续若要把 regular-object API 推广到任意 bimodule
carrier，应先补这条共享 strict/derived `ULift` 链，再迁移 tensor-unit comparison、
naturality、Property-I 和 FullyFaithful 闭包；不能只在某个条目加显式 universe
参数、局部 notation 或重复的 same-carrier abbrev。

当 `ModuleCat` 函子已经落在包含 lift level 的共同宇宙时，类别层的消去由
`ModuleCat.uliftFunctorTrivial` 统一拥有；消费方通过 `Functor.isoWhiskerLeft` 与
`rightUnitor` 组合，不再为每个函子建立 `CollapseIso` 别名。0CS5 的
`InternalHom.Derived.Cohomology.uliftIso` 是三段 canonical comparison
(`representableUliftIso`、`adjunctionUliftIso`、`regularObjectUliftIso`) 与这一基础 identity
owner 的组合。

## Validation snapshot

根 owner、strict/derived Tensor、InternalHom、TensorHom、OfLeft、Dual、Hochschild
及 Morita 相关叶子已在隔离 overlay 中按依赖顺序逐个检查；本轮对 `stacks_project/Chap22`
的 156 个 Lean 文件全部串行 raw-check 通过（含一次修复后全量复跑）。
宇宙扫描只剩 U0/U1/U2/U3 约定中的合法形状，Bimodule 树没有反向章节 import 或
未说明的 local instance/notation。输出中的 `sorry`/axiom 警告是已有的
Prop-law proof debt。并行工作树中的旧 `.olean` 仍可能报告三宇宙 arity；结论以按
依赖顺序重建的 overlay 为准。本轮没有运行 `lake build`。
