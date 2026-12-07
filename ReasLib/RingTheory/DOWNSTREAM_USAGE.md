# RingTheory Shared Library — 下游使用指南

## 原则

下游章节（Chap15, Chap26, Chap29等）应**直接import shared lib**，不再通过Chap10 source files间接获取API。

## Import 示例

```lean
-- 需要Cohen-Macaulay理论（包括Serre条件、depth、CM module）
import ReasLib.RingTheory.CohenMacaulay.Ring

-- 需要有限变量多项式环上的 locally Cohen-Macaulay 模块基变换
import ReasLib.RingTheory.CohenMacaulay.Module.Polynomial

-- 需要沿满射环同态提升 monic 多项式，或在局部环中提升剩余域多项式
import ReasLib.RingTheory.Polynomial.Lifting
import ReasLib.RingTheory.Polynomial.Local

-- 需要 monic `AdjoinRoot` 的局部性、最大理想映射或剩余域模型
import ReasLib.RingTheory.LocalRing.AdjoinRoot

-- 需要 Cohen-Macaulay 环在有限变量多项式扩张下保持 Cohen-Macaulay
import ReasLib.RingTheory.CohenMacaulay.Polynomial

-- 需要拆分或重组 regular sequence 的前缀与 quotient tail
import ReasLib.RingTheory.Sequence.Regularity.Append

-- 需要 regular sequence 任意前缀商的 Krull dimension 公式
import ReasLib.RingTheory.KrullDimension.RegularSequence

-- 需要比较可置换 regular sequence、ordered sublist 与多项式坐标序列
import ReasLib.RingTheory.Sequence.Regularity.Permutable

-- 需要模块 support、support dimension、localization 或 quotient support
import ReasLib.RingTheory.Module.Support

-- 需要仿射谱上的 Cohen-Macaulay locus 及其域上有限型开性
import ReasLib.RingTheory.CohenMacaulay.Locus

-- 需要 residue-field fiber 的 Cohen-Macaulay locus、精确维数 stratum、开性或 fiberwise density
import ReasLib.RingTheory.CohenMacaulay.Fiber.Locus

-- 需要 Cohen-Macaulay residue-field fiber 在域扩张或一般 tensor base change 下的比较
import ReasLib.RingTheory.CohenMacaulay.Fiber.FieldExtension
import ReasLib.RingTheory.CohenMacaulay.Fiber.BaseChange

-- `Module.CohenMacaulay.localizationAtPrime_iff_tensorProduct_fieldExtension`
-- 适用于有限型 S；`..._essFiniteType` 适用于 essentially finite type 的 K 与 Noetherian S。

-- 需要有限型域扩张张量积的 Cohen--Macaulay owner
import ReasLib.RingTheory.CohenMacaulay.TensorProduct.FieldExtension

-- 需要正规环 / Nagata环
import ReasLib.RingTheory.Normal.Ring
import ReasLib.RingTheory.Normal.Nagata

-- 需要平坦代数诱导的总商环 algebra map
import ReasLib.RingTheory.Localization.TotalQuotient.Algebra

-- 需要同一分式域中的两个子环、其交、canonical tensor comparison 或 DVR 判据
import ReasLib.RingTheory.Localization.FractionRing.SubringPair.Valuation

-- 需要有限个同一分式域子环的交、pairwise tensor comparison 或一维 glueing 的环论结论
import ReasLib.RingTheory.Localization.FractionRing.SubringFamily

-- 需要半局部一维整环在分式域中的 integral closure 结论
import ReasLib.RingTheory.Localization.FractionRing.IntegralClosure

-- 需要在有限个共有分式域的一维半局部整环中同时选择 Jacobson-radical denominator
import ReasLib.RingTheory.Localization.FractionRing.Jacobson

-- 需要 normalization quotient、δ-invariant，或沿 henselization / completion 的 normalization base change
import ReasLib.RingTheory.Normalization
import ReasLib.RingTheory.Normalization.BaseChange.Henselian

-- 需要完备局部环 / Cohen环
import ReasLib.RingTheory.Completion.LocalRing
import ReasLib.RingTheory.Completion.CohenRing

-- 需要一维 Noetherian 局部环的 minimal-prime-localization product、幂或 integral-image 判据
import ReasLib.RingTheory.LocalRing.DimensionOne.MinimalPrime

-- 需要有限局部代数的闭点收缩、最大谱有限性或其 residue-field finiteness bridge
import ReasLib.RingTheory.LocalRing.Finite

-- 需要有限型一维局部 domain 映射在分式域有限时的 semilocality
import ReasLib.RingTheory.LocalRing.FiniteType.Semilocal

-- 需要一维局部 domain 的有限分式域扩张的闭纤维 prime / residue-field API
import ReasLib.RingTheory.LocalRing.FiniteType.ClosedFiber

-- 需要把最大理想限制到某个 ideal 上方，或将有限局部代数的最大谱改写成闭纤维
import ReasLib.RingTheory.Spectrum.Maximal.Over

-- 需要 proper ideal、maximal-ideal-contained ideal 或 singleton maximal-ideal quotient 的局部环结构
import ReasLib.RingTheory.LocalRing.Quotient

-- 需要 compatible quotient 所诱导的 local ring homomorphism
import ReasLib.RingTheory.RingHom.Local.Quotient

-- 需要 compatible local quotient 间 residue-field map 的双射性
import ReasLib.RingTheory.LocalRing.ResidueField.Quotient

-- 需要把 maximal ideal 的 quotient 直接识别为其 ideal residue field
import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal

-- 需要任意 prime ideal 的 residue field 与其 quotient ring 的 residue field / trdeg 比较
import ReasLib.RingTheory.Ideal.ResidueField.Quotient

-- 需要把 finite list 的前缀 quotient 与映射后的后缀 quotient 合并为单次 quotient
import ReasLib.RingTheory.Ideal.Quotient.List

-- 需要 finite family 的首项 ideal 或 quotient tail（不需要 local-ring 假设）
import ReasLib.RingTheory.Ideal.Quotient.Head

-- 需要局部 parameter family 的 head quotient tail 或其 maximal-ideal generation
import ReasLib.RingTheory.RegularLocalRing.Parameters.HeadQuotient

-- 需要 regular system of parameters 的 head quotient regularity / dimension 结论
import ReasLib.RingTheory.RegularLocalRing.Parameters.HeadQuotient.Regular

-- 需要有限变量多项式环的首变量赋值、尾变量嵌入或其复合 substitution
import ReasLib.RingTheory.MvPolynomial.Fin

-- 需要 Noetherian 局部环的 regular-local / finite-global-dimension 判据
import ReasLib.RingTheory.GlobalDimension.RegularLocal

-- 典型 owner API：`IsRegularLocalRing.iff_isFiniteGlobalDimensionRing`,
-- `IsRegularLocalRing.localizationAtPrime`,
-- `IsFiniteGlobalDimensionRing.globalDimension_eq_ringKrullDim`。

-- 需要将 `MvPolynomial (Fin (n + 1)) A / (X 0)` 规范识别为
-- `MvPolynomial (Fin n) A`
import ReasLib.RingTheory.MvPolynomial.Quotient

-- 需要有限变量的 homogenization / dehomogenization、齐次重建，或其 quotient chart
import ReasLib.RingTheory.MvPolynomial.Homogenization

-- 需要将多元多项式环在系数 `C f` 处局部化，识别为系数局部化上的多项式环
import ReasLib.RingTheory.MvPolynomial.Localization

-- `awayCAlgEquiv` 给出 chart equivalence；给定 presentation `π` 时，
-- `presentationAway π f` 直接给出其 localized chart map，且
-- `presentationAway_comp_C` 标识其完整 coefficient component

-- 需要让 `LocalizedModule.Away (C f) N` 在归一化 chart `A_f[σ]` 上成为 module，
-- 或需要 `A_f → A_f[σ]` / `A[σ] → A_f[σ]` 的 scalar tower
import ReasLib.RingTheory.MvPolynomial.Localization.Module

-- 还需要将 `Localization.Away (MvPolynomial.C f)` 当作
-- `Localization.Away f`-algebra使用，或自动获得系数局部化 module action 与
-- `A → Localization.Away f → Localization.Away (MvPolynomial.C f)` / normalized-chart
-- scalar tower 时，显式启用这一非全局 scoped bundle
open scoped MvPolynomial.Localization

-- 需要 henselization 或 strict henselization 与 proper quotient 的相容性
import ReasLib.RingTheory.Henselian.Henselization.Quotient
import ReasLib.RingTheory.Henselian.StrictHenselization.Quotient

-- 需要 Noetherian I-adic completion 的平坦性或 Jacobson 条件下的忠实平坦性
import ReasLib.RingTheory.Completion.Flat
import ReasLib.RingTheory.Completion.FaithfullyFlat

-- 需要 I-adic completion 的有限 stage evaluation 与 quotient transition 相容
import ReasLib.RingTheory.AdicCompletion.Evaluation

-- 需要 quotient ring 的 prime-spectrum 零点集同胚、点值计算或维数公式
import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum

-- 需要 flat ring map 的 closed-point faithful-flatness criterion
import ReasLib.RingTheory.RingHom.FaithfullyFlat

-- 需要固定底环上的 faithfully-flat filtered-colimit closure
import ReasLib.RingTheory.RingHom.FaithfullyFlat.FilteredColimit

-- 需要固定底环上的 flat filtered-colimit bridge
import ReasLib.RingTheory.RingHom.Flat.FilteredColimit

-- 需要Hensel化
import ReasLib.RingTheory.Henselian.StrictHenselian

-- 需要局部自由模
import ReasLib.RingTheory.Flatness.LocallyFree

-- 需要 finite projective module 的 owner、scalar extension 或 descent
import ReasLib.RingTheory.Finiteness.Projective

-- 需要可分扩张
import ReasLib.FieldTheory.Separable.Generated

-- 需要essentially finite presentation
import ReasLib.RingTheory.EssentialFiniteness

-- 需要几何正规性的域扩张测试族（只 import 该 leaf 即可）
import ReasLib.RingTheory.Normal.GeometricallyNormal.FieldTests

-- Field-test 入口：`Algebra.IsGeometricallyNormal.fieldTensorTests_tfae`、
-- `forall_isNormalRing_tensorProduct_iff_finitePurelyInseparable`，以及
-- `iff_forall_isNormalRing_tensorProduct_finitePurelyInseparable`、
-- `iff_forall_isNormalRing_tensorProduct_essFiniteType`、
-- `iff_isNormalRing_tensorProduct_perfectClosure`；任意 universe 的 field base change
-- 使用 `Algebra.IsGeometricallyNormal.tensorProduct_isNormalRing`。

-- 需要几何正规因子与正规因子的 tensor 正规性（单独 import 此 leaf）
import ReasLib.RingTheory.Normal.GeometricallyNormal.TensorProduct

-- Tensor-normality 入口：`Algebra.TensorProduct.isNormalRing_of_isGeometricallyNormal_left`
-- 及其对称的 `_right` bridge。

-- 需要代数在指定 target prime 附近有限表示
import ReasLib.RingTheory.EssentialFiniteness.AtPrime

-- 需要右侧不变的张量积 algebra map 及其计算公式
import ReasLib.RingTheory.Algebra.TensorProduct

-- 需要 epic algebra 的同态唯一性或任意 tensor base change 仍 epic
import ReasLib.RingTheory.Algebra.IsEpi

-- 需要 epic algebra 在谱与剩余域上的结论
import ReasLib.RingTheory.Algebra.IsEpi.ResidueField

-- `Algebra.IsEpi.specComap_injective` 给谱映射的单射；需要将该性质传给任意 target
-- prime、构造剩余域等价或改用带名字的收缩 prime 时，先取
-- `Algebra.IsEpi.ResidueField.mapsBijective`，再使用
-- `RingHom.ResidueField.MapsBijective` 的 pointwise API。

-- 只需要满射左侧张量基变换给出的 raw fiber order isomorphism / fiber height 时
import ReasLib.RingTheory.Algebra.TensorProduct.Surjective

-- 只需要右取向张量积的平坦性或 Noetherian 性时，直接引入对应 leaf
import ReasLib.RingTheory.Algebra.TensorProduct.Flat
import ReasLib.RingTheory.Algebra.TensorProduct.Noetherian

-- 需要张量积的单射、约化或几何约化右因子结论时，直接引入对应 leaf
import ReasLib.RingTheory.Algebra.TensorProduct.Reduced

-- 需要 localization 的理想商与 source quotient localization 的比较
import ReasLib.RingTheory.Localization.Ideal

-- 需要比较 residue-field fiber 与 principal localization，直接引入最窄 leaf
import ReasLib.RingTheory.RingHom.Fiber.Localization

-- 需要将 canonical fiber prime 的剩余域直接识别为原 target prime 的剩余域
import ReasLib.RingTheory.RingHom.Fiber.ResidueFieldAtPrime

-- 需要 maximal residue-field fiber 的 quotient presentation，或将 fiber tensor module
-- 直接识别为 `M / mS M`
import ReasLib.RingTheory.RingHom.Fiber.Quotient
open scoped Ideal.Fiber.Quotient

-- 需要局部完全交在域代数同构或有限 principal-open cover 下的 transport/gluing
import ReasLib.RingTheory.CompleteIntersection.OverField.Locality

-- 需要 Koszul-regular ideal 的 principal-open 定义或有限生成结论
import ReasLib.RingTheory.Ideal.KoszulRegular

-- 需要 Koszul-regular ideal 的 faithfully-flat descent
import ReasLib.RingTheory.Ideal.KoszulRegular.FaithfullyFlat

-- 需要沿 ring equivalence 传输 Koszul-regular ideal
import ReasLib.RingTheory.Ideal.KoszulRegular.Equiv

-- 需要 regular/H1-regular ideal 的 principal-open 定义或 Koszul 到 H1 的桥
import ReasLib.RingTheory.Ideal.Regularity

-- 需要 H1-regular ideal 的 faithfully-flat descent
import ReasLib.RingTheory.Ideal.Regularity.FaithfullyFlat

-- 需要由有限 projective dimension 和有限局部自由 cotangent module 判定 regular ideal
import ReasLib.RingTheory.Ideal.Regularity.ProjectiveDimension

-- 需要 quasi-regular ideal 的 principal-open 定义，或 H1/Koszul 到 quasi 的桥
import ReasLib.RingTheory.Ideal.QuasiRegular

-- 需要 quasi-regular ideal 的 cotangent module 为 finite projective
import ReasLib.RingTheory.Ideal.QuasiRegular.Cotangent

-- 需要 quasi-regular ideal 的 faithfully-flat descent
import ReasLib.RingTheory.Ideal.QuasiRegular.FaithfullyFlat

-- 需要 I-adic associated graded ring、其 homogeneous pieces 或 associated graded module
import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic

-- 需要 I-adic separated quotient ring/module 及其规范 module、scalar-tower instances
import ReasLib.RingTheory.Ideal.Adic.SeparatedQuotient

-- 需要任意 module 上 finite sequence 的 quasi-regular comparison map
import ReasLib.RingTheory.Sequence.QuasiRegular.Basic

-- 需要 regular、Koszul-regular 或 H1-regular sequence 推出 quasi-regular
import ReasLib.RingTheory.Sequence.QuasiRegular.Regularity

-- 需要 quasi-regularity 在 adic separated quotient 下的不变性
import ReasLib.RingTheory.Sequence.QuasiRegular.Adic

-- 需要在 quotient-Rees ring presentation 和 module-valued presentation 间转换
import ReasLib.RingTheory.Sequence.QuasiRegular.Comparison

-- 需要任意 ring hom 的 local-complete-intersection owner
import ReasLib.RingTheory.CompleteIntersection.Local.RingHom

-- 需要 syntomic 当且仅当 flat local complete intersection
import ReasLib.RingTheory.RingHom.Syntomic.LocalCompleteIntersection

-- 需要 relative global complete intersection 推出 syntomic 的桥
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Syntomic

-- 需要 syntomic map 的 relative-global-CI principal-open cover
import ReasLib.RingTheory.RingHom.Syntomic.Cover

-- 需要将 quotient 上的 relative-global CI 或 syntomic cover 提升到底环
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.QuotientLift

-- 需要固定 presentation 的 source prime、局部环或局部化关系
import ReasLib.RingTheory.Extension.Presentation.Localization

-- 需要 relative-GCI presentation 的局部正则关系列、前缀商平坦性或 canonical cotangent basis
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local

-- 需要 relative global complete intersection 的 ring-hom 或 prime-neighbourhood 表述
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.RingHom

-- 需要 relative global complete intersections 或 syntomic maps 的复合稳定性
import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Composition
import ReasLib.RingTheory.RingHom.Syntomic.Composition

-- 需要把 fiber-localization equivalence 升级为局部完全交性质的双向比较
import ReasLib.RingTheory.RingHom.Fiber.Localization.CompleteIntersection

-- 需要指定目标 prime 的 canonical local fiber 为完全交的条件
import ReasLib.RingTheory.RingHom.Fiber.Local.CompleteIntersection

-- 需要 syntomic 的 tensor base change、faithfully flat descent 或 principal-open target locality
import ReasLib.RingTheory.RingHom.Syntomic.BaseChange
import ReasLib.RingTheory.RingHom.Syntomic.Localization
import ReasLib.RingTheory.RingHom.Syntomic.Properties

-- 需要从 smooth ring map 或 smooth algebra 得到 syntomicity
import ReasLib.RingTheory.RingHom.Syntomic.Smooth

-- 需要任意 ring hom 在目标 prime 的有限表示或平坦性条件
import ReasLib.RingTheory.RingHom.Local.AtPrime

-- 需要 syntomicity 在目标 prime 的邻域判据
import ReasLib.RingTheory.RingHom.Syntomic.AtPrime

-- 需要沿 lying-over primes 的 canonical residue-field algebra 或 scalar-tower bridge
import ReasLib.RingTheory.LocalRing.ResidueField.Map

-- 需要有限局部环族的 compatible-residue wedge、其 presentation 或 IsWedgeOf 条件
import ReasLib.RingTheory.LocalRing.Wedge.Basic

-- 需要将 tensor-product base change 后的 residue-field fiber 识别为原 fiber 的 scalar extension
import ReasLib.RingTheory.RingHom.Fiber.BaseChange

-- 需要 syntomic ring map 的定义、投影或 tensor-product base-change stability
import ReasLib.RingTheory.RingHom.Syntomic

-- 需要有限自由 ring hom 的统一 map-level predicate
import ReasLib.RingTheory.FiniteFree

-- 需要 monic polynomial 的 syntomic、有限自由、faithfully-flat splitting extension
import ReasLib.RingTheory.Polynomial.Splitting

-- 需要沿代数同构传输 ideal cotangent module
import ReasLib.RingTheory.Ideal.Cotangent.Equiv

-- 需要 ideal cotangent module 与 prime localization 的 cotangent space 比较
import ReasLib.RingTheory.Ideal.Cotangent.Localization

-- 需要多元多项式环的平坦系数扩张
import ReasLib.RingTheory.Polynomial.Flat

-- 需要任意有限 presentation 的 Jacobian data 或 Jacobian minor ideal
import ReasLib.RingTheory.Smooth.Standard

-- 需要奇异 ideal 在任意 target ring 的像，或有限表示 resolution-at-prime 条件
import ReasLib.RingTheory.Smooth.SingularLocus
import ReasLib.RingTheory.Smooth.Resolution

-- 需要 relative-GCI presentation 的 Jacobian ideal 或 primewise Jacobian criterion
import ReasLib.RingTheory.Smooth.AtPrime.Jacobian

-- 需要 arbitrary AlgHom 在目标 prime 的 smoothness predicate
import ReasLib.RingTheory.Smooth.AtPrime.Map

-- 需要在目标 prime 测试平方零/小扩张的代数提升条件
import ReasLib.RingTheory.Smooth.AtPrime.Lifting

-- 需要多元多项式 presentation 的张量基变换
import ReasLib.RingTheory.TensorProduct.MvPolynomial

-- 需要域上有限型仿射谱的局部 topological Krull dimension 公式
import ReasLib.RingTheory.KrullDimension.FiniteType.Local

-- 需要 injective finite-type domain map 的 prime-height / residue-field-trdeg dimension formula
import ReasLib.RingTheory.KrullDimension.FiniteType.DimensionFormula

-- 需要 valuation-ring 有限型 domain 的 closed/generic fiber dimension comparison
import ReasLib.RingTheory.KrullDimension.Fiber.Valuation

-- 需要相对维数或其有界 locus
import ReasLib.RingTheory.KrullDimension.Relative

-- 需要相对维数在 raw fiber、开嵌入、代数同构或 away localization 下的 transport
import ReasLib.RingTheory.KrullDimension.Relative.Transport

-- 需要由相对维数得到 quasi-finite polynomial localization，或其 fiber/pointwise dimension bound
import ReasLib.RingTheory.KrullDimension.Relative.QuasiFinite

-- 需要有限型相对维数 locus 的开邻域或 principal-open refinement
import ReasLib.RingTheory.KrullDimension.Relative.FiniteType

-- 需要有限表示相对维数 locus 的开性和 quasi-compactness
import ReasLib.RingTheory.KrullDimension.Relative.FinitePresentation

-- 需要相对维数 locus 在任意 tensor-product base change 下的逆像公式
import ReasLib.RingTheory.KrullDimension.Relative.BaseChange

-- 需要谱满射、quasi-finite 或 etale 映射下的局部 Krull dimension 比较
import ReasLib.RingTheory.KrullDimension.Maps
import ReasLib.RingTheory.KrullDimension.QuasiFinite
import ReasLib.RingTheory.KrullDimension.Etale

-- 需要该类 tensor-base-change API 的聚合入口时
import ReasLib.RingTheory.TensorProduct

-- 需要张量积后的 localization（右侧不变取向）
import ReasLib.RingTheory.Localization.TensorProduct

-- 需要adic topology、连续性判别或完备性
import ReasLib.RingTheory.Topology.Adic

-- 需要形式光滑的拓扑/adic版本
import ReasLib.RingTheory.Smooth.Topological
import ReasLib.RingTheory.Smooth.Adic

-- 需要 smoothness 的逐点局部性或有限积判据
import ReasLib.RingTheory.Smooth.AtPrime.Locality
import ReasLib.RingTheory.Smooth.Localization
import ReasLib.RingTheory.Smooth.Pi

-- 需要 smooth locus 的 flat tensor-product base change
import ReasLib.RingTheory.Smooth.Locus.BaseChange

-- 需要有限型代数在域扩张下的逐点 smoothness 比较
import ReasLib.RingTheory.Smooth.AtPrime.FieldExtension

-- 需要将 quotient 上的 standard-smooth chart 或 smooth cover 提升到底环
import ReasLib.RingTheory.Smooth.QuotientLift

-- 需要由点附近有限表示、局部平坦与 canonical fiber smoothness 推出 smoothness at a prime
import ReasLib.RingTheory.Smooth.AtPrime.Fiber

-- 需要离散赋值环扩张、ramification 或 residue degree
import ReasLib.RingTheory.DiscreteValuationRing.Extension
```

## 每个import提供的API

### `RingTheory.CohenMacaulay.Ring`（最完整，传递import所有下层）
- `CohenMacaulayRing`, `Module.CohenMacaulay`, `Module.LocallyCohenMacaulay`
- `SerreConditionR`, `SerreConditionS`, `Module.SerreConditionS`
- `Ideal.depth`, `Ideal.regularSequenceLengths`, `moduleDepth`
- `LinearEquiv.moduleDepth_eq`, `SerreConditionS.of_linearEquiv`
- `CohenMacaulayRing.{localizedRing_cohenMacaulay, localizedRing_depth_eq_krullDim, serreS, of_serreS}`

### `RingTheory.CohenMacaulay.Module.PrimeChain`
- `Module.CohenMacaulay.ringKrullDim_eq_length_of_maximal_chain`
- The Cohen--Macaulay condition is inferred as an instance; consumers provide only full support
  and the `LTSeries` maximal-chain witness.

### `RingTheory.CohenMacaulay.Module.Dimension`
- `Module.CohenMacaulay.ringKrullDim_eq_localizationAtPrime_add_quotient_of_fullSupport`
- The module's Cohen--Macaulay condition is inferred; only the full-support proof and prime ideal
  are explicit.

### `RingTheory.CohenMacaulay.Module.Local`
- `Module.CohenMacaulay.localizedModule_atPrime`
- It takes `p : PrimeSpectrum R`, so no separate `Ideal.IsPrime` parameter is needed.

### `RingTheory.CohenMacaulay.Module.Polynomial`
- `Module.LocallyCohenMacaulay.mvPolynomial`
- `Module.LocallyCohenMacaulay.mvPolynomial_fin` is the source-facing `Fin n` bridge for Stacks
  tag `0AAI`.
- The variable type is any `[Finite σ]`; use `(σ := Fin n)` only when a chapter presentation is
  indexed by a natural number. The theorem takes the locally Cohen--Macaulay module as an
  instance; the scalar action on `MvPolynomial σ R ⊗[R] M` is the canonical left-factor module
  structure.

### `RingTheory.CohenMacaulay.Polynomial`
- `CohenMacaulayRing.mvPolynomial`
- `CohenMacaulayRing.mvPolynomial_fin` is the source-facing `Fin n` bridge for Stacks tag
  `00ND`.
- `CohenMacaulayRing.mvPolynomial` is a canonical instance; a downstream theorem normally lets
  typeclass search infer it.  `CohenMacaulayRing.locallyCohenMacaulay` similarly exposes the
  self-module field without a local `letI`.
- Use this ring-level leaf when only the Cohen--Macaulay ring property is needed; use the module
  leaf directly when later arguments retain the scalar-extended module.

### `RingTheory.Sequence.Regularity.Append`
- `RingTheory.Sequence.IsRegular.append_iff`
- `RingTheory.Sequence.IsRegular.append` is the tagged source-facing append theorem for Stacks
  tag `065K`.
- `RingTheory.Sequence.IsRegular.tail_quotient` gives the quotient-module regularity of
  `rs.drop i` for every `i`; it deliberately has no unnecessary bound `i ≤ rs.length`.
- The prefix and tail remain ordinary `List R` data; the quotient module is inferred from the
  prefix, so callers do not pass a manually constructed quotient equivalence.

### `RingTheory.KrullDimension.RegularSequence`
- `RingTheory.Sequence.IsRegular.ringKrullDim_quotient_take_add_eq` is the neutral prefix
  dimension formula.  It assumes only a Noetherian local ring and a regular sequence, not
  Cohen--Macaulayness.

### `RingTheory.Sequence.Regularity.Permutable`
- `RingTheory.Sequence.IsRegular.perm_iff_sublist` is module-valued and needs no ideal
  properness hypothesis.
- `RingTheory.Sequence.IsRegular.sublist_iff_mvPolynomial` compares the self-module condition
  with the polynomial coordinate sequence and keeps `Ideal.ofList fs ≠ ⊤` explicit.
- `RingTheory.Sequence.IsRegular.perm_sublist_mvPolynomial_tfae` is the tagged Stacks `07DW`
  source-facing theorem.

### `RingTheory.CohenMacaulay.Module.RegularSequence`
- `Module.CohenMacaulay.exists_maximal_regular_extension_of_supportDim_quotient_add_length_eq`
  uses only the canonical support-dimension equality and returns a sequence realizing
  `moduleDepth`.
- `Module.CohenMacaulay.isRegular_of_supportDim_quotient_add_length_eq` is the corresponding
  regularity criterion.
- The tagged source bridge
  `Module.CohenMacaulay.exists_maximal_regular_extension_of_supportDim_quotient_add_length_eq_of_nat`
  retains an explicit natural-number dimension when a textbook statement requires it.

### `RingTheory.CohenMacaulay.FlatLocal`
- `RingHom.Flat.ringKrullDim_eq_of_finite` is the finite-flat local dimension comparison.
- `RingHom.Flat.cohenMacaulay_of_finite` is the corresponding finite-flat CM ascent.
- `RingHom.Flat.cohenMacaulay_of_ringKrullDim_le` and
  `RingHom.Flat.ringKrullDim_eq_of_ringKrullDim_le_of_cohenMacaulay` cover the non-finite flat
  case under the target-dimension bound, using the canonical CM instance on the source.

### `RingTheory.Sequence.Regularity.BaseChange`
- `RingTheory.Sequence.IsRegular.iff_tensorProduct_of_faithfullyFlat` is the assumption-minimal
  tensor criterion; it needs only the canonical `Module.FaithfullyFlat R S` owner.
- `RingTheory.Sequence.IsRegular.iff_map_of_faithfullyFlat` is the corresponding self-module
  specialization.
- `RingTheory.Sequence.IsRegular.iff_tensorProduct_of_flat_localHom` is the canonical tensor
  source bridge for a flat local algebra map.
- `RingTheory.Sequence.IsRegular.iff_map_of_flat_localHom` is its self-module specialization;
  consumers do not need to reconstruct `Algebra.TensorProduct.rid` just to transport a regular
  sequence from `R` to `S`.
- The chapter item 10.68.5 is only a tagged recall of the tensor owner, so later chapters import
  this leaf directly instead of depending on a chapter file.

### `RingTheory.Module.Support`
- `Module.support_tensorProduct_eq_preimage_comap` and
  `Module.support_tensorProduct_eq_univ_of_support_eq_univ`
- `Module.mem_support_localizationAtPrime_iff` and
  `Module.support_localizationAtPrime_eq_univ_of_support_eq_univ`
- `Module.mem_support_restrictScalars_iff_of_surjective`,
  `Module.support_eq_preimage_comap_of_surjective`, and
  `Module.support_eq_univ_of_surjective`
- `Module.support_quotientAnnihilator_eq_univ`
- `Module.supportDim_eq_ringKrullDim_of_support_eq_univ` and
  `Module.supportDim_quotient_eq_ringKrullDim_quotient_of_support_eq_univ`

The leaves are independent of chapter files. Import the narrow leaf for a
pointwise/base-change/localization proof, or the aggregate `Module.Support`
entry when a downstream argument uses several support layers.

### `RingTheory.CohenMacaulay.Locus`
- `PrimeSpectrum.cohenMacaulayLocus`, `PrimeSpectrum.mem_cohenMacaulayLocus`
- `PrimeSpectrum.isOpen_cohenMacaulayLocus_of_finiteType`
- The locus is pointwise and uses `Module.CohenMacaulay` on `Localization.AtPrime p.asIdeal`;
  it does not require a global `CohenMacaulayRing` instance for the ambient ring.

### `RingTheory.CohenMacaulay.Fiber.Locus`
- `PrimeSpectrum.cohenMacaulayFiberLocus`, `PrimeSpectrum.mem_cohenMacaulayFiberLocus`
- `PrimeSpectrum.mem_cohenMacaulayFiberLocus_iff_mem_cohenMacaulayLocus`
- `PrimeSpectrum.cohenMacaulayFiberDimensionStratum` and
  `PrimeSpectrum.CohenMacaulayFiberDimensionStratum.isOpen_of_finitePresentation_flat`
- `PrimeSpectrum.isOpen_cohenMacaulayFiberLocus_of_finitePresentation_flat`
- `PrimeSpectrum.dense_preimage_cohenMacaulayFiberLocus_of_fiberFiniteType`
- The locus uses the canonical `fiberLocalRingAt`; the dimension stratum is defined without
  finiteness assumptions, while its openness requires exactly finite presentation and flatness.
  Fiberwise density is stated at the minimal finite-type residue-field-fiber level, so it is
  available independently of a global flatness assumption.

### `RingTheory.CohenMacaulay.Fiber.FieldExtension`
- `Module.CohenMacaulay.localizationAtPrime_iff_tensorProduct_fieldExtension`
- This is the local self-module comparison over corresponding primes of a field-extension
  tensor product.  The contracted prime is internal to the statement, so callers only provide
  the upstairs prime.

### `RingTheory.CohenMacaulay.Fiber.BaseChange`
- `PrimeSpectrum.mem_cohenMacaulayFiberLocus_baseChange_iff`
- `PrimeSpectrum.cohenMacaulayFiberLocus_preimage_includeRight_eq_baseChange`
- Import this leaf for pointwise transport or the setwise inverse-image equality under arbitrary
  tensor-product base change.  It depends only on a finite-type source map, not on flatness or
  finite presentation of the base change.

### `RingTheory.Normal.Ring`
- `IsNormalRing`, `IsNormalRing.{isDomain_localizationAtPrime, isIntegrallyClosed_localizationAtPrime}`
- `IsNormalRing.{of_ringEquiv, iff_of_ringEquiv}`
- `IsReduced` instance for normal rings

### `RingTheory.Normal.FilteredColimit`
- `IsNormalRing.of_isColimit_filtered`
- `IsNormalRing.of_isColimit_under_filtered`
- Use these cocone-level theorems for a selected filtered-colimit presentation; no global
  normal-ring instance is installed for arbitrary colimit expressions.

### `RingTheory.Normal.Nagata`
- `IsN1Ring`, `IsN2Ring`, `NagataRing`, `UniversallyJapaneseRing`
- `IsN2Ring.integralClosure_finite_of_finiteDimensional`
- Field instance, N2→N1 implication

### `RingTheory.Localization.TotalQuotient`
- `Localization.totalQuotientRing`, `Localization.totalQuotientMap`
- `Localization.totalQuotientMap_apply`
- `Localization.algebraMap_nonZeroDivisors_le_comap_of_flat`

### `RingTheory.Localization.TotalQuotient.Algebra`
- `Localization.totalQuotientAlgMap`
- `Localization.{totalQuotientAlgMap_commutes, totalQuotientAlgMap_apply}`

### `RingTheory.Normalization`
- `Normalization.normalizationRing`, `Normalization.quotient`, `Normalization.deltaInvariant`
- `Normalization.{quotient_def, deltaInvariant_def}`
- One-dimensional local API: normalization normality, Nagata property, finiteness,
  finite-length quotient, and the discrete-valuation-ring vanishing criterion

### `RingTheory.Normalization.BaseChange`
- `Normalization.BaseChange.{toTotalQuotient, tensorToTotalQuotient}`
- `Normalization.BaseChange.tensorToTotalQuotient_tmul`
- Specializations: `Henselization.algebra`, `StrictHenselization.algebra`, and
  `Completion.algebra`

### `RingTheory.LocalRing`
- `IsLocalRing.DimensionOne` minimal-prime and total-fraction localization criteria
- `LocalRing.Wedge.compatible` and closure/computation lemmas for finite local-ring families

### `RingTheory.Polynomial.Lifting`
- `Polynomial.exists_monic_lift_of_surjective`
- The only mathematical input is a surjective coefficient-ring homomorphism. Quotient and
  residue-field cases should specialize this owner instead of repeating a coefficientwise
  `Polynomial.lifts` proof.

### `RingTheory.Polynomial.Local`
- `Polynomial.Local.reduction` and `Polynomial.Local.exists_monic_lift_of_residueField`
- `Polynomial.Local.exists_monic_lift_scaled_minpoly` for the atomic denominator-clearing step
  from an integral element of a residue-field extension; primitive-element and generation
  hypotheses remain in the consumer that needs them.
- `Polynomial.Local.maximalIdealExtension`, `Polynomial.Local.atMaximal`
- `Polynomial.Local.mapsMaximalIdeal`, `Polynomial.Local.instIsLocalHom`, and
  `Polynomial.Local.flat`
- `Polynomial.Local.residueFieldEquiv` and
  `Polynomial.Local.residueFieldEquiv_apply_residue`
- Use `atMaximal A` as the canonical localization of `A[X]` at the extension of the maximal ideal.
  The residue-field equivalence is stated directly with `RatFunc (ResidueField A)`, so consumers
  do not need an intermediate maximal-ideal residue field or a local transport equivalence.

### `RingTheory.LocalRing.AdjoinRoot`
- `AdjoinRoot.Local.quotientEquiv`
- `AdjoinRoot.Local.isLocalRing` and `AdjoinRoot.Local.mapsMaximalIdeal`
- `AdjoinRoot.Local.residueFieldEquiv` and
  `AdjoinRoot.Local.residueFieldEquiv_comp_residueFieldMap`
- Pass the ordinary proposition
  `hred : Irreducible (Polynomial.Local.reduction f)`. The internal `Fact` instance is a proof
  implementation detail; callers should not rebuild it or expose `P`/`hP` transport parameters.
- The arbitrary-prime quotient case remains the direct Mathlib composition
  `AdjoinRoot.quotEquivQuotMap` followed by `AdjoinRoot.algEquivOfEq`; it is deliberately not
  forced into the local maximal-ideal API.

### `RingTheory.LocalRing.Finite`
- `MaximalSpectrum.{comap_eq_maximalIdeal_of_moduleFinite,
  liesOver_maximalIdeal_of_moduleFinite, finite_of_moduleFinite}`
- `finite_of_moduleFinite R` deliberately remains an explicit theorem: the base `R` is not
  determined by the target `Finite (MaximalSpectrum S)`, so a global instance would make
  typeclass search guess a noncanonical base. Install this proposition locally only where a
  `Fintype` enumeration is needed.
- `MaximalSpectrum.residueField_finite_of_moduleFinite` uses the scoped canonical algebra
  `Ideal.ResidueField.algebraOfLiesOver (maximalIdeal R) m.asIdeal` in its conclusion.
- Install that scalar structure only in the local construction that needs it, then use the
  finiteness theorem. Do not register a competing global residue-field `Algebra` or
  `Module.Finite` instance.

### `RingTheory.LocalRing.FiniteType`
- `MaximalSpectrum.finite_of_finiteType_fractionRing R`
- This is the semilocality owner for a finite-type domain over a Noetherian local domain of
  Krull dimension at most one when the induced fraction-field extension is finite-dimensional.
- The fraction-field algebra and scalar tower are genuine input data, so the base ring `R` remains
  explicit; no global `Finite` instance is registered for this broader situation.

### `RingTheory.LocalRing.FiniteType.ClosedFiber`
- `Ideal.PrimesOver.{isMaximal_of_finiteFractionRing, finite_of_finiteFractionRing,
  residueField_finite_of_finiteFractionRing}`
- These are the `031F` closed-fiber owners for an exact one-dimensional local-domain base.
  The residue-field theorem intentionally places `Ideal.ResidueField.algebraOfLiesOver` in a
  scoped `letI`, rather than registering another global scalar instance.
- `IsLocalRing.ResidueField.finite_of_finiteFractionRing` is the direct local-hom specialization;
  it uses the canonical local residue-field scalar action and avoids a downstream comparison of
  competing `Algebra` instances.

### `RingTheory.Spectrum.Maximal.Over`
- `MaximalSpectrum.over p S` is the closed-point subtype over an arbitrary ideal `p`.
- `MaximalSpectrum.toPrimesOver` bridges the maximal subfiber to Mathlib's canonical prime fiber;
  `Finite (p.primesOver S)` automatically restricts to that subfiber.
- `MaximalSpectrum.equivOver` is the generic equivalence when every maximal point lies over `p`.
  `MaximalSpectrum.overMaximalIdealEquivOfModuleFinite` is its finite-local specialization.

### `RingTheory.LocalRing.Quotient`
- `IsLocalRing.{quotient, quotient_of_le_maximalIdeal}`
- `IsLocalRing.quotientSpanSingleton` and positive-maximal-ideal-power local/Artinian instances
- Use this leaf for quotient local-ring instances instead of rebuilding `Nontrivial` and
  `IsLocalRing.of_surjective'` from `Ideal.Quotient.mk`.

### `RingTheory.RingHom.Local.Quotient`
- `IsLocalHom.{quotient_of_le_jacobson, quotient}`
- The Jacobson-radical form is the primitive API; the proper-local-target form is its convenient
  local-ring specialization.

### `RingTheory.LocalRing.ResidueField.Quotient`
- `IsLocalRing.ResidueField.{map_quotient_mk_bijective, map_quotientMap_bijective}`
- These own the quotient-local residue-field comparison, including the induced compatible-map form.

### `RingTheory.LocalRing.ResidueField.MaximalIdeal`
- `Ideal.ResidueField.quotientAlgEquiv` and `quotientAlgEquiv_apply_algebraMap`
- `IsLocalRing.ResidueField.{maximalIdealAlgEquiv, quotientMaximalAlgEquiv}`
- Use `quotientAlgEquiv (K := K) I` whenever a quotient by a maximal ideal must be transported
  as a `K`-algebra. It owns the bijectivity proof and avoids rebuilding `AlgEquiv.ofBijective`.

### `RingTheory.Completion.LocalRing`
- `IsCompleteLocalRing`

### `RingTheory.Completion.Flat`
- `adicCompletion_algebraMap_flat`
- Canonical recall: `AdicCompletion.map_exact`

### `RingTheory.Completion.FaithfullyFlat`
- `adicCompletion_algebraMap_faithfullyFlat_of_le_jacobson`
- `maximalIdeal_adicCompletion_algebraMap_faithfullyFlat`

### `RingTheory.Ideal.Quotient.PrimeSpectrum`
- `Ideal.range_comap_quotientMk`
- `Ideal.primeSpectrum_quotient_homeomorph_zeroLocus` and its point/inverse computations
- quotient zero-locus and irreducible-component Krull-dimension formulas

### `RingTheory.RingHom.FaithfullyFlat`
- `specComap_surjective_iff_closedPoints_subset_range`
- `faithfullyFlat_iff_closedPoints_subset_range`

### `RingTheory.RingHom.FaithfullyFlat.FilteredColimit`
- `RingHom.FaithfullyFlat.of_isColimit_under`
- `RingHom.FaithfullyFlat.of_colimit_under`
- These are the fixed-base `Under (CommRingCat.of R)` APIs for a chosen
  filtered cocone and the canonical `colimit`. The stagewise hypotheses are
  explicit; no global faithful-flatness filtered-colimit instance is installed.

### `RingTheory.RingHom.Flat.FilteredColimit`
- `RingHom.Flat.of_isColimit_under`
- `RingHom.Flat.moduleFlat_of_isColimit_under`
- `RingHom.Flat.of_colimit_under`
- Use the first and third forms for ring-map flatness. Use the module form
  when stagewise `Module.Flat` instances are already present.

### `RingTheory.Henselian.StrictHenselian`
- `StrictHenselianLocalRing`
- Field instance

### `RingTheory.Henselian.Equiv`
- `HenselianLocalRing.of_ringEquiv`
- `StrictHenselianLocalRing.of_ringEquiv`

### `RingTheory.Henselian.Henselization`
- `IsHenselizationOf`
- `IsHenselizationOf.residueFieldEquiv`

### `RingTheory.Henselian.Henselization.Quotient`
- `IsHenselizationOf.quotient`

### `RingTheory.Henselian.Flat`
- `IsHenselizationOf.moduleFlat`
- `moduleFlat_of_indEtale`

### `RingTheory.Henselian.StrictHenselization`
- `IsStrictHenselizationOf`

### `RingTheory.Henselian.StrictHenselization.Quotient`
- `IsStrictHenselizationOf.quotient`

### `RingTheory.Flatness.LocallyFree`
- `Module.LocallyFree`, `Module.FiniteLocallyFree`, `Module.FiniteLocallyFreeOfRank`

### `RingTheory.Finiteness.Projective`
- `Module.FiniteProjective`
- `Module.FiniteProjective.baseChange`, `Module.FiniteProjective.of_tensorProduct`
- `Module.FiniteProjective.iff_tensorProduct_of_faithfullyFlat`
- `Module.FiniteProjective.iff_tensorProduct_of_flat_localHom`
- This leaf owns the conjunction of finiteness and projectivity and its scalar-extension API.
  Use it directly instead of importing a chapter statement or reconstructing paired instances.

### `RingTheory.EssentialFiniteness`
- `Algebra.EssFinitePresentation`, `RingHom.EssFinitePresentation`
- finite-presentation/localization characterizations and composition API
- `Algebra.EssFinitePresentation.baseChange`
- `Algebra.FinitePresentationAt` and `Algebra.finitePresentationAt_iff` give the algebra-side
  principal-open condition at one target prime; the generic ring-hom owner remains
  `RingHom.FinitePresentationAt`.

### `RingTheory.Algebra.TensorProduct`
- `Algebra.tensorSquareMultiplication` and its `apply_tmul`, `algebraMap_tmul`, and `smul_tmul`
  computation rules.  This is the single map owner for tensor-square multiplication; use
  `RingHom.toAlgebra` or `RingHom.targetModule` directly when a chosen scalar structure is needed.
- `Algebra.tensor_right_map`
- `Algebra.tensor_right_map_tmul`, `Algebra.tensor_right_map_q_tower`
- `Algebra.tensor_right_map_includeRight_comp`
- `Algebra.finitePresentation_tensor_right`
- `Algebra.TensorProduct.flat_right`, `Algebra.TensorProduct.includeRight_flat`
- `Algebra.EssFiniteType.isNoetherianRing_tensor_right`
- `Algebra.TensorProduct.isReduced_of_isGeometricallyReduced_right`
- `Algebra.TensorProduct.comapFiberOrderIso_of_surjective`
- `Algebra.TensorProduct.fiberPrimeAt_orderHeight_eq_of_surjective`
- `Algebra.TensorProduct.primeHeightDefect_baseChange_eq_of_surjective`

### `RingTheory.Algebra.TensorProduct.Reduced`
- `Algebra.TensorProduct.map_injective_of_injective_right`
- `Algebra.TensorProduct.map_injective_of_injective_left`
- `Algebra.TensorProduct.isReduced_of_injective_left`
- `Algebra.TensorProduct.isReduced_comm_iff`
- `Algebra.TensorProduct.isReduced_of_isGeometricallyReduced_right`
- `Algebra.TensorProduct.isReduced_of_isGeometricallyReduced_right_of`
- Import this narrow leaf for tensor-product injectivity or reducedness transport.  The canonical
  geometric-reducedness theorem consumes the class instance; use the `_of` bridge when the proof is
  held as an ordinary proposition value.  Neither declaration installs a global reducedness
  instance for an arbitrary tensor product.

### `RingTheory.Algebra.TensorProduct.Surjective`
- `Algebra.TensorProduct.comapFiberOrderIso_of_surjective`
- `Algebra.TensorProduct.comapFiberOrderIso_of_surjective_apply`
- `Algebra.TensorProduct.fiberPrimeAt_orderHeight_eq_of_surjective`
- `Algebra.TensorProduct.primeHeightDefect_baseChange_eq_of_surjective`
- Use this leaf for a presentation-independent raw prime-spectrum fiber comparison; use the
  polynomial leaf below only when the chosen map is genuinely a multivariate-polynomial map.

### `RingTheory.Localization.Ideal`
- `IsLocalization.quotientAlgEquivOfUnder`
- `IsLocalization.quotientAlgEquivOfUnder_apply_mk`

### `RingTheory.Localization.PrimeAvoidance`
- `PrimeSpectrum.Avoidance.submonoid`
- `PrimeSpectrum.Avoidance.mem_submonoid_iff`
- `PrimeSpectrum.Avoidance.{comap_maximal, map_maximal}`

### `RingTheory.RingHom.Fiber.Localization`
- `Ideal.Fiber.localizationAwayAlgEquiv`
- 此等价把 `p.Fiber (Localization.Away g)` 规范地识别为 `p.Fiber S` 在 `g` 的 fiber
  像处的 principal localization，且是 `p.ResidueField`-algebra equivalence。
- 该 leaf 在内部处理 right-tensor algebra 与 scalar-tower 的实例；consumer 直接使用该
  equivalence，不需要重复声明局部 `Algebra.TensorProduct.rightAlgebra` 或
  `IsScalarTower R S (p.Fiber S)`。

### `RingTheory.RingHom.Fiber.Quotient`
- `Ideal.Fiber.maximalQuotientAlgEquiv` 与
  `Ideal.Fiber.Quotient.maximalTensorModuleEquiv` 分别给出 maximal fiber 的环和模 quotient
  presentation。
- `open scoped Ideal.Fiber.Quotient` 按需开启 fiber 到 quotient 的反向 algebra/module
  action，以及 `S` 和 `S / mS` 的 scalar tower；不会污染全局 instance search。
- 绝大多数下游使用这个 scope 和全局 canonical `Ideal.Fiber.quotientAlgebra` 即可。只有
  必须与 `maximalQuotientAlgEquiv` 的底层 ring map definitional 一致时，才显式安装
  `Ideal.Fiber.Quotient.maximalQuotientAlgebra` 并使用 `maximalQuotientScalarTower`。

### `RingTheory.LocalRing.ResidueField.Map`
- `Ideal.ResidueField.algebraOfLiesOver`
- `Ideal.ResidueField.isScalarTower_of_liesOver`
- `Ideal.ResidueField.map_eq_algebraMap_of_liesOver`
- `Ideal.ResidueField.algebraMap_bijective_of_stalks`
- `Ideal.ResidueField.algEquivOfStalks`
- `Ideal.ResidueField.algebraMap_bijective_of_surjectiveOnStalks`
- `Ideal.ResidueField.algEquivOfSurjectiveOnStalks`
- When the caller already has an ambient `Algebra p.ResidueField q.ResidueField` and the two
  scalar towers, use the three ambient-tower bridges above.  They identify the canonical
  residue-field map and turn stalk-surjectivity into the required algebra equivalence without
  introducing a second local algebra instance.
- The induced residue-field algebra is a named non-instance bridge.  Install it only in the
  local construction that has no ambient residue-field algebra, via the two
  `...OfSurjectiveOnStalks` APIs; downstream theorem statements should not expose it as a forced
  parameter.

### `RingTheory.RingHom.Fiber.BaseChange`
- `Ideal.Fiber.baseChangeAlgEquiv`
- `Ideal.Fiber.baseChangeAlgEquiv_symm_includeRight_tmul`
- This data API identifies the fiber over `p' : Spec R'` of `R' ⊗[R] S` with the scalar extension
  of the fiber over its contraction.  The lying-over, residue-field algebra, and scalar-tower
  choices are fixed inside the definition, so consumers use the equivalence directly.

### `RingTheory.CompleteIntersection.OverField.Locality`
- `IsLocalCompleteIntersection.of_algEquiv`
- `IsLocalCompleteIntersection.of_span_eq_top`
- These are owner-level transport and finite principal-open gluing statements.  They avoid
  rebuilding a cover or exposing the intermediate localization instances in each consumer.

### `RingTheory.Ideal.KoszulRegular`
- `Ideal.IsKoszulRegularIdeal`, `Ideal.isKoszulRegularIdeal_iff`
- `Ideal.IsKoszulRegularIdeal.fg`
- The primitive owner is an ideal in one ring. Its definition records precisely the
  principal-open generating family required by the mathematics, while `fg` is the derived
  global finite-generation consequence.

### `RingTheory.Ideal.KoszulRegular.FaithfullyFlat`
- `Ideal.IsKoszulRegularIdeal.of_faithfullyFlat`
- This narrow descent leaf is stated for an arbitrary faithfully flat ring homomorphism, so an
  algebra-map caller needs no adapter or temporary `Algebra` instance.

### `RingTheory.Ideal.KoszulRegular.Equiv`
- `Ideal.IsKoszulRegularIdeal.map_ringEquiv_iff`
- This is the direct transport API for ring equivalences. It avoids reconstructing an inverse
  algebra map, a faithfully-flat instance, and the map-comap identities in each consumer.

### `RingTheory.Ideal.LocalGeneration`
- `Ideal.IsGeneratedByFiniteAwaySequence`
- `Ideal.IsGeneratedByFiniteAwaySequence.fg`
- This is the common principal-open finite-family shape behind local regularity predicates.
  New ideal predicates should specialize it rather than repeat the primewise quantifier block.

### `RingTheory.Ideal.Regularity`
- `Ideal.IsRegularIdeal`, `Ideal.IsH1RegularIdeal`
- `Ideal.isRegularIdeal_iff`, `Ideal.isH1RegularIdeal_iff`
- `Ideal.IsRegularIdeal.isKoszulRegular`, `Ideal.IsRegularIdeal.fg`
- `Ideal.IsKoszulRegularIdeal.isH1Regular`
- `Ideal.IsH1RegularIdeal.fg`
- This leaf is intentionally lighter than quasi-regularity: it does not import polynomial or
  associated-graded constructions.

### `RingTheory.Ideal.Regularity.FaithfullyFlat`
- `Ideal.IsH1RegularIdeal.of_faithfullyFlat`
- Import this leaf only when descent of the `H_1`-regular condition is needed; it does not pull
  in the quasi-regular cotangent or associated-graded APIs.

### `RingTheory.Ideal.Regularity.ProjectiveDimension`
- `Ideal.IsRegularIdeal.of_finiteProjectiveDimension`
- `Ideal.IsRegularIdeal.of_finiteProjectiveDimension_of_finiteLocallyFree`
- Import this criterion leaf when a finite-projective-dimension hypothesis is available on the
  ideal as an ambient module and the cotangent module is finite locally free over the quotient.
  The base `Ideal.Regularity` leaf remains suitable when only the predicate API is needed.

### `RingTheory.Ideal.QuasiRegular`
- `Ideal.IsQuasiRegularIdeal`, `Ideal.isQuasiRegularIdeal_iff`
- `Ideal.IsQuasiRegularIdeal.fg`
- `Ideal.IsH1RegularIdeal.isQuasiRegular`
- `Ideal.IsKoszulRegularIdeal.isQuasiRegular`
- Import this leaf for the fourth local ideal condition and its hierarchy bridges; it layers on
  `Ideal.Regularity` rather than duplicating its principal-open data.

### `RingTheory.Ideal.QuasiRegular.Cotangent`
- `Ideal.IsQuasiRegularIdeal.cotangent_finiteProjective`
- This is the quotient-owner statement for `I.Cotangent`; presentation-specific consumers should
  transport it across their presentation/quotient algebra equivalence rather than reprove finite
  projectivity from a local generating sequence.

### `RingTheory.Ideal.QuasiRegular.FaithfullyFlat`
- `Ideal.IsQuasiRegularIdeal.of_faithfullyFlat`
- This narrow leaf gives descent along an arbitrary faithfully flat ring homomorphism and keeps
  the quasi-regular owner independent of a chapter-local algebra-map wrapper.

### `RingTheory.Ideal.AssociatedGraded.Basic`
- `Ideal.AssociatedGraded.{ring, definingIdeal, quotientMap, grade, map, mapGrade}`
- `Ideal.AssociatedGraded.{stage, denominator, piece, internalPiece, gradedModule}`
- `Ideal.AssociatedGraded.internalPieceEquiv` and the canonical
  `Module (R ⧸ I) (Ideal.AssociatedGraded.piece I M n)` instance
- The quotient-Rees ring model and the successive-quotient module model are intentionally
  separate.  Sequence presentations, quasi-regularity, and their polynomial actions should
  import this leaf and build on these owners instead of reintroducing chapter-local aliases.

### `RingTheory.Ideal.Adic.SeparatedQuotient`
- `Ideal.adicIntersection`, `Ideal.adicIntersectionSubmodule`
- `Ideal.adicSeparatedQuotient`, `Ideal.adicSeparatedQuotientModule`
- canonical `Module` and `IsScalarTower` instances on the separated quotient module
- The carriers are mathlib's quotient/Hausdorffification carriers. Consumers should import this
  leaf rather than recreate quotient actions or anonymous instance blocks for an adic filtration.

### `RingTheory.Sequence.QuasiRegular.Basic`
- `RingTheory.Sequence.QuasiRegular.{comparisonSource, comparisonMap}`
- `RingTheory.Sequence.IsQuasiRegular`, `IsQuasiRegularSequence`
- `RingTheory.Sequence.isQuasiRegular_iff_injective` and
  `RingTheory.Sequence.IsQuasiRegular.linearEquiv`
- The module-valued associated-graded comparison is the primary reusable owner. Its inputs are a
  module and a finite list, so it subsumes the ring-valued criterion without forcing consumers to
  choose a quotient-Rees carrier.

### `RingTheory.Sequence.QuasiRegular.Regularity`
- `IsRegular.isQuasiRegular`, `IsH1RegularOn.isQuasiRegular`
- `IsKoszulRegularOn.isQuasiRegular`, `IsKoszulRegularSequence.isQuasiRegular`
- `isQuasiRegularSequence_of_isH1RegularSequence`
- These direct implications prevent consumers from rebuilding the regularity hierarchy through
  local list-to-family conversions.

### `RingTheory.Sequence.QuasiRegular.Adic`
- `IsQuasiRegular.adicSeparatedQuotient_iff`
- This is the reusable form of the invariance under quotienting by the intersections of adic
  filtration stages; its target module receives the canonical shared instances automatically.

### `RingTheory.Sequence.QuasiRegular.Comparison`
- `IsQuasiRegularSequence.quotientRees_iff`
- The quotient-Rees ring model remains available under
  `RingTheory.Sequence.QuasiRegular.IsQuasiRegularSequence`. Use this bridge when an existing
  ring-level consumer needs to interoperate with the module-valued owner.

### `RingTheory.CompleteIntersection.Local.RingHom`
- `RingHom.IsLocalCompleteIntersection`
- `RingHom.IsLocalCompleteIntersection.finiteType`
- The property is intrinsic to a ring homomorphism. The canonical `f.toAlgebra` structure is
  internal to its presentation field, so downstream statements do not take a redundant ambient
  `Algebra` argument.

### `RingTheory.CompleteIntersection.RelativeGlobal.Syntomic`
- `Algebra.IsRelativeGlobalCompleteIntersection.syntomic`
- This is the direct bridge from the relative-global-complete-intersection owner to
  `RingHom.Syntomic`; it does not expose a presentation witness or fiberwise proof data.

### `RingTheory.CompleteIntersection.RelativeGlobal.QuotientLift`
- `Algebra.IsRelativeGlobalCompleteIntersection.exists_lift_of_quotient`
- `Algebra.Syntomic.exists_relativeGlobalCompleteIntersectionLiftStandardOpenCover_of_quotient`
- `Algebra.Syntomic.exists_relativeGlobalCompleteIntersectionLiftCover_of_quotient`
- The first theorem is the algebra-level quotient lift. The finite `StandardOpenCover` form is
  the principal downstream interface; the set-valued form matches unit-ideal source statements.

### `RingTheory.Extension.Presentation.Localization`
- `Algebra.Presentation.sourcePrime`, `.sourceLocalRingAt`, `.relationAtPrime`,
  `.relationsAtPrime`, `.relationsAtPrime.prefixIdeal`
- This is the presentation-only data layer. It is available for arbitrary presentations; only
  the ordered-list and prefix-ideal APIs require relation indices of the form `Fin c`.

### `RingTheory.CompleteIntersection.RelativeGlobal.Local`
- `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.relations_isRegular_atPrime`,
  `.relationPrefixQuotient_flat_atPrime`, `.exists_basisCotangent`, and
  `.exists_basisCotangent_naive`
- Use this leaf when a relative-GCI hypothesis supplies the local consequences. It exposes the
  canonical `Extension.Cotangent` module, rather than conflating it with a quotient-ideal
  cotangent model.

### `RingTheory.CompleteIntersection.RelativeGlobal.RingHom`
- `RingHom.IsRelativeGlobalCompleteIntersection`,
  `RingHom.IsRelativeGlobalCompleteIntersectionAtPrime`
- `RingHom.IsRelativeGlobalCompleteIntersection.atPrime`
- These are the intrinsic ring-hom versions of the algebra predicate and its principal-open
  neighbourhood form. They keep the `f.toAlgebra` choice internal, so callers need not supply an
  ambient `Algebra` instance.

### `RingTheory.RingHom.Fiber.Localization.CompleteIntersection`
- `Ideal.Fiber.isLocalCompleteIntersection_localizationAway_iff`
- This is the exact property-level form of `Ideal.Fiber.localizationAwayAlgEquiv`; use it for
  either direction instead of naming a syntomic hypothesis that is not mathematically needed.

### `RingTheory.RingHom.Fiber.Local.CompleteIntersection`
- `RingHom.Fiber.IsCompleteIntersectionAt`
- This predicate applies `Algebra.IsCompleteIntersectionOver` to the canonical `fiberLocalRingAt`
  selected by a target prime; the algebra structure induced by the supplied ring hom is internal.

### `RingTheory.RingHom.Local.AtPrime`
- `RingHom.FinitePresentationAt`, `RingHom.FlatAt`
- `RingHom.FinitePresentation.atPrime`, `RingHom.Flat.atPrime`
- These generic local ring-hom predicates are intentionally independent of syntomicity and can be
  combined with other pointwise properties.

### `RingTheory.RingHom.Syntomic`
- `RingHom.HasLocalCompleteIntersectionFibers`, `RingHom.Syntomic`
- `RingHom.Syntomic.flat`, `RingHom.Syntomic.finitePresentation`,
  `RingHom.Syntomic.hasLocalCompleteIntersectionFibers`
- `RingHom.Syntomic.baseChange`
- `RingHom.HasLocalCompleteIntersectionFibers.ofLocalizationSpanTarget`
- `RingHom.Syntomic.ofLocalizationSpanTarget`
- `RingHom.HasLocalCompleteIntersectionFibers.localizationAway`
- `RingHom.Syntomic.holdsForLocalizationAway`,
  `RingHom.Syntomic.stableUnderCompositionWithLocalizationAwayTarget`,
  `RingHom.Syntomic.localizationAway`
- `RingHom.Syntomic.comp`, `RingHom.Syntomic.stableUnderComposition`
- The base-change theorem uses the canonical map `R' → R' ⊗[R] S`; it requires no manually
  supplied tensor-product algebra or scalar-tower instance from a consumer.
- The `OfLocalizationSpanTarget` witnesses serve finite-cover descent, while the forward
  `localizationAway` theorems serve direct principal-open consumers without rebuilding the
  smooth-localization/composition argument.

### `RingTheory.RingHom.Syntomic.LocalCompleteIntersection`
- `RingHom.Syntomic.iff_flat_and_isLocalCompleteIntersection`
- This is the direct theorem for converting between the fiberwise syntomic definition and the
  presentation-theoretic local-complete-intersection property. It replaces chapter-local proof
  plumbing and does not require a chosen polynomial presentation.

### `RingTheory.RingHom.Syntomic.AtPrime`
- `RingHom.SyntomicAtPrime`, `RingHom.SyntomicAtPrime.LocalCriterion`
- `RingHom.Syntomic.atPrime`
- `RingHom.SyntomicAtPrime.iff_relativeGlobalCompleteIntersection`,
  `RingHom.SyntomicAtPrime.iff_localCriterion`
- `RingHom.SyntomicAtPrime.tfae` is the compact three-way view, while the two named equivalences
  and the generic/local-fiber atomic predicates are the intended downstream proof interface.

### `RingTheory.RingHom.Syntomic.Cover`
- `RingHom.Syntomic.exists_relativeGlobalCompleteIntersectionStandardOpenCover`,
  `.exists_relativeGlobalCompleteIntersectionCover`
- `Algebra.Syntomic.exists_relativeGlobalCompleteIntersectionStandardOpenCover`,
  `.exists_relativeGlobalCompleteIntersectionCover`
- Prefer the `StandardOpenCover` form when a finite indexed family is consumed. The set form is
  for statements and descent arguments naturally phrased by `Ideal.span s = ⊤`.

### `RingTheory.FiniteFree`
- `RingHom.FiniteFree`, `RingHom.finiteFree_algebraMap`
- Use the map-level predicate for extension existence statements. The algebra-map equivalence is
  the small bridge to `Module.Finite` and `Module.Free` when module instances are required.

### `RingTheory.RingHom.Syntomic.Smooth`
- `RingHom.Smooth.syntomic`, `Algebra.Smooth.syntomic`
- The ring-hom theorem is the canonical property bridge.  The algebra theorem is a direct
  convenience corollary for a structure map and does not create a global syntomic instance.

### `RingTheory.Smooth.AtPrime.Locality`
- `Algebra.Smooth.iff_forall_smoothAtPrime`
- This is the exact bridge between global `Algebra.Smooth` and the Stacks-style principal-open
  predicate `Algebra.SmoothAtPrime`; it deliberately has no global finite-presentation premise.

### `RingTheory.Smooth.AtPrime.Map`
- `AlgHom.SmoothAtPrime`
- This predicate induces the intermediate algebra structure from the specified `AlgHom`, so a
  factorization statement does not need to install or expose an unrelated global `Algebra A B`.

### `RingTheory.AlgHom.Lifting`
- `AlgHom.HasLift`
- `AlgHom.toLiftingSquare` and `AlgHom.HasLift.toRingSquare` expose the underlying generic
  `RingHom.LiftingSquare` without weakening the algebra-level lifting requirement.
- Use the explicit `π : B' →ₐ[R] B` as the extension map and `f : S →ₐ[R] B` as the diagram's
  lower map.  This keeps the `R`-algebra compatibility in the map itself and avoids an ambient
  `Algebra B' B` plus `IsScalarTower R B' B` choice.

### `RingTheory.RingHom.Fiber.ResidueField`
- `RingHom.ResidueField.mapAtSourcePrime` names the residue-field map using an explicit source
  prime and its equality with `PrimeSpectrum.comap`.
- `RingHom.ResidueField.IsBijectiveAt.mapAtSourcePrime_bijective` transports the canonical
  target-prime bijectivity predicate to that explicit map.

### `RingTheory.RingHom.Fiber.ResidueFieldAtPrime`
- `PrimeSpectrum.fiberPrimeAt_residueFieldAlgEquiv`
- Use this owner for the canonical fiber prime over `q`; it already packages the `S`-algebra
  structure and the stalk-surjectivity proof, so consumers should not rebuild an
  `AlgEquiv.ofBijective` around `Ideal.ResidueField.mapₐ`.

### `RingTheory.Smooth.AtPrime.Lifting`
- `Algebra.IsSmoothAt.SquareZeroLifts`, `Algebra.IsSmoothAt.SmallExtensionLifts`, and
  `Algebra.IsSmoothAt.SmallExtensionLifts.withResidue`
- `Algebra.IsSmoothAt.lifting_tfae` is the tagged `02HT` owner; the implication bridges are
  `SquareZeroLifts.toSmallExtension` and `SmallExtensionLifts.toWithResidue`.
- Prefer `Algebra.IsSmoothAt.iff_hasSquareZeroLifts`,
  `Algebra.IsSmoothAt.SquareZeroLifts.iff_smallExtensionLifts`, and
  `Algebra.IsSmoothAt.SmallExtensionLifts.iff_withResidue` when a direct equivalence is more
  convenient than selecting a position from the `List.TFAE` result.
- The extension target point is `RingHom.IsSquareZeroExtension.targetClosedPoint`.  This reuses
  the canonical induced maximal ideal and avoids local theorem-produced `letI` blocks.

### `RingTheory.Smooth.SingularLocus`
- `Algebra.singularIdeal`, `Algebra.nonsmoothLocus`, `RingHom.singularIdealIn`, and
  `AlgHom.singularIdealIn`
- `RingHom.singularIdealIn` is the generic ring-map owner. For an `R`-algebra map
  `φ : A →ₐ[R] Λ`, use the shorter `φ.singularIdealIn`; the scoped notation `h(A⁄R, Λ)` is
  only a source-facing view for a structure map `A → Λ`.

### `RingTheory.Smooth.Resolution`
- `AlgHom.ResolvableAtPrime`, `AlgHom.ResolvableAtPrime.of_factorization`, and
  `AlgHom.ResolvableAtPrime.comp`
- The predicate keeps the finite-presentation factorization and the two singular-ideal comparisons
  together, while leaving concrete reduction schemes and their induction data to clients.

### `RingTheory.Smooth.AtPrime.Fiber`
- `Algebra.SmoothAtPrime.FiberCriterion`, `Algebra.SmoothAtPrime.of_fiberCriterion`
- `Algebra.SmoothAtPrime.of_fiber` is the source-style companion with separate principal-open
  finite-presentation, local-flatness, and canonical-fiber-smoothness hypotheses.
- The primary criterion reuses `Algebra.FinitePresentationAt` and `RingHom.FlatAt`, so a
  downstream statement can retain a named pointwise condition without exposing localization data.

### `RingTheory.Smooth.Locus.BaseChange`
- `Algebra.smoothLocus_preimage_includeRight_eq_baseChange`
- `Algebra.mem_smoothLocus_baseChange_iff`
- This is the owner-level flat base-change equality for `Algebra.smoothLocus`; its right tensor
  algebra orientation is internal, so consumers do not install a competing global instance.

### `RingTheory.Smooth.AtPrime.FieldExtension`
- `Algebra.SmoothAtPrime.iff_tensorProduct_fieldExtension`
- `Algebra.IsSmoothAt.iff_tensorProduct_fieldExtension`
- Use the first theorem for Stacks-style principal-open wording and the second for mathlib's
  local predicate. Both hide the finite-type to finite-presentation bridge.

### `RingTheory.Smooth.Localization`
- `RingHom.Smooth.localizationAway`, `RingHom.Smooth.awayLift`
- `Algebra.Smooth.localizationAway`, `Algebra.Smooth.awayLift`
- The ring-hom forms apply to arbitrary maps.  The algebra forms are direct convenience
  corollaries for `algebraMap`, with the localization witness inferred from the given unit proof.

### `RingTheory.Smooth.Pi`
- `Algebra.Smooth.pi_iff`, `Algebra.Smooth.prod_iff`
- Use `pi_iff` for a finite family.  `prod_iff` is the direct binary convenience theorem, so
  consumers need not install `Bool`-indexed or `ULift` bridge instances.

### `RingTheory.Smooth.QuotientLift`
- `Algebra.IsStandardSmooth.exists_lift_of_quotient`
- `Algebra.Smooth.exists_standardSmoothLiftCover_of_quotient`
- The first theorem lifts one standard-smooth quotient chart; the second supplies a unit-ideal
  cover for a smooth quotient algebra. Both hide presentation coefficients, Jacobians, and the
  quotient scalar-tower construction.

### `RingTheory.CompleteIntersection.RelativeGlobal.Composition`
- `Algebra.IsRelativeGlobalCompleteIntersection.comp`
- The theorem is stated for a canonical algebra tower, retaining precisely the scalar-tower data
  needed to express composition without exposing presentation coordinates.

### `RingTheory.CompleteIntersection.RelativeGlobal.Stability`
- `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.naive`
- Use this when a proof needs the explicit quotient presentation attached to an existing
  presentation; it preserves the property without exposing an auxiliary algebra equivalence.

### `RingTheory.Ideal.Cotangent.Equiv`
- `Ideal.Cotangent.mapAlgEquiv`
- `Ideal.Cotangent.mapAlgEquiv_toCotangent`
- This leaf is the canonical transport API for cotangent modules under an algebra equivalence;
  use `Ideal.mapCotangent` directly only for a genuinely one-way algebra map.

### `RingTheory.Ideal.Cotangent.Localization`
- `Ideal.Cotangent.localizationAtPrimeEquiv`
- `Ideal.Cotangent.localizationAtPrimeEquiv_finrank`
- `Ideal.Cotangent.finrank_quotientCotangent_eq_localizationAtPrime`
- The leaf owns the internal quotient/localization scalar-tower choices, so consumers can state
  prime-local cotangent comparisons without introducing local instances.

### `RingTheory.Polynomial.Flat`
- `RingHom.Flat.mvPolynomial_map`
- `MvPolynomial.mapAlgHom_flat`
- `MvPolynomial.mapAlgHom_algebraMap_flat`

### `RingTheory.Polynomial.Lifting`
- `Polynomial.exists_monic_lift_of_surjective`
- This is the generic owner for the coefficientwise lifting argument; use it directly when the
  coefficient map is not a residue map.

### `RingTheory.Polynomial.Local`
- `Polynomial.Local.reduction`, `Polynomial.Local.atMaximal`, and
  `Polynomial.Local.maximalIdealExtension`
- `Polynomial.Local.exists_monic_lift_scaled_minpoly` for denominator clearing of one integral
  residue-field element, without imposing a primitive-element hypothesis.
- `Polynomial.Local.mapsMaximalIdeal`, `Polynomial.Local.instIsLocalHom`, and
  `Polynomial.Local.flat`
- `Polynomial.Local.residueFieldEquiv_apply_residue` gives the computation rule needed to compare
  a coefficient residue with the corresponding constant rational function.

### `RingTheory.LocalRing.AdjoinRoot`
- `AdjoinRoot.Local.isLocalRing f hf hred`
- `(AdjoinRoot.Local.mapsMaximalIdeal f hred).isLocalHom`
- `AdjoinRoot.Local.residueFieldEquiv f hred`
- The shared API is parameterized by the reduced polynomial and an ordinary irreducibility proof;
  it avoids repeated local `Fact` installation and keeps the coefficient ring implicit through
  the surrounding `CommRing`/`IsLocalRing` instances.

### `RingTheory.Polynomial.Splitting`
- `Polynomial.Monic.exists_syntomic_faithfullyFlat_splits_map`
- This is the reusable monic splitting extension. It keeps `Polynomial.Splits` canonical and
  records finite freeness, syntomicity, and faithful flatness at the ring-map layer.

### `RingTheory.Smooth.Standard`
- `Algebra.Presentation.{jacobianMatrix, jacobianMinor, jacobianIdeal,
  jacobianIdeal_le_iff}`
- `Algebra.Presentation.{relationIdeal, relationCondition, IsElementaryFor,
  IsStrictlyFor}`
- `Algebra.Presentation.{leadingRelationIdeal, leadingJacobianDet,
  jacobianColumnMinor, tailRelationCondition}` provide the source-facing `Fin` views.
- `Algebra.Presentation.BaseChange.{ker, algebraMap_map}`,
  `Algebra.Presentation.RelationIdeal.baseChange`, and
  `Algebra.Presentation.JacobianMinor.baseChange`
- `Algebra.Presentation.Jacobian.{rows, exists_leftInverse,
  leftInverse_pow_mem}`
- `Algebra.IsElementaryStandard.baseChange`, `Algebra.IsStrictlyStandard.baseChange`
- `Algebra.LinearPresentation.{ideal_eq_ker_aeval, quotientEquiv_mk_eq_aeval,
  submersive}`
- `Algebra.IsStandardSmooth.{exists_presentation_containing,
  exists_finPresentation_containing}`
- The embedding-indexed Jacobian ideal is presentation-level data and has no primewise or
  complete-intersection hypothesis. Import `Extension.Presentation.Jacobian`,
  `Extension.Presentation.RelationIdeal`, `Standard.Presentation`, `Standard.Element`,
  `Standard.BaseChange`, `Standard.Linear`, or `Standard.Normalized` directly when only one
  layer is needed; `Standard` remains the aggregate entry point. Scalar-left-inverse results
  live in `Extension.Presentation.Jacobian.LeftInverse`, outside the standard-element tree.

### `RingTheory.Smooth.AtPrime.Jacobian`
- `Algebra.Presentation.Jacobian.isSmoothAt_of_columnMinor_not_mem`
- `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.Jacobian.isSmoothAt_iff_not_le`,
  `.isSmoothAt_iff_exists_minor_not_mem`, and `.smooth_iff_ideal_eq_top`
- Relative-global-CI assumptions enter only for the reverse Jacobian criteria.

### `RingTheory.KrullDimension.Fiber`
- `RingHom.primeHeightDefect`
- `Algebra.Fiber.krullDim_quotientLocalizationAtPrime_eq`
- `Algebra.Fiber.fiberPrimeAt_orderHeight_eq_preimageHeight`

### `RingTheory.KrullDimension.Fiber.Valuation`
- `ValuationRing.SpecialFiber.componentTopologicalKrullDim_eq_genericFiber`
- `ValuationRing.SpecialFiber.equidimensional_of_finiteType`
- `ValuationRing.SpecialFiber.ringKrullDim_eq_genericFiber_of_finiteType`
- These statements use the canonical closed fiber `Ideal.Fiber (maximalIdeal R) S` and generic
  fiber `Ideal.Fiber (⊥ : Ideal R) S`; only the global dimension equality requires a nontrivial
  closed fiber.

### `RingTheory.KrullDimension.Relative`
- `relativeDimensionAt`, `relativeDimension`
- `relativeDimensionAtLELocus`, `mem_relativeDimensionAtLELocus`
- `relativeDimensionAt_le_ringKrullDim_fiber`
- This core is defined for arbitrary commutative `R`-algebras; finite-type and openness results
  belong to later leaves.

### `RingTheory.KrullDimension.Relative.Transport`
- `relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint`
- `relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint_of_comap_eq`
- `relativeDimensionAt_comap_eq_of_isOpenEmbedding`
- `relativeDimensionAt_eq_of_algEquiv`
- `relativeDimensionAt_localizationAway_comap`
- `ringKrullDim_fiber_le_of_forall_relativeDimensionAt_le`
- `RelativeDimensionAtLELocus.fiberKrullDim_localizationAway_le`
- The open-embedding transport takes an `R`-algebra hom directly; the compatibility with the base
  algebra map is therefore not a separate hypothesis. The chartwise bound turns
  `D(g) ⊆ relativeDimensionAtLELocus R S d` into a bound for every fiber of `S_g`.

### `RingTheory.KrullDimension.Relative.QuasiFinite`
- `Algebra.QuasiFinite.fiberKrullDim_le_of_mvPolynomial`
- `Algebra.QuasiFinite.relativeDimensionAt_le_of_mvPolynomial`
- `RelativeDimensionAt.exists_quasiFinite_polynomial_localizationAway`
- Use this leaf for a quasi-finite polynomial chart derived from a pointwise relative-dimension
  equality. The output keeps both the avoiding element and the algebra map explicit.

### `RingTheory.KrullDimension.Relative.FiniteType`
- `RelativeDimensionAt.exists_openNhdsOf_le_locus`
- `RelativeDimensionAt.exists_basicOpen_subset_le_locus`
- `RelativeDimensionAtLELocus.{exists_openNhdsOf_mem, exists_basicOpen_subset_of_mem}`
- This leaf owns finite-type upper-semicontinuity and is the direct import for shrinking a
  bounded relative-dimension locus to an open or principal-open neighborhood.

### `RingTheory.KrullDimension.Relative.FinitePresentation`
- `RelativeDimensionAtLELocus.{isOpen_of_finitePresentation, isCompact_of_finitePresentation}`
- `RelativeDimensionAtLELocus.isOpen_isCompact_of_finitePresentation`
- This leaf owns the global open and quasi-compact structure of a bounded locus for a finitely
  presented algebra.

### `RingTheory.KrullDimension.Relative.BaseChange`
- `RelativeDimensionAt.comap_includeRight_eq_baseChange`
- `RelativeDimensionAtLELocus.comap_includeRight_mem_iff_baseChange`
- `RelativeDimensionAtLELocus.preimage_includeRight_eq_baseChange`
- This leaf expresses arbitrary base change through the canonical right inclusion
  `S →ₐ[R] R' ⊗[R] S`.  It supplies pointwise, membership, and set-level forms without requiring
  consumers to reproduce the closed-fiber comparison proof or select a tensor-product algebra
  instance.

### `RingTheory.KrullDimension.Maps`
- `RingHom.ringKrullDim_le_of_comap_surjective_of_specializing_or_generalizing`

### `RingTheory.KrullDimension.QuasiFinite`
- `Algebra.QuasiFiniteAt.height_le_under_height`
- `Algebra.QuasiFiniteAt.ringKrullDim_localizationAtPrime_le`
- `Algebra.QuasiFinite.ringKrullDim_fiberLocalRingAt_eq_zero`
- Use the latter for a chosen `q : PrimeSpectrum S` when a globally quasi-finite map is
  needed only through the dimension of its canonical local fiber.

### `RingTheory.KrullDimension.Etale`
- `Algebra.Etale.ringKrullDim_localizationAtPrime_eq`

### `RingTheory.TensorProduct.MvPolynomial`
- `MvPolynomial.AlgHom.baseChange`, `baseChange_X`, `baseChange_restrictScalars`,
  `baseChange_comp_map`
- `MvPolynomial.AlgHom.baseChange_surjective`, `ker_baseChange`
- `MvPolynomial.AlgHom.comap_baseChange`, `comap_baseChange_of_eq`
- `MvPolynomial.AlgHom.baseChange_fiberPrimeAt_orderHeight_eq`
- `MvPolynomial.AlgHom.baseChange_primeHeightDefect_eq`
- `baseChange` is built from mathlib's `MvPolynomial.algebraTensorAlgEquiv`; downstream users
  normally apply the fiber-height or prime-height-defect adapters directly.

### `RingTheory.KrullDimension.FiniteType.DimensionFormula`
- `PrimeSpectrum.height_add_residueFieldTrdeg_le_of_finiteType`
- `PrimeSpectrum.height_add_residueFieldTrdeg_eq_of_universallyCatenary`
- `Ideal.ResidueField.DimensionFormula.finiteType_le`
- Import this leaf for an injective finite-type map of domains.  The first formula needs a
  Noetherian source and gives the inequality; universal catenarity gives the equality.
- The input is `q : PrimeSpectrum S`, so its contraction and residue-field extension remain
  canonical.  The fraction-field contribution is internalized by
  `FractionRing.trdegToNatOfInjective`, rather than supplied through a chosen fraction-field
  algebra instance.
- When an existing source-facing statement already names `p`, `q`, and an ambient fraction-field
  algebra, use `Ideal.ResidueField.DimensionFormula.finiteType_le` rather than recreating that
  compatibility bridge locally.

### `RingTheory.KrullDimension.FiniteType.Local`
- `PrimeSpectrum.topologicalKrullDimAt_eq_iSup_irreducibleComponents_through`
- `PrimeSpectrum.topologicalKrullDimAt_eq_of_equidimensional`
- `PrimeSpectrum.topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional`
- `PrimeSpectrum.topologicalKrullDimAt_eq_iInf_ringKrullDim_localizationAtMaximal_over`
- `PrimeSpectrum.topologicalKrullDimAt_eq_ringKrullDim_of_irreducibleSpace`
- `PrimeSpectrum.topologicalKrullDimAt_mvPolynomial_eq_card`
- `PrimeSpectrum.topologicalKrullDimAt_eq_height_add_trdeg_residueField`
- `PrimeSpectrum.topologicalKrullDimAt_eq_ringKrullDim_localizationAtPrime_add_trdeg_residueField`
- `MaximalSpectrum.topologicalKrullDimAt_eq_ringKrullDim_localizationAtPrime`
- Pointwise formulas are stated at `PrimeSpectrum`, while the closed-point specialization is
  owned by `MaximalSpectrum`; a finite-type `k`-algebra presentation supplies hypotheses only.

### `RingTheory.TensorProduct`
- re-exports `RingTheory.TensorProduct.MvPolynomial`

### `RingTheory.Localization.TensorProduct`
- `Algebra.isLocalization_tensor_right_of_isLocalization`

### `RingTheory.Topology.Adic`
- `TopologicalRing.Ideal.IsIdealOfDefinition`, `TopologicalRing.IsPreadicRing`
- `TopologicalRing.IsAdicRing`, `RingHom.continuous_adic_iff_exists_pow_map_le`

### `RingTheory.Smooth.Adic`
- `RingHom.formally_smooth_for_adic`, its base-change and continuous-lifting API
- `RingHom.adicCompletionMap` and its quotient-level computation API

### `RingTheory.DiscreteValuationRing.Extension`
- `IsExtensionOfDiscreteValuationRings`, `ramificationIndex`, `residueDegree`
- `WeaklyUnramified`, integral-closure instances, and tower formulas

## 迁移旧代码

```lean
-- 旧：
import stacks_project.Chap10.Definition_10_160_1
-- 新：
import ReasLib.RingTheory.Completion.LocalRing

-- 旧：通过 Chap10 取得 adic completion 的 faithfully-flatness
import stacks_project.Chap10.Lemma_10_97_3
-- 新：直接取得中性 owner
import ReasLib.RingTheory.Completion.FaithfullyFlat

-- 旧：通过 Chap10 取得 quotient-spectrum comparison
import stacks_project.Chap10.Lemma_10_17_7
-- 新：直接取得中性 owner
import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum

-- 旧：
import stacks_project.Chap10.Definition_10_104_6
-- 新：
import ReasLib.RingTheory.CohenMacaulay.Ring

-- 旧：Smooth 下的历史兼容路径
import ReasLib.RingTheory.Smooth.EssFinitePresentation
-- 新：中性的 essential finite-presentation owner
import ReasLib.RingTheory.EssentialFiniteness

-- 旧：
import stacks_project.Chap33.Definition_33_39_3
-- 新：
import ReasLib.RingTheory.Normalization
```
