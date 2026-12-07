# AG-NYLL-05 selective adaptation

License: Apache-2.0. The full NYLL LICENSE and NOTICE are preserved in this directory.

Fixed source: https://github.com/n-yamaguchi-0729/NYLL/tree/8c1b16d10afaca09e0dc72753c6575e230d31a55

- `GroupObject/Points.lean`: the relative-scheme-morphism/Over-morphism equivalence follows `Nyll/AlgebraicCurves/Geometry/Picard/GroupLaw/RelativeGroupLawGrpObj.lean`. Its original header credits Copyright 2026 Anthropic, PBC, identifies FLT revision `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, and credits Naganori Yamaguchi for local adaptation and OpenAI Codex for AI assistance.
- `GroupScheme/Torsion/Points.lean`: the actual fibre/point comparison follows `Nyll/AbelianVarieties/Tate/FullTateModule.lean` (Copyright 2026 Naganori Yamaguchi, all rights reserved; author assisted by OpenAI Codex), lines 42–94. The kernel construction also follows `GroupLaw/Kernel.lean`, which preserves the Anthropic copyright and FLT references.
- `GroupScheme/Torsion/Group.lean`: new adaptation using Mathlib's existing `GrpObj.ofRepresentableBy`, `yonedaGrpObjIsoOfRepresentableBy`, and point-group construction, from Mathlib revision `d1ddae43a4db43e0acf2d9d9e18b54037dbe3ea0`. The original Mathlib modules credit Andrew Yang (2025) and Yaël Dillies (2025).
- `GroupScheme/Torsion/Quotient.lean`: new thin specializations of actual Mathlib additive torsion subgroups and quotient groups. No code from an application or benchmark namespace is imported.
- `GroupTorsionConsumer.lean`: the algebra-extension base equation follows NYLL `GroupLaw/AlgebraicPoints.lean`, lines 162–167, with the original attribution described above.

Changes made in this adaptation: use canonical Mathlib `GrpObj G`/`CommGrpObj G`, with `G : Over S`, over any scheme base; reuse the existing ReasLib `GrpObj.mulBy`; use its actual scheme pullback; prove test-scheme naturality; reconstruct the kernel group by representability; expose genuine torsion and multiples quotients. The NYLL package is not imported.

The unmodified support file `ReasLib/CategoryTheory/Monoidal/Grp/MulBy.lean` is copied solely to make this selective foundation snapshot reproducible. It already belongs to ReasLib at frozen stacks commit `b495dee26439e5422f5bf8b4eeab7c1d039b3af5`, SHA256 `d1e362d2e89cdf5d389b49f500aaaedfc73a04f79398fba2e09e40167b0c83b9`. Do not duplicate it on integration if that canonical module is already present.

No finite-flat, étale, surjectivity, division-point, Galois-descent, or Uniform Mordell–Lang theorem is asserted by this adaptation.

## ReasLib module-presheaf extraction, uml-lib-integration-20261027-1455

The fixed NYLL revision remains `8c1b16d10afaca09e0dc72753c6575e230d31a55`.
Original per-file Anthropic/NYLL notices are preserved in the extracted Lean sources.

- `ReasLib/Algebra/Category/ModuleCat/Presheaf/InternalHom.lean` adapts
  `Nyll/SchemeTheory/Modules/PresheafInternalHom.lean`.
- `ReasLib/Algebra/Category/ModuleCat/Presheaf/InternalHomSheaf.lean` adapts
  `Nyll/SchemeTheory/Modules/InternalHomSheaf.lean`.
- `ReasLib/Algebra/Category/ModuleCat/Presheaf/Sheafification/Tensor.lean` adapts
  `Nyll/SchemeTheory/Modules/Tensor/SheafificationMonoidal.lean`.
- `ReasLib/AlgebraicGeometry/Scheme/Module/Tensor/Sheafification.lean` specializes
  the proved general theorem using the identity-ring-map argument from
  `Nyll/SchemeTheory/Modules/Tensor/Monoidal.lean`.

Adaptations: Mathlib 4.32/4.33 API port; module/public-import mode; general algebraic
ownership; explicit monoidal-closed data and locally bijective tensor stability.
No additional global tensor instance is installed. The proved tensor-localization
contract uses a common universe; the existing independent-u/v/w contract and
pullback comparisons retain their separate proof obligations. The module-presheaf
data and proofs are used directly on the actual site of opens of any scheme.
