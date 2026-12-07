# API rationale: iterated principal-localization coefficient equivalence

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `Localization.Away.Iterated.coefficientEquiv` | 5/5 | The overlap ring has two useful presentations: first localize at `a` and then at the image of `b`, or localize once at `a * b`.  A single canonical `AlgEquiv` prevents every gluing construction from choosing and transporting its own comparison map. |
| `Localization.Away.Iterated.coefficientEquiv_apply_algebraMap` | 5/5 | Scalar compatibility is the stable boundary for composing extension-of-scalars functors and proves that the equivalence has the intended `Localization.Away a`-algebra orientation. |
| `Localization.Away.Iterated.coefficientEquiv_apply_mk'` | 5/5 | The representative formula normalizes overlap maps without unfolding localization quotients or the implementation of `IsLocalization.algEquiv`. |
| `Localization.Away.Iterated.coefficientEquiv_symm_apply_mk'` | 4/5 | Gluing comparisons use both directions of the equivalence.  Naming the inverse formula avoids repeated symmetry and injectivity arguments at each cocycle edge. |
| `Localization.Away.denominatorEquiv` | 4/5 | A ring map sends `a * b` to an element propositionally equal, but not definitionally equal, to `φ a * φ b`.  A named algebra transport keeps this unavoidable index equality out of all module and category data. |
| `Localization.Away.productMap` | 5/5 | Pairwise gluing is indexed by the literal product `φ a * φ b`.  This map is the canonical localized ring map with exactly that codomain, so downstream base-change squares need no `eqToHom` or exposed cast. |
| `Localization.Away.productMap_comp_algebraMap` | 5/5 | This equality is precisely the coherence input for `ModuleCat.extendScalarsCommSq`; it remains an explicit proposition because the same four rings can carry several comparison squares. |

The data owner is `coefficientEquiv`, built directly from
`IsLocalization.algEquiv`.  Its source already has the canonical localization
structure.  Its target uses the named `rightAlgebra a b`, because
`Localization.Away (a * b)` can carry more than one algebra action from a
principal chart and no such orientation should be installed globally.

The public API retains the weakest assumptions of the underlying localization
construction: `[CommSemiring R]`.  It does not require nontriviality,
Noetherianity, finiteness, a covering condition, or a commutative ring.  The
elements `a` and `b` are explicit because they determine the two concrete
localization presentations.

`coefficientEquiv` may report `sorryAx` while
`coefficientIsLocalization` remains a deferred Prop-valued certificate.  This
does not hide any carrier, map, inverse, or representative: the equivalence is
the canonical `IsLocalization.algEquiv`, and only its localization laws are
proof debt.  The three formulas below are Prop-valued rewrite interfaces.

`denominatorEquiv` is equality transport and has no proof placeholder in its
data.  `productMap` composes the ordinary `Localization.awayMap` with this
transport, rather than defining a second localization lift.  Thus its
computational content remains canonical even while its coefficient and square
formulas are deferred.

This ring equivalence is the ring-level prerequisite for a canonical
`LocalizedModule.Away.Gluing.baseChange`: each local base-change piece lives
over an iterated coefficient chart, while the overlap datum is indexed by the
single product denominator.

## Proof-unit manifest

- `Localization.Away.Iterated.coefficientEquiv_apply_algebraMap` in
  `ReasLib/RingTheory/Localization/Away/Iterated/Equiv.lean` is `:= sorry`.
- `Localization.Away.Iterated.coefficientEquiv_apply_mk'` in the same file is
  `:= sorry`.
- `Localization.Away.Iterated.coefficientEquiv_symm_apply_mk'` in the same file
  is `:= sorry`.
- `Localization.Away.denominatorEquiv_apply_algebraMap` in the same file is
  `:= sorry`.
- `Localization.Away.productMap_apply_algebraMap` in the same file is
  `:= sorry`.
- `Localization.Away.productMap_comp_algebraMap` in the same file is
  `:= sorry`.

`coefficientEquiv`, `Localization.Away.denominatorEquiv`, and
`Localization.Away.productMap` are explicit data and are not proof units.
