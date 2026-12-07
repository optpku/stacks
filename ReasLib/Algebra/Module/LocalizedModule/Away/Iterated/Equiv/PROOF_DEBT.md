# API rationale: canonical iterated principal-localization equivalence

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `LocalizedModule.Away.Iterated.toMul` | 5/5 | The existing `toMulOfUnits` is the flexible primitive for arbitrary target actions.  `toMul` specializes it to the named canonical right action and hides only the two canonical Prop certificates, giving downstream code a zero-extra-data comparison map. |
| `LocalizedModule.Away.Iterated.toMul_bijective` | 5/5 | Bijectivity is isolated as a proposition so the inverse carried by `mulEquiv` is derived from the explicit comparison map rather than supplied by a placeholder datum. |
| `LocalizedModule.Away.Iterated.mulEquiv` | 5/5 | Pairwise and triple-overlap constructions need an equivalence, not merely a map.  `LinearEquiv.ofBijective` makes its forward map definitionally owned by `toMul` and avoids a second hand-built inverse. |
| `LocalizedModule.Away.Iterated.mulEquiv_toLinearMap` | 5/5 | This is the stable rewrite boundary from equivalence-level gluing formulas to the canonical comparison map. |
| `LocalizedModule.Away.Iterated.mulEquiv_apply_mk` | 5/5 | The generator formula lets later proofs normalize overlap maps without unfolding localization quotients or the chosen inverse. |
| `LocalizedModule.Away.Iterated.mulMk_isLocalizedModule` | 5/5 | This is the principal-denominator bridge from the generic supremum-localization owner to the concrete product chart.  Keeping it Prop-valued avoids inventing a second comparison map. |
| `LocalizedModule.Away.Iterated.baseMulEquiv` | 5/5 | `Gluing.Basic` views its local pieces as base-ring modules, so its overlap carrier is the base-ring iterated localization `M_a` then `M_b`.  This equivalence canonically normalizes that presentation using `LocalizedModule.iteratedMkLinearMap`. |
| `LocalizedModule.Away.Iterated.denominatorEquiv` | 4/5 | Pairwise overlaps use the ordered product `a * b`; the opposite local piece naturally produces `b * a`.  A named equality transport keeps that bookkeeping out of every overlap map. |
| `LocalizedModule.Away.Iterated.ofLocalizedMulEquiv` | 5/5 | For a module already over `R_a`, localization at `b` and at `a * b` agree.  This is the reusable intermediate step between a local module and the product-overlap model. |
| `LocalizedModule.Away.Iterated.leftOverlapEquiv` | 5/5 | This is exactly the `R_(ab)`-linear normalization required for the first side of `Gluing.OverlapIso`; it removes the source chapter's repeated three-equivalence composite. |
| `LocalizedModule.Away.Iterated.rightOverlapEquiv` | 5/5 | The second side additionally needs the commutativity transport `ba = ab`; owning it separately fixes a stable common overlap orientation for cocycles and base change. |

The public result types deliberately contain
`letI := LocalizedModule.Away.Iterated.rightModule a b M`.  The carrier
`LocalizedModule.Away (a * b) M` can admit several scalar actions from
`Localization.Away a`; the right-handed action is canonical for this
comparison but should not be registered globally.  This local pin is thus
part of the mathematical orientation of the API, not ambient instance
rebuilding.

The dependency's `rightModule` is defined directly with
`IsLocalization.Away.awayToAwayRight`, the same ring homomorphism whose
`toAlgebra` view defines `Localization.Away.Iterated.rightAlgebra`.  This
explicit RingHom owner is intentional: `Algebra` is a typeclass interface and
does not carry a `.toRingHom` data projection.

The inputs `a`, `b`, and `M` are explicit concrete data.  The scalar tower and
unit conditions are derived canonical propositions and therefore are not
forced on callers.  No nontriviality, commutative-ring, finiteness, or covering
hypothesis is needed; the API retains the existing `[CommSemiring R]` and
`AddCommMonoid` generality.

`toMul` is explicit data assembled from `toMulOfUnits`.  It inherits
`sorryAx` only through the existing Prop-valued certificates
`rightModule_isScalarTower` and `rightModule_isUnitOn`.  `mulEquiv`
additionally inherits the propositional bijectivity certificate; there is no
placeholder carrier, forward map, or inverse witness package.

This equivalence is required before defining a canonical
`LocalizedModule.Away.Gluing.baseChange`: localizing an already local piece on
an overlap must be compared with localization away from the product
denominator in a fixed scalar orientation.

The lower-level `LocalizedModule.iteratedMkLinearMap` remains the owner of
arbitrary two-submonoid iteration.  `baseMulEquiv` is only its principal-open
specialization and does not duplicate the universal map.  Likewise,
`leftOverlapEquiv` and `rightOverlapEquiv` are deliberately separate: they
share a target but encode different ordered local-piece inputs, so merging
them behind an equality cast would make every downstream cocycle formula
recover that orientation manually.

`IsLocalizedModule` facts are proof inputs to canonical universal-property
equivalences.  Consequently `baseMulEquiv`, `ofLocalizedMulEquiv`, and the two
overlap equivalences may inherit `sorryAx` from Prop-valued localization
certificates, but their carriers and forward maps are not placeholders.

## Proof-unit manifest

- `LocalizedModule.Away.Iterated.toMul_bijective` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Iterated/Equiv.lean` is
  `:= sorry`.
- `LocalizedModule.Away.Iterated.mulEquiv_toLinearMap` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Iterated.mulEquiv_apply_mk` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Iterated.mulMk_isLocalizedModule` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Iterated.baseMulEquiv_apply_mk` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Iterated.denominatorEquiv_apply_mk` in the same file
  is `:= sorry`.
- `LocalizedModule.Away.Iterated.ofLocalizedMulEquiv_apply_mk` in the same
  file is `:= sorry`.
- `LocalizedModule.Away.Iterated.leftOverlapEquiv_apply_mk` in the same file
  is `:= sorry`.
- `LocalizedModule.Away.Iterated.rightOverlapEquiv_apply_mk` in the same file
  is `:= sorry`.

`toMul`, `mulEquiv`, `baseMulEquiv`, `denominatorEquiv`,
`ofLocalizedMulEquiv`, `leftOverlapEquiv`, and `rightOverlapEquiv` are
explicit data definitions, not proof units.
