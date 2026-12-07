# API rationale: square-zero polynomial quotients

| API | Design reason |
| --- | --- |
| `MvPolynomial.SquareZero.relationIdeal` | The relation is a genuine named ideal of the polynomial ring.  It is intentionally a transparent `abbrev`: consumers often present the same ideal literally as `Ideal.span (Set.range fun i ↦ X i ^ 2)`, and quotient representative lemmas should match that expression without a rewrite or cast. |
| `relationIdeal_le_ker_of_X_sq` / `relationIdeal_le_ker_eval₂` / `relationIdeal_le_ker_eval₂_zero` | The relation ideal and its kernel criteria live at the polynomial-algebra layer, where `CommSemiring` is sufficient.  The first accepts an arbitrary annihilating `AlgHom` and names the actual polynomial generator `X`; the evaluation theorem is a convenience specialization, with a zero-evaluation instance for the augmentation.  Later quotient constructions therefore do not force downstream maps into an evaluation-only interface. |
| `MvPolynomial.SquareZero.Quotient` | The quotient is parameterized by an arbitrary index type `σ`; `ℕ` is only the source example.  A type abbreviation keeps ordinary quotient operations and the canonical `Ideal.Quotient` API visible instead of hiding the carrier in a package. |
| `MvPolynomial.SquareZero.generator` / `generator_sq` | Downstream proofs repeatedly use the image of a coordinate and its square-zero law.  The owner-scoped name avoids the chapter-specific `infiniteSquareZeroPolynomialQuotient` prefix while leaving `MvPolynomial.X` available for representatives; `variable` is reserved by Lean's declaration syntax. |
| `lift` / `lift_apply_mk` / `lift_generator` / `lift_algebraMap` / `lift_comp_mkₐ` / `lift_unique` / `hom_ext` | `lift` is the quotient universal property for any `k`-algebra map whose kernel contains `relationIdeal`; it is deliberately below the `eval₂` convenience layer.  The carrier supplied by `Ideal.Quotient` requires `CommRing k`, while the target only needs `Semiring` plus `Algebra k A`.  Representative, generator, coefficient, composition, uniqueness, and extensionality specs expose the reusable API without a public choice of representatives. |
| `lift_eval₂` / `lift_eval₂_apply_mk` / `lift_eval₂_generator` / `lift_eval₂_algebraMap` | This is the source-friendly evaluation specialization of `lift`.  Keeping it as a named convenience preserves the common square-zero family workflow while leaving arbitrary quotient maps on the generic owner; its target uses the weaker `CommSemiring` assumptions required by `MvPolynomial.eval₂AlgHom`.  The representative, variable, and coefficient-section specs form a symmetric small API. |
| `augmentation` / `augmentationAlgHom` / `augmentation_apply_mk` / `augmentation_apply_algebraMap` / `augmentation_rightInverse_algebraMap` | The constant coefficient map is the canonical map back to the coefficient ring.  `augmentationAlgHom` is the single data owner, obtained from the generic quotient lift at zero; `augmentation` is only its source-facing `RingHom` projection.  Representative and coefficient-section computations are the stable spec API; the right-inverse form also avoids a hidden `Classical.choice` witness when constructing the residue-field equivalence. |
| `relationIdeal_mem_ker_constantCoeff` / `relationIdeal_mem_ker_constantCoeff_algHom` | These are pointwise source/spec views of the two zero-evaluation maps.  They complement the subset-level kernel criteria when a downstream proof is already holding a membership witness, without making either pointwise formulation the quotient data owner. |
| `augmentationAlgHom_toRingHom` / `augmentationAlgHom_apply_*` | The quotient has a canonical `k`-algebra map, not merely an unbundled ring map.  The explicit projection and representative/section specs make the bundled and source-facing presentations interchangeable without duplicating quotient data.  The map formula is concrete; `#print axioms` reports `sorryAx` only because the zero-evaluation kernel criterion is a separate Prop-valued proof unit. |
| `quotient_nontrivial` | Nontriviality is a coherent property of this canonical quotient whenever the coefficient `CommRing` is nontrivial.  Registering it globally removes repeated local `letI` declarations and lets typeclass-driven APIs elaborate downstream. |
| `isNilpotent_of_augmentation_eq_zero` / `isUnit_iff_augmentation_isUnit` / `isUnit_iff_augmentation_ne_zero` | The nilpotent-kernel and unit criteria are layered: the first two work for any commutative coefficient ring, while the last is the short field-facing specialization.  This keeps field assumptions out of algebraic consumers. |
| `augmentation_isLocalHom` / `quotient_isLocalRing` | The unit criterion makes augmentation a local hom over every coefficient `CommRing`, without assuming either ring is local.  If `k` is local, Mathlib's `RingHom.domain_isLocalRing` then supplies the quotient's canonical local-ring instance; restricting these APIs to fields would hide the actual instance boundary. |
| `maximalIdeal_eq_comap_augmentation` / `maximalIdeal_eq_ker_augmentation` | The comap formula is the correct normal form over an arbitrary local coefficient ring.  The kernel formula is intentionally the field specialization, where `maximalIdeal k = ⊥`; separating them prevents the false suggestion that augmentation has maximal kernel over every local base. |
| `generator_mem_maximalIdeal` | This is the elementwise interface used by module and ideal proofs.  It only needs the coefficient ring to be local, and it is kept beside the ideal equalities because downstream consumers should not have to reopen `span` membership merely to place one canonical generator in the maximal ideal. |
| `ker_augmentation_eq_span_generators` / `maximalIdeal_eq_span_generators` | The kernel and generator forms support both algebraic and local-ring consumers.  Keeping both directions avoids recurring `rw` orientation and quotient-map transport boilerplate; only the maximal-ideal form retains `[Field k]`. |
| `exists_generator_mul_ne_zero` | This is the reusable fresh-variable lemma behind the self-associated-prime counterexample.  `[Infinite σ]` is the exact semantic source of a fresh index, while `[Nontrivial k]` prevents a zero coefficient ring from invalidating the nonzero-product conclusion. |
| `prod_generator_ne_zero` | A `Finset σ` already packages distinctness, so the squarefree-product primitive needs neither an order nor a `DecidableEq σ` parameter.  It only assumes a nontrivial coefficient `CommRing`; infinitude belongs to the separate fresh-generator API. |
| `generator_torsion_radical_eq_ker_augmentation_radical` / `generator_torsion_radical_eq_maximalIdeal` | The presentation-level fact is first stated over every `CommRing` as equality with the radical of the augmentation kernel.  The maximal-ideal form is the short field specialization consumed by associated-prime arguments; this separation keeps locality out of the reusable algebraic core. |
| `residueFieldEquiv` / `residueFieldAlgEquiv` / `residueFieldAlgEquiv_toRingEquiv` | The residue-field object is a canonical output of the local-ring owner.  Its forward map is the quotient augmentation and its inverse uses the explicit algebra-map section, so no selected polynomial representative is exposed.  The `AlgEquiv` is the primary bundled form for scalar and base-change APIs, while the projection theorem keeps existing `RingEquiv` consumers definitionally insulated. |
| `associatedPrimesOfModule_self_eq_empty` | The failure requires a genuinely infinite index type and a nontrivial coefficient ring to choose a fresh variable; `[Infinite σ] [Nontrivial k]` are therefore retained while the source's field assumption is removed.  The theorem belongs under the square-zero owner because it depends on the presentation, while the domain/torsion-free singleton fact lives under `AssociatedPrime.Domain`. |
| `comap_not_superset` | This is the source counterexample in its reusable set-theoretic form.  It keeps the direction and `Ideal.comap` modeling explicit, so downstream restriction statements can consume it without a chapter wrapper. |

`Ideal.Quotient` is a ring quotient in Mathlib, so `CommRing k` is the correct boundary for the
quotient data; pretending this is a `CommSemiring` quotient would change the carrier model.  The
explicit `Mathlib.RingTheory.MvPolynomial.Ideal` and `Mathlib.Algebra.MvPolynomial.Eval` imports
keep the `MvPolynomial` carrier, `X`, evaluation, and `constantCoeff` dependencies visible at this
owner instead of relying on a transitive chapter import.  The
right-inverse and surjectivity APIs only need that same commutative-ring structure.  Augmentation
is local already at this layer, quotient locality needs only `[IsLocalRing k]`, and the general
maximal-ideal formula is a comap.  Only its kernel specialization, the residue-field identification
with `k`, and the nonzero-unit criterion genuinely retain `[Field k]`.  Concrete data
(`relationIdeal`, `Quotient`, `generator`, `augmentationAlgHom`, and `residueFieldEquiv`) are defined
explicitly.  Remaining `sorry` occurrences are named Prop-valued law, instance, and theorem proof
units; no source-facing chapter module is imported by this owner.  The unique augmentation datum is
`augmentationAlgHom`; `augmentation` is its RingHom projection and compatibility view.

The current proof-unit inventory includes `relationIdeal_mem_ker_constantCoeff`,
`relationIdeal_le_ker_of_X_sq`, `relationIdeal_le_ker_eval₂`,
`relationIdeal_le_ker_eval₂_zero`,
`lift_apply_mk`, `lift_generator`, `lift_algebraMap`, `lift_comp_mkₐ`, `lift_unique`, `hom_ext`,
`lift_eval₂_apply_mk`, `lift_eval₂_generator`, `lift_eval₂_algebraMap`, and
`relationIdeal_mem_ker_constantCoeff_algHom`, `augmentationAlgHom_toRingHom`,
`generator_mem_maximalIdeal`, `prod_generator_ne_zero`,
`generator_torsion_radical_eq_ker_augmentation_radical`,
`generator_torsion_radical_eq_maximalIdeal`, `residueFieldEquiv_apply_algebraMap`,
`residueFieldAlgEquiv_toRingEquiv`, and the remaining specification, locality, residue-field,
and associated-prime theorems in the owner file.  They are intentionally statement-stage `sorry`
units; the quotient, generator, and canonical augmentation AlgHom are data owners rather than
witness placeholders, while `augmentation` is only its RingHom projection.

The concrete datum `lift` has no `sorryAx`: its well-definedness proof is an explicit proposition
input.  `lift_eval₂` reuses the deferred evaluation-kernel proposition and may therefore inherit
that proof debt, but it introduces no hidden computational witness.  The semiring-level relation
ideal is intentionally separate from the commutative-ring quotient boundary; conflating those
layers would either overconstrain polynomial consumers or change the quotient carrier.  The
explicit `.toRingHom` in kernel statements is a projection pin for elaboration, not an extra
mathematical structure.  `augmentationAlgHom_toRingHom` is a compatibility bridge through the
`augmentation` abbrev projection and is expected to reduce to `rfl` when proofs are filled.
The statements keep `MvPolynomial.X` explicit even inside the owner namespace: it distinguishes
the polynomial representative from the quotient-side `generator` and avoids accidental notation
capture in downstream files.

## Source-facing checks and consumer migration

`stacks_project/Chap10/Remark_10_63_12.lean` is a declaration-free facade.  Its
tagged checks instantiate the generic owner at `σ := ℕ` and verify the exact
augmentation, locality, residue-field, base-field associated-prime,
self-associated-prime, and contraction-failure statements from the remark.
There are no chapter-owned proof units or compatibility aliases: the countable
presentation adds no mathematical interface beyond the generic SquareZero
owner.

`stacks_project/Chap15/Example_15_15_5.lean` now imports
`ReasLib.RingTheory.MvPolynomial.SquareZero.Shift` directly. The shift leaf owns the countable
specializations of `Quotient`, its free module, the displayed map, and its cokernel; it does not
repackage `relationIdeal`. The six former local `SMul`/`Module` declarations were removed because
Mathlib already supplies the multiplication module and `Finsupp` module instances. Tag `05BX`
belongs to the reusable Chapter 10 square-zero construction, while the downstream shift clauses
retain tag `05GR`; sharing the lower owner does not merge the source labels.
`stacks_project/Chap31/Example_31_2_7.lean` likewise imports this leaf directly and uses the
canonical local-ring, maximal-ideal, generator-square, and self-associated-prime APIs; this removes
the reverse Chapter 10/15 dependency without changing its five source statements.

The Chap15 example no longer owns polynomial monomial-membership proofs, a quotient-kernel
transport proof, a prefix-product nonvanishing lemma, or a one-variable torsion-radical proof.
Those proof units are represented by `prod_generator_ne_zero`,
`ker_augmentation_eq_span_generators`, and `generator_torsion_radical_eq_maximalIdeal`; the
source-specific shift and its module-theoretic consequences are now isolated in the dedicated
`SquareZero.Shift` leaf.
