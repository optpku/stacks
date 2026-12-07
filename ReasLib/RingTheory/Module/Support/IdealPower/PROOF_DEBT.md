# Proof debt and API rationale: `Module.Support.IdealPower`

## Design decisions

| API | Reason for the chosen layer | Downstream use |
| --- | --- | --- |
| `Module.exists_pow_le_annihilator_iff_support_subset_zeroLocus` | Keeps the carrier arbitrary (`I : Ideal R`) and exposes the radical/annihilator form consumed by support and localization arguments.  `I.FG` is the exact finite-generation hypothesis needed for a uniform power. | Prime-spectrum support arguments in Chap10, Chap15, and later commutative-algebra developments. |
| `Module.exists_pow_smul_top_eq_bot_iff_support_subset_zeroLocus` | Provides the textbook submodule-action spelling as a companion, without making `(I ^ n) • ⊤` the root representation. | Filtration, finite-length, and quotient-module proofs that already speak in submodule actions. |
| `Module.isIdealPowerTorsion_iff_support_subset_zeroLocus` | Extends the finite-module annihilator criterion to arbitrary modules by applying it to cyclic submodules. | The canonical support characterization of ideal-power torsion modules in Lemma 15.89.6. |

The three declarations are proposition-valued proof units and intentionally use `:= sorry` at the
statement stage.  Their non-Prop data (`I`, `M`, and the existential natural number) is explicit and
is not hidden behind a choice package.  The chapter file is now a tagged recall surface; consumers
should import this leaf directly.
