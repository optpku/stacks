# Proof debt and API rationale: `Ideal.KrullIntersection.Localization`

## Owner and generality

The mathematical owner is `Ideal`: the varying datum is the ideal `I`, and the declarations extend
Mathlib's `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson` API by localizing its ideal-power
intersection.  The file is a `KrullIntersection/Localization` leaf because it contains the
prime-local statement and its principal-open descent, rather than general support or arbitrary
localization infrastructure.

The assumptions are deliberately kept at the following level:

- `[CommRing R]`, `[IsNoetherianRing R]`, and `[Module.Finite R M]` are the canonical hypotheses
  under which Mathlib supplies Krull intersection and finite localization support.
- `p` is explicit because the prime is mathematical input; `[p.IsPrime]` is an inferred coherent
  property needed for `p.primeCompl` and the local-ring structure on the localization.
- `I ≤ p` replaces any global `[IsLocalRing R]` hypothesis.  After localizing at `p`, it is exactly
  what places the image of `I` in the maximal ideal and hence in the Jacobson radical.
- `M` is implicit in the owner API, following `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson`; callers
  select it with `(M := ...)` only when the expected type does not already determine it.  The
  chapter recall keeps `M` explicit to display the source quantification.
- No separate `I.FG`, `Nontrivial R`, local instance, local notation, or auxiliary datum is exposed.
  No new notation or representation is introduced: the API uses `Submodule.localized` and
  `Submonoid.powers` directly.

The leaf imports only Mathlib's `RingTheory.Filtration` and `RingTheory.Support`.  It does not
depend on a chapter module, the concurrently developed `ReasLib.RingTheory.Module.Support` owner,
or an aggregate, so the library dependency direction remains reusable and acyclic.

## API decisions

| API | Classification | Design reason | Downstream use |
| --- | --- | --- | --- |
| `Ideal.iInf_pow_smul_localized_eq_bot_of_le` | `promote` | This is the algebraic core: Krull intersection is applied after localization at the chosen prime.  It contains no choice of principal neighborhood, so later local arguments can reuse it without unpacking an existential witness. | Prime-local arguments about adic separation and support. |
| `Ideal.exists_notMem_iInf_pow_smul_localized_eq_bot` | `promote` | This is the geometric/basic-open consequence.  Finiteness descends prime-local vanishing to some `D(f)` with `f ∉ p`; the witness remains an ordinary existential because the theorem asserts existence rather than canonical data. | `stacks_project.Chap10.Remark_10_51_6` and later neighborhood arguments. |
| `exists_notMem_prime_and_localized_iInf_pow_smul_eq_bot` in the chapter bridge | `source_bridge` | The historical theorem name and explicit `M`/`I`/`p` quantification are part of the Stacks interface.  Its statement is retained with `:= sorry`, while the reusable proof target is the implicit-`M` owner above. | Source traceability and legacy Chapter 10 consumers. |
| `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson` | `reuse_existing` | Mathlib already owns Lemma 10.51.5 (2) at the correct Jacobson-radical level. | Source recall for Lemma 10.51.5 (2). |

No proof-only public helper is retained.  The former proof's local `N`, `Rp`, temporary
subsingleton instances, and intermediate inequalities were implementation details, not API data;
they are classified `remove` from the public surface.  In particular, they do not justify new
instances or notation.

## Proof-unit manifest

Every `:= sorry` introduced by this migration appears exactly once below.  Both units are
Prop-valued and contain no deferred concrete map, carrier, operation, or chosen witness.

| Proof unit | File | Required mathematical content |
| --- | --- | --- |
| `Ideal.iInf_pow_smul_localized_eq_bot_of_le` | `ReasLib/RingTheory/Ideal/KrullIntersection/Localization.lean` | Localize at `p`; map `I` into the maximal ideal of `Localization p.primeCompl`; apply `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson`; compare localization of the intersection with the intersection of the localized powers. |
| `Ideal.exists_notMem_iInf_pow_smul_localized_eq_bot` | `ReasLib/RingTheory/Ideal/KrullIntersection/Localization.lean` | Apply the prime-local theorem to the intersection submodule, identify its localized module as subsingleton, use `LocalizedModule.exists_subsingleton_away`, and transport the resulting subsingleton statement back through `Submodule.localizedEquiv`. |

The source bridge
`stacks_project/Chap10/Lemma_10_51_5.lean::exists_notMem_prime_and_localized_iInf_pow_smul_eq_bot`
is a separate Prop-valued proof unit (`:= sorry`); it deliberately does not
reintroduce the former local `N`/localization witness construction.  The
Jacobson clause remains a canonical Mathlib recall and has no new proof debt.
