# Finite-type transport API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `Algebra.FiniteType.of_algEquiv` | `promote` | Base-change along an algebra equivalence is independent of graded-algebra or Chap10 namespaces and is useful for any finite-type algebra. |

## API design reasons

- The theorem keeps the target `T`-algebra structure and the scalar tower `R → T → A` as explicit
  hypotheses.  An algebra equivalence changes the presentation of the base, but must not silently
  replace an existing action on `A`.
- The declaration is a theorem rather than a global instance: registering every equivalence-derived
  finite-type fact would create search diamonds and make the chosen base opaque.  Callers can install
  the result locally at a genuine derived-data boundary.
- The neutral owner lives under `Algebra.FiniteType`; graded specializations import it instead of
  making ReasLib depend on a chapter file.

## Deferred obligations

The theorem body is statement-stage proof debt; no algebra structure or generator witness is hidden
behind `sorry`.

## Artin--Tate descent (Stacks 00IS)

### API rationale

`Subalgebra.finiteType_of_finite` is the reusable owner for Lemma 10.51.7.  The intermediate
`T : Subalgebra R S` is explicit because it is the mathematical object being descended; `R`,
`S`, and `[Module.Finite T S]` remain implicit or instance parameters because they are determined
by that object and its ambient algebra.  The assumptions are the weakest ones exposed by
Mathlib's `fg_of_fg_of_fg`: `[CommRing R]`, `[CommRing S]`, `[Algebra R S]`,
`[IsNoetherianRing R]`, and `[Algebra.FiniteType R S]`.

The owner is a proposition-valued thin bridge over Mathlib's Artin--Tate primitive.  Its deferred
proof only transports the canonical `Subalgebra.FG` result through
`Subalgebra.fg_iff_finiteType`, using `Algebra.FiniteType.out`, `Module.Finite.fg_top`, and
`Subtype.val_injective`; no generator witness or algebra structure is hidden behind the API.
It is a theorem, not an instance, to avoid a global search edge for every module-finite
intermediate subalgebra.

The owner lives under `Subalgebra` in this neutral leaf so downstream files import it directly
without depending on Chap10.  The chapter file is a tagged recall of the exact owner type, and
`Chap15/Lemma_15_5_1.lean` is a clean direct consumer.

### Reuse assessment

| Declaration | Action | Evidence |
| --- | --- | --- |
| `Subalgebra.finiteType_of_finite` | promote | Clean source `Chap10/Lemma_10_51_7_Artin_Tate.lean` and clean exact consumer `Chap15/Lemma_15_5_1.lean:181`. |

### Proof-unit manifest

| File | Declaration | Deferred body |
| --- | --- | --- |
| `ReasLib/RingTheory/FiniteType/ArtinTate.lean` | `Subalgebra.finiteType_of_finite` | `:= sorry` |

The Chap10 source is recall-only and adds no proof debt; the Chap15 consumer keeps its existing
proof and only changes its import edge.  In that consumer, the local `Algebra C B` and
`Module.Finite C B` instances are deliberately proof-local bridges extracted from the concrete
finite `AlgHom` payload `g.Finite`; making either a global instance would introduce a competing
algebra action/search edge, and neither is part of the owner theorem's public assumptions.
