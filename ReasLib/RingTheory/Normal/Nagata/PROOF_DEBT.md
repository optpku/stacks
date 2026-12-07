# Nagata and Japanese-ring API notes

`Nagata.lean` is the concept owner for the two Prop classes recalled by
Definition 10.162.1. Its declarations contain no statement-stage proof
placeholders in the carrier or class data; the existing finite-extension
instance proof is computationally transparent up to the standard choice and
quotient axioms.

## API rationale

| Declaration | Reuse | Reuse reason |
| --- | --- | --- |
| `IsN1Ring` / `IsN2Ring` | 5/5 | The N-1/N-2 conditions are separate canonical predicates, so downstream results can ask for exactly the normalization finiteness level they need instead of unpacking a textbook disjunction. |
| `UniversallyJapaneseRing` | 5/5 | This is the ring-level property quantified over all finite-type domain algebras; keeping the quantification in the class field makes the instance `finiteType_algebra_isN2Ring` available through ordinary typeclass search. |
| `NagataRing` | 5/5 | The Noetherian parent and prime-quotient N-2 condition are the standard structural definition. Chap15's `NagataRing A ∨ NagataRing B` remains a source-facing hypothesis, while the selected branch is installed only locally in that proof. |
| `IsN2Ring.integralClosure_finite_of_finiteDimensional` | 4/5 | The theorem is universe-polymorphic and exposes the finite-extension consequence without forcing callers to use the class field at a fixed universe. |

## Proof-unit manifest

| File | Declaration | Status |
| --- | --- | --- |
| `ReasLib/RingTheory/Normal/Nagata.lean` | `IsN1Ring`, `IsN2Ring`, `UniversallyJapaneseRing`, `NagataRing` | canonical Prop owners |
| `ReasLib/RingTheory/Normal/Nagata.lean` | `IsN2Ring.integralClosure_finite_of_finiteDimensional` | existing proof, smoke-checked |
| `stacks_project/Chap15/Lemma_15_117_9.lean` | direct owner import of `NagataRing` | migrated import |

## Formal-fiber API rationale

| Declaration | Reuse | Reuse reason |
| --- | --- | --- |
| `NagataRing.iff_geometricallyReducedFormalFibers` | 5/5 | The equivalence is the canonical local criterion: Noetherianity is explicit because neither side alone should be used to synthesize it during an iff rewrite. |
| `NagataRing.geometricallyReducedFormalFibers` | 5/5 | The forward direction omits a redundant Noetherian parameter because `NagataRing` already extends `IsNoetherianRing`; naming it avoids repeated iff projections. |
| `NagataRing.of_geometricallyReducedFormalFibers` | 5/5 | The reverse constructor keeps `IsNoetherianRing` explicit as canonical ambient structure and accepts the formal-fiber fact as ordinary evidence rather than an ad hoc local instance. |

These three declarations are proposition-valued and do not export any selected prime or finite
normalization data.

## Formal-fiber proof-unit manifest

| File | Declaration | Status |
| --- | --- | --- |
| `ReasLib/RingTheory/Normal/Nagata/FormalFiber.lean` | `NagataRing.iff_geometricallyReducedFormalFibers` | `:= sorry`; prove the local Nagata/formal-fiber equivalence. |
| `ReasLib/RingTheory/Normal/Nagata/FormalFiber.lean` | `NagataRing.geometricallyReducedFormalFibers` | `:= sorry`; take the forward implication without restating Noetherianity. |
| `ReasLib/RingTheory/Normal/Nagata/FormalFiber.lean` | `NagataRing.of_geometricallyReducedFormalFibers` | `:= sorry`; take the reverse implication from explicit formal-fiber evidence. |
