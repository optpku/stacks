# Proof debt: P-rings and formal-fiber permanence

## API design

| Declaration | API reason |
|---|---|
| `FieldAlgebraProperty.HoldsOnFormalFibers` | This transparent `Prop` abbreviation is the local-ring interface: it quantifies directly over fibers of the maximal-ideal completion without introducing a second structure. |
| `IsPRing` | A P-ring is a canonical `Prop` class extending `IsNoetherianRing`; the property `P` is explicit because it selects which formal-fiber condition is being asserted. |
| `FieldAlgebraProperty.HoldsOnPrimePairFibers` | The transparent prime-pair predicate separates the geometric quantification from construction of the `IsPRing` class. |
| `FieldAlgebraProperty.holdsOnFormalFibers_localizationAtPrime_iff` | This is the indexing bridge from primes of `R_p` to primes `q ≤ p` of `R`; it is reusable independently of any P-ring hypothesis. |
| `IsPRing.holdsOnFormalFibers` | The explicit `hR` argument avoids forcing callers to install a temporary P-ring instance when eliminating one proof at a chosen prime. |
| `IsPRing.of_forall_holdsOnFormalFibers` | The construction direction is named separately so callers can assemble the class from prime-local facts. |
| `IsPRing.iff_forall_holdsOnFormalFibers` | The symmetric defining criterion supports rewriting while the directional APIs support term construction. |
| `IsPRing.holdsOnPrimePairFibers` | This fine-grained eliminator exposes the global prime-pair condition from an explicit P-ring proof. |
| `IsPRing.of_holdsOnPrimePairFibers` | The converse builds the class from the transparent prime-pair predicate. |
| `IsPRing.iff_holdsOnPrimePairFibers` | This is the source-facing criterion for Lemma 15.51.1. |
| `IsPRing.localizationAtPrime` | Prime localization is named as a directional permanence theorem because consumers commonly need a single localized P-ring. |
| `IsPRing.of_localizationsAtPrime` | The converse retains an explicit family of proofs and the ambient Noetherian instance, avoiding a global instance with recursive search behavior. |
| `FieldAlgebraProperty.fiber_tfae` | `List.TFAE` preserves the three genuinely equivalent fiber, prime-local, and maximal-local formulations without privileging one as a definition. |
| `FieldAlgebraProperty.QuasiFiniteAt.formalFiber` | This is the pointwise quasi-finite transfer primitive, with prime comparison data explicit and only the two law classes it uses. |
| `FieldAlgebraProperty.QuasiFiniteAt.formalFibers` | The all-fibers companion packages repeated pointwise transfer at a target prime. |
| `IsPRing.of_quasiFinite` | The source P-ring proof is the sole Noetherian input; no redundant `[IsNoetherianRing R]` is required.  The theorem remains explicit rather than an instance because the target does not determine its base. |
| `IsPRing.iff_forall_maximal_holdsOnFormalFibers` | The theorem requests only regular-fiber ascent and faithfully flat descent, keeping unused laws out of maximal-local detection. |
| `IsPRing.localizationAtMaximal_iff_holdsOnFormalFibers` | The fixed-maximal specialization avoids consumers reconstructing a prime-local equivalence and maximality transport. |
| `IsPRing.of_essFiniteType` | The ring-level permanence theorem requests exactly base change, locality, regular ascent, and flat descent.  Its source proof is explicit to avoid hidden-base ambiguity. |
| `IsPRing.adicCompletionFiber` | The ideal and prime are the genuine selected inputs; locality and faithfully flat descent are the only property laws exposed. |
| `IsPairHenselization.isPRing` | The structural namespace owns the result for any intrinsic pair henselization, independent of a chosen categorical construction. |
| `IsHenselizationOf.isPRing` | Ordinary henselization permanence keeps the source P-ring proof explicit and uses the same-universe signature of the current generic machine. |
| `IsStrictHenselizationOf.isPRing` | Strict henselization is separate because it uses distinct residue-field/separability infrastructure, while retaining the same API policy. |

The directional theorems deliberately accept explicit P-ring proofs.  This keeps downstream proof
terms local and avoids adding `letI` merely to eliminate a class-shaped proposition.  Predicates
that are genuinely canonical for a ring remain classes; comparison data and selected primes remain
ordinary explicit arguments.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `FieldAlgebraProperty.holdsOnFormalFibers_localizationAtPrime_iff` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Reindex primes and identify residue-field fibers across localization at `p`. |
| `IsPRing.holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Translate the class field through the localization indexing equivalence. |
| `IsPRing.of_forall_holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Package the prime-local hypotheses into `IsPRing`. |
| `IsPRing.iff_forall_holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Combine the preceding construction and elimination directions. |
| `IsPRing.holdsOnPrimePairFibers` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Expand each prime-local formal-fiber condition into a pair-of-primes condition. |
| `IsPRing.of_holdsOnPrimePairFibers` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Reassemble prime-local formal fibers from the pair-of-primes predicate. |
| `IsPRing.iff_holdsOnPrimePairFibers` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Combine the two prime-pair directions. |
| `IsPRing.localizationAtPrime` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Restrict the prime-pair condition to primes below the selected prime. |
| `IsPRing.of_localizationsAtPrime` | `ReasLib/RingTheory/FormalFiber/PRing.lean` | Recover every prime-pair fiber from the corresponding localized P-ring. |
| `FieldAlgebraProperty.fiber_tfae` | `ReasLib/RingTheory/FormalFiber/LocalCriterion.lean` | Prove the local criterion between whole fibers, prime-local fibers, and maximal-local fibers. |
| `FieldAlgebraProperty.QuasiFiniteAt.formalFiber` | `ReasLib/RingTheory/FormalFiber/QuasiFinite.lean` | Compare residue fields and fibers under a quasi-finite map and apply base change/locality. |
| `FieldAlgebraProperty.QuasiFiniteAt.formalFibers` | `ReasLib/RingTheory/FormalFiber/QuasiFinite.lean` | Apply the pointwise theorem to every target formal fiber. |
| `IsPRing.of_quasiFinite` | `ReasLib/RingTheory/FormalFiber/QuasiFinite.lean` | Install Noetherianity from `hR`, transfer all prime-local formal fibers, and package the target P-ring. |
| `IsPRing.iff_forall_maximal_holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/Maximal.lean` | Use regular ascent and faithfully flat descent to detect the property at maximal localizations. |
| `IsPRing.localizationAtMaximal_iff_holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/Maximal.lean` | Specialize maximal-local detection to one maximal ideal. |
| `IsPRing.of_essFiniteType` | `ReasLib/RingTheory/FormalFiber/EssFiniteType.lean` | Reduce essentially finite type maps to quasi-finite pieces and use maximal-local detection. |
| `IsPRing.adicCompletionFiber` | `ReasLib/RingTheory/FormalFiber/PRing/Completion.lean` | Compare the chosen adic-completion fiber with prime-local formal fibers and descend the property. |
| `IsPairHenselization.isPRing` | `ReasLib/RingTheory/FormalFiber/PRing/PairHenselization.lean` | Transfer formal-fiber properties through an intrinsic pair henselization. |
| `IsHenselizationOf.isPRing` | `ReasLib/RingTheory/FormalFiber/PRing/Henselization.lean` | Specialize pair/local permanence to an ordinary henselization. |
| `IsStrictHenselizationOf.isPRing` | `ReasLib/RingTheory/FormalFiber/PRing/Henselization.lean` | Apply the strict-henselization comparison and separable-extension law. |

