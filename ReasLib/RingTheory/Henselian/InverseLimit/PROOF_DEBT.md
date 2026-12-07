# Inverse-limit henselianity: API design and proof debt

This leaf owns both the general inverse-limit theorem from tag `0EM6` and the sequential
surjective-system conclusions from tag `0CT7`.  All three public conclusions are propositions;
the file introduces no chosen limit, inverse, or lifting data.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `CategoryTheory.SequentialInverseSystem.transitionMap_ker_isLocallyNilpotent` | 5/5 | Long-transition stability is useful independently of henselianity.  It consumes the canonical system predicate `KernelLocallyNilpotent`, so callers do not repeat a raw `∀ n` condition, while `n`, `m`, and `n ≤ m` remain explicit noncanonical data. | `:= sorry` |
| `CategoryTheory.SequentialInverseSystem.limitProjection_ker_henselianRing` | 5/5 | This is the reusable 0CT7 conclusion attached to the inverse system itself.  `Surjective` and `KernelLocallyNilpotent` are explicit propositions rather than instances because neither proof is determined by the result type; the chosen projection stage is also explicit. | `:= sorry` |
| `HenselianRing.inverseLimit` | 5/5 | The general compatible-family theorem belongs to the result predicate namespace.  The family of ideals and its compatibility proof are explicit, while stagewise henselianity is canonical structural input and remains an instance family. | `:= sorry` |

The sequential owner uses `Ideal.IsLocallyNilpotent` instead of exposing its implementation as
containment in the nilradical.  This keeps the API stable if the predicate gains further
computation lemmas.  The general and sequential theorems share a leaf because both concern
henselian ideals in categorical inverse limits, but their hypotheses are not conflated.

## Exact proof-unit manifest

All declarations are in `ReasLib/RingTheory/Henselian/InverseLimit.lean`.

1. `CategoryTheory.SequentialInverseSystem.transitionMap_ker_isLocallyNilpotent` -- propagate
   local nilpotence through a finite composite of successor transitions.
2. `CategoryTheory.SequentialInverseSystem.limitProjection_ker_henselianRing` -- prove the
   henselian-pair criterion for the kernel of a selected limit projection.
3. `HenselianRing.inverseLimit` -- prove henselianity for the intersection of the pulled-back
   stage ideals.
