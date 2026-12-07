# Integral henselian-pair transfer proof debt

This leaf owns the henselian-pair transfer along an integral algebra map.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `ideal_map_henselianRing_of_isIntegral` | 5/5 | The mapped ideal and target pair are the canonical output of integral extension.  A global instance is appropriate because `HenselianRing B (Ideal.map (algebraMap A B) I)` is determined by the source pair and algebra map, and downstream pair APIs expect typeclass synthesis. |

The ideal `I` and algebra map remain explicit; `HenselianRing A I` and
`Algebra.IsIntegral A B` are canonical structural inputs.  No finite-type or
Noetherian condition is added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Henselian/IntegralPair.lean` | `ideal_map_henselianRing_of_isIntegral` | `:= sorry` | pending |

The historical Lemma 15.11.8 file contained a completed proof via the Gabber
root criterion.  This row tracks migration of that proof to the canonical
mapped-ideal instance; the output is a Prop-valued class and carries no chosen
root or idempotent datum.
