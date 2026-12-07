# API Rationale: Lemma 15.105.23

| Recalled API | Design reason |
|---|---|
| `typed specialization of RingHom.IsIntegral.henselianLocalRing` | An integral map to a domain transfers henselian-local structure as a canonical target property. |
| `typed specialization of RingHom.IsIntegral.isLocalHom_of_henselian` | The same hypotheses imply locality of the explicit ring homomorphism. |
| `typed specialization of RingHom.IsIntegral.strictHenselianLocalRing` | Strict henselianity transfers to the integral domain target without extra finite or separability assumptions. |
| `typed specialization of RingHom.IsIntegral.residueFieldMap_isPurelyInseparable` | The residue-field conclusion combines the transferred henselian structure with the canonical local-map proof. |

The first three APIs are atomic because structure transfer, locality, and strict transfer have
independent consumers.  The final source check uses one local `HenselianLocalRing B` pin: its base
ring is determined by `f` but cannot be recovered from an instance head on `B`, so registering the
general transfer globally would be ambiguous.  No such instance is exported.
