# Proof Debt: Tor Amplitude of Naive Cotangent Objects

Every row corresponds to one proposition-valued theorem in `NaiveComplex/TorAmplitude.lean`
whose body is `:= sorry`.  The canonical naive cotangent object is imported data; this leaf does
not select a complex or comparison morphism by choice.

| Namespace | Proof unit | Required mathematical content |
|---|---|---|
| `RingHom.NaiveCotangent` | `isPerfect_of_lci` | Build local two-term finite-projective presentation models for an LCI map and descend perfectness. |
| `RingHom.NaiveCotangent` | `hasTorAmplitudeIn_of_lci` | Use the same models to prove Tor amplitude in `[-1, 0]`, detected locally. |
| `RingHom.NaiveCotangent` | `isPerfect_and_hasTorAmplitudeIn_of_lci` | Pair the two LCI components. |
| `RingHom.NaiveCotangent` | `isPerfect_of_syntomic` | Apply the LCI perfectness theorem to the LCI component of a syntomic map. |
| `RingHom.NaiveCotangent` | `hasTorAmplitudeIn_of_syntomic` | Apply the LCI Tor-amplitude theorem to the LCI component of a syntomic map. |
| `RingHom.NaiveCotangent` | `isPerfect_and_hasTorAmplitudeIn_of_syntomic` | Pair the two syntomic components. |
| `RingHom.IsPerfectRingMap.NaiveCotangent` | `lci_of_hasTorAmplitudeIn` | Use Noetherian perfect-presentation and cotangent criteria to recover the LCI condition. |
| `RingHom.IsPerfectRingMap.NaiveCotangent` | `isPerfect_of_hasTorAmplitudeIn` | Reduce to the preceding LCI theorem and LCI perfectness. |
| `RingHom.IsPerfectRingMap.NaiveCotangent` | `hasTorAmplitudeIn_iff_isPerfect_and` | Add or project the perfectness conjunct. |
| `RingHom.IsPerfectRingMap.NaiveCotangent` | `hasTorAmplitudeIn_iff_lci` | Combine the perfect-map converse with LCI Tor amplitude. |
| `RingHom.IsPerfectRingMap.NaiveCotangent` | `isPerfect_and_hasTorAmplitudeIn_iff_lci` | Compose the preceding two equivalences. |
| `RingHom.Flat.NaiveCotangent` | `isPerfect_of_hasTorAmplitudeIn` | Combine finite-presentation pseudo-coherence with finite Tor amplitude. |
| `RingHom.Flat.NaiveCotangent` | `syntomic_of_hasTorAmplitudeIn` | Combine the LCI conclusion with flat finite presentation. |
| `RingHom.Flat.NaiveCotangent` | `lci_of_hasTorAmplitudeIn` | Apply the presentation-level conormal projectivity criterion under flatness. |
| `RingHom.Flat.NaiveCotangent` | `hasTorAmplitudeIn_iff_isPerfect_and` | Add or project the perfectness conjunct. |
| `RingHom.Flat.NaiveCotangent` | `hasTorAmplitudeIn_iff_syntomic` | Combine the Tor-amplitude-to-syntomic theorem with syntomic Tor amplitude. |
| `RingHom.Flat.NaiveCotangent` | `hasTorAmplitudeIn_iff_lci` | Combine the Tor-amplitude-to-LCI theorem with LCI Tor amplitude. |
| `RingHom.Flat.NaiveCotangent` | `isPerfect_and_hasTorAmplitudeIn_iff_syntomic` | Compose the perfectness-conjunction and syntomic equivalences. |
| `RingHom.Flat.NaiveCotangent` | `isPerfect_and_hasTorAmplitudeIn_iff_lci` | Compose the perfectness-conjunction and LCI equivalences. |
