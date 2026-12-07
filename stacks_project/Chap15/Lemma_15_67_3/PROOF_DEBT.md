# Lemma 15.67.3 integration

This facade recalls finite-interval flat representatives. All representative complexes and
isomorphisms remain existential in `Prop`, so no model data or proof body is selected here.

| Recalled API | Design reason |
|---|---|
| `hasTorAmplitudeIn_iff_hasFlatRepresentativeIn.trans hasFlatRepresentativeIn_iff` | The composed typed check exactly matches the source's explicit termwise-flat complex formulation while reusing two canonical equivalences. |
| `DerivedCategory.HasFlatRepresentativeIn` | A dedicated proposition packages existence of an interval-supported flat representative without choosing one as data. |
| `DerivedCategory.hasFlatRepresentativeIn_iff` | This equivalence unpacks the proposition to the concrete complex-and-isomorphism form only when a proof needs witnesses. |
| `DerivedCategory.HasTorAmplitudeIn.hasFlatRepresentativeIn` | The forward directional theorem supports direct chaining from Tor amplitude without an intermediate iff rewrite. |
| `DerivedCategory.HasFlatRepresentativeIn.hasTorAmplitudeIn` | The reverse theorem lets construction proofs establish amplitude from an existing representative and keeps the equivalence ergonomic. |
