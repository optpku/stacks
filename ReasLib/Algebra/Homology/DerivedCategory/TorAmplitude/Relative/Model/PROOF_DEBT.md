# Proof Debt: Models for Relative Finite Tor Dimension

| API | Design reason |
|---|---|
| `HasTorAmplitudeGEAlong.truncGE_model` | Records the smart-truncation comparison and bounded relative-flat model produced from a chosen upper model. |
| `HasFiniteTorDimensionAlong.exists_flat_model` | States the genuinely existential bounded relative-flat model theorem for a flat ring map. |
| `HasFiniteTorDimensionOver.exists_flat_model` | Gives the algebra-map specialization required by the source. |

All three declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/Relative/Model.lean`
have body exactly `:= sorry`.  Their existential witnesses are the mathematical conclusions of
the source theorem; no public complex, comparison isomorphism, or choice-based datum is defined
from these propositions.
