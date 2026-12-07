# Lemma 15.67.8 integration

This facade recalls bounded termwise Tor-amplitude assembly; all truncation-induction debt stays in
ReasLib.

| Recalled API | Design reason |
|---|---|
| `HasTorAmplitudeIn.of_bounded_of_termwise` | The typed theorem preserves the common interval after compensating each complex degree by `a-i` and `b-i`, centralizing endpoint arithmetic. |
| `HasFiniteTorDimension.of_bounded_of_termwise` | This weaker consequence forgets the chosen common interval when only finiteness of Tor dimension is required. |
| `HasTorAmplitudeIn.of_isZero` | The zero-object base case is exposed independently because bounded induction repeatedly needs arbitrary intervals for vanishing terms. |
