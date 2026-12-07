# Lemma 15.61.6 integration

This facade recalls a single localization criterion and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.Tor.IsIndependent.tfae_localization` | One `List.TFAE` keeps global Tor independence, compatible prime-local independence, and localization of every positive Tor object logically synchronized, avoiding several one-way chapter lemmas. |

Dependent localization algebra instances are proof-local orientation pins and are not exported.
