# Lemma 15.50.8 integration

The chapter directly recalls two permanence theorems and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsHenselizationOf.isGRing` | Ordinary henselization has its own structural namespace; the source G-ring proof is explicit to avoid a hidden-base instance. |
| `IsStrictHenselizationOf.isGRing` | Strict henselization uses different residue-field infrastructure and therefore remains a distinct theorem with the same explicit-source policy. |

