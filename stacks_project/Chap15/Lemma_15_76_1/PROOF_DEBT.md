# API Rationale: Lemma 15.76.1

| Recalled API | Design reason |
|---|---|
| `CochainComplex.Minus.TermsIn.existsAcyclicLiftModIdeal` | Main bounded-above acyclic lifting theorem with the projective term class explicit. |
| `CochainComplex.Minus.TermsIn.existsAcyclicLiftModIdeal_of_retracts` | Convenience view when the term class is closed under complementary retracts. |
| `CochainComplex.Minus.TermsIn.existsTermLiftModIdeal` | One-term lifting primitive used before assembling the differential. |
| `ModuleCat.ModIdeal.extensionIso` | Canonical quotient-module comparison isomorphism for scalar extension. |
| `ModuleCat.ModIdeal.extensionIso_naturality` | Naturality of the quotient comparison, needed to transport differentials. |
| `ModuleCat.ModIdeal.extension_map_surjective_iff` | Surjectivity bridge between the quotient and scalar-extension presentations. |

The API separates term lifting, complex lifting, and quotient-module transport.  The chapter imports
those owner declarations directly and chooses no lift locally.
