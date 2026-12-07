# API Rationale: Lemma 15.85.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.two_term_ext1_annihilated_tfae` | Three-way equivalence between Ext annihilation and free/projective representative factorization. |
| `CategoryTheory.two_term_ext1_annihilated_tfae_of_isNoetherianRing` | Five-way Noetherian refinement including finite tests and finite representatives. |
| `CategoryTheory.twoTermExtOneAnnihilatedByIdeal` | Canonical pointwise Ext-annihilation predicate for all target modules. |
| `CategoryTheory.admits_two_term_free_representative_with_ideal_factorization` | Existence predicate retaining the representative and factorization as witnesses. |
| `CategoryTheory.all_two_term_projective_representatives_have_ideal_factorization` | Presentation-independent universal factorization predicate. |

The three primitive conditions are independently reusable Props.  TFAE packages their equivalence
once and scales cleanly to the two additional Noetherian conditions.
