# Proof Debt: Nonzero Ideal Contraction

| File | Declaration | Status |
| --- | --- | --- |
| `Ideal/Contraction.lean` | `Ideal.comap_ne_bot_of_localization_etale` | pending etale-to-generic-fiber reduction |
| `Ideal/Contraction.lean` | `Ideal.comap_ne_bot_of_flat_localization_unramified` | pending unramified fiber specialization argument |
| `Ideal/Contraction.lean` | `Ideal.comap_ne_bot_of_flat_localization_quasiFinite` | pending quasi-finite fiber specialization argument |
| `Ideal/Contraction.lean` | `Ideal.comap_ne_bot_of_flat_localization_integral` | pending integral lying-over/incomparability argument |
| `Ideal/Contraction.lean` | `Ideal.comap_ne_bot_of_flat_fiber_specialization_eq` | pending flat generic-fiber reduction |
| `Ideal/Contraction.lean` | `Ideal.comap_ne_bot_of_genericPoint_fiber_specialization_eq` | pending generic-point fiber reduction |
| `Ideal/Contraction.lean` | `Ideal.comap_ne_bot_of_unique_genericFiber` | pending localization-at-the-generic-point endgame |

The historical chapter implementation proved a single disjunctive theorem
covering all seven cases.  These proof units record the extraction of that
completed argument into the new atomic ReasLib interface; they are migration
debt, not seven unrelated mathematical gaps.  Every declaration is
proposition-valued and no prime or generic-fiber point is selected as public
data.
