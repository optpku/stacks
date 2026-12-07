# API Rationale: Lemma 15.103.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.Tor.UniformZero.of_annihilator` | The main owner theorem produces one positive stage that kills every Tor degree from an annihilator containment. |
| `typed specialization of CategoryTheory.DerivedCategory.IdealPower.Tor.UniformZero.of_annihilator` | The source check makes positivity and uniform quantification over all natural degrees explicit. |
| `CategoryTheory.DerivedCategory.IdealPower.Tor.UniformZero` | The structure bundles a cutoff and simultaneous zero equations across degrees. |
| `CategoryTheory.DerivedCategory.IdealPower.Tor.EventuallyZero` | The eventual predicate describes vanishing at every deeper stage and composes better with tower arguments. |
| `CategoryTheory.DerivedCategory.IdealPower.Tor.subtypeTorMap` | The canonical Tor map induced by the ideal-power submodule inclusion is exposed independently of vanishing assumptions. |
| `CategoryTheory.DerivedCategory.IdealPower.Tor.UniformZero.eventuallyZero` | A uniform zero witness canonically upgrades to the stronger eventual-vanishing property. |

Annihilator containment is explicit proof data, while module finiteness remains a canonical instance.
The concrete map, uniform witness, and eventual property are different layers so callers can use the
weakest suitable interface.
