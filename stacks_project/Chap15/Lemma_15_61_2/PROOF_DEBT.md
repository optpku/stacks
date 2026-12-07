# Lemma 15.61.2 integration

This facade recalls the tensor-product pushout comparison and its invertibility criterion. It
selects no inverse and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `Pushout.DerivedExtension.TensorProduct.comparisonApp_isIso_of_torIndependent` | Tor independence remains explicit theorem evidence and yields only the `IsIso` property, so no inverse comparison is selected as persistent data. |
| `Pushout.DerivedExtension.TensorProduct.comparisonApp` | The component map is the reusable data owner independently of invertibility, allowing computations before any Tor-independence hypothesis is available. |
