# API Rationale: Lemma 15.115.9

| Recalled API | Design reason |
|---|---|
| `FieldExtension.TensorProduct.tensorEquivReduced` | For a separable tensor product, the canonical reduction equivalence removes nilpotents without choosing product factors. |
| `FieldExtension.TensorProduct.reduced_finiteProductOfFields` | The reduced algebra is recorded abstractly as a finite product of fields, preserving permutation invariance of branches. |
| `DVR.Field.BaseChange.IsUnramified.rawBranch` | Unramifiedness is transferred directly to branches of the raw tensor product, matching the source statement before normalization packaging. |
| `DVR.Field.BaseChange.IsTamelyRamified.rawBranch` | The tame analogue keeps residue-separability and prime-to-characteristic ramification bundled on each raw branch. |

The two tensor-product facts avoid choosing a field-factor decomposition.  Packaged reduced-branch
theorems remain in the ReasLib owner for downstream normalization consumers, while this source
facade recalls the raw tensor branches stated in the textbook.
