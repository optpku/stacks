# Lemma 15.18.2 API rationale

This file is a tagged recall of the tensor-base-change descent API and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.FlatLocus.tensorBaseChange_descends` | States the global zero-locus descent result directly, keeping the tensor algebra and the two selected ideals explicit. |
| `Algebra.TensorProduct.existsPrimeOver` | Supplies only the compatible prime existential needed by descent, avoiding a stronger and unnecessary global spectral-surjectivity interface. |
| `Module.Flat.localized_of_tensorBaseChange` | Isolates the prime-local flatness implication at weaker assumptions than the global locus equality. |
| `Algebra.TensorProduct.fiberRightAlgEquiv` | Exposes the canonical fiber identification as concrete equivalence data, so local arguments do not rebuild residue-field tensor reassociation. |

The compatible prime remains existential and the fiber equivalence is separately audited. No prime
witness, inverse map, or finite-presentation assumption is introduced by the facade.
