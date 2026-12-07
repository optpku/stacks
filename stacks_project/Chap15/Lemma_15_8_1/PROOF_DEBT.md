# Lemma 15.8.1 API

This leaf recalls the matrix-minor owner underlying Fitting ideals.

| Checked API | Design reason |
|---|---|
| `Matrix.minorIdeal` | Owns the determinantal ideal at the matrix layer, independently of any chosen module presentation. |
| `Matrix.det_submatrix_mem_minorIdeal` | Provides the atomic generator-membership rule for a square submatrix. |
| `Matrix.det_submatrix_mem_minorIdeal_of_rowMap` | Accepts a general row embedding, avoiding forced `Fin` reindexing in consumers. |
| `Matrix.minorIdeal_antitone` | Records the index monotonicity in the direction needed for determinantal filtrations. |
| `Matrix.minorIdeal_initialRows_le` | Compares an initial-row presentation with the full matrix without constructing a block matrix. |
| `Matrix.minorIdeal_mul_left_le` | Gives the functorial inequality under changing presentation matrices by left multiplication. |
| `Matrix.minorIdeal_fromBlocks` | Exposes the block formula used for direct sums and split presentations. |

All APIs are owned by ReasLib; this source constructs no matrix, ideal, instance, or notation and
contains no proof debt.
