# Proof debt: directed rational points

The owner keeps the coordinate construction deterministic and leaves only proposition-valued
descent laws deferred at the STATEMENT stage.

| Declaration | Intended proof unit |
|---|---|
| `Submodule.RationalPoints.ne_bot_iff_iInf` | Choose a finite enumeration of the coordinate type, reproduce the finite-coordinate normalization argument, and descend coefficients with `Subfield.mem_iInf` and directedness. |
| `Submodule.RationalPoints.ne_bot_iff_of_eq_iInf` | Rewrite the named intersection and apply `ne_bot_iff_iInf`. |
| `Submodule.RationalPoints.exists_ne_zero_iff_of_eq_iInf` | Transport both sides through `Submodule.ne_bot_iff`. |

The proof-only `Fintype.ofFinite` choice is local to the first proof and is not part of the public
API.  No chapter import, notation, instance, or hidden witness is introduced by this leaf.

## API design reasons and manifest

| Declaration | Design reason |
| --- | --- |
| `Submodule.RationalPoints.ne_bot_iff_iInf` | Keeps the mathematical core at the lattice/nontriviality level and generalizes `Fin n` to any finite coordinate type. |
| `Submodule.RationalPoints.ne_bot_iff_of_eq_iInf` | Accepts a named intersection field, avoiding repeated rewriting in consumers. |
| `Submodule.RationalPoints.exists_ne_zero_iff_of_eq_iInf` | Gives the textbook nonzero-vector spelling as a thin proposition view. |

`Nonempty A` is explicit because the empty infimum is a different case;
directedness remains a hypothesis rather than an instance. All three
declarations in
`ReasLib/FieldTheory/Subfield/RationalPoints/DirectedIntersection.lean` have
bodies exactly `:= sorry`.

The historical Lemma 15.46.3 file contained a completed coordinate-induction
proof for `Fin n`.  The core row records migration of that proof through a
finite enumeration to the more reusable `[Finite ι]` statement; the other two
rows are proposition-valued presentation bridges.
