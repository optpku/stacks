# Lemma 15.18.1 API rationale

This chapter file is a tagged recall of the flat-locus base-change API and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.FlatLocus.baseChange` | Preserves the exact source specialization for ideals extended from the two base rings, making the common case concise. |
| `Ideal.FlatLocus.baseChange_of_map_le` | Owns the stronger closed-subset theorem for arbitrary source and target ideals related by map containment, so reuse does not require chapter-specific extended ideals. |

The canonical tensor-product algebra structure remains internal to the owner. The stronger theorem
and source specialization are separate to keep both weak assumptions and ergonomic use.
