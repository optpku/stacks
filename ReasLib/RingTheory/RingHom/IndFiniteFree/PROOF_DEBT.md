# Proof debt: ind-finite-free ring maps

The ring-map predicate is the reusable owner for filtered colimits of
finite-free algebras.  `Raw` keeps presentation-universe bookkeeping separate
from the ordinary endpoint predicate, so downstream statements do not expose
universe casts.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `RingHom.IndFiniteFree.Raw` | Concrete representation-level predicate with an explicit presentation universe.  It is an `abbrev` to Mathlib's `MorphismProperty.ind`, so no new carrier or chosen colimit is introduced. | data/Prop abbreviation |
| `RingHom.IndFiniteFree` | Canonical endpoint predicate used in ordinary ring-map statements; its universe is fixed by the source and target types. | data/Prop abbreviation |
| `RingHom.IndFiniteFree.ofRaw` | Universe-lowering bridge from an arbitrary raw presentation.  Keeping it as a theorem avoids making raw universe witnesses part of the public predicate. | `:= sorry` |
| `RingHom.IndFiniteFree.ofFiniteFree` | One-stage finite-free specialization, useful for constructors and sanity checks without exposing the filtered presentation machinery. | `:= sorry` |

Both predicates are Prop-valued.  The only deferred units are the comparison
and one-stage morphism-property proofs.

## Proof-unit manifest

1. `RingHom.IndFiniteFree.ofRaw` --
   `ReasLib/RingTheory/RingHom/IndFiniteFree.lean`.
2. `RingHom.IndFiniteFree.ofFiniteFree` -- same file.
