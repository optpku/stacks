# Chapter 23 Integration Architecture

This directory is the source-facing index for Chapter 23. It preserves Stacks labels and the
exact textbook viewpoints, but it does not own reusable mathematics. Mathematical declarations
belong to the narrowest stable Mathlib or `ReasLib` namespace; Chapter 23 normally imports that
owner and checks it with a tagged `#check`.

## Why The Chapter Is A Facade

A chapter order is useful for reading a book but unstable as a library dependency. Divided powers,
Koszul complexes, complete intersections, cotangent criteria, and smoothness each have downstream
uses outside Chapter 23 and develop along different dependency graphs. Giving those objects
chapter-owned names would create aliases, reverse dependencies, and imports that expose far more
than a consumer needs.

The intended direction is therefore one-way:

```text
Mathlib
  -> generic ReasLib algebra, homology, and category owners
  -> domain owners in ReasLib.RingTheory
  -> tagged Chapter 23 checks and source-specific specializations
```

No `ReasLib` file may import `stacks_project.Chap23`. A Chapter 23 file should directly import the
narrowest owner that supports its statement, even when a larger aggregate module is available.
This keeps the source traceable without making the source layout part of the public API.

## Domain Ownership

| Source area | Stable owner |
|---|---|
| Sections 23.2--23.5: ordinary divided powers, extensions, categorical constructions, and divided-power polynomials | `ReasLib.RingTheory.DividedPowers` and its leaves |
| Section 23.6: graded divided powers, chain DGAs, cells, Tate resolutions, and Tor | `ReasLib.RingTheory.DividedPowers.GradedAlgebra`, `.DifferentialGraded`, and `.Tate` |
| Section 23.7: regularity, flatness, projective dimension, and Tor dimension of ideals | `ReasLib.RingTheory.Ideal.Regularity` and `ReasLib.RingTheory.RingHom.TorDimension` |
| Sections 23.8--23.9: absolute and relative complete intersections | `ReasLib.RingTheory.CompleteIntersection` and its leaves |
| Section 23.10: essential smoothness and diagonal criteria | `ReasLib.RingTheory.Smooth` and tensor-square multiplication owners |
| Section 23.11: cotangent and projective-dimension criteria for regular ideals | `ReasLib.RingTheory.Ideal.Cotangent` and `.Regularity` |
| Section 23.12: powered Koszul systems and Koszul--Tate comparison | `ReasLib.RingTheory.Sequence.Koszul` and its leaves |

The detailed design reasons for the three largest domains are recorded with their owners:

- [Complete intersections](../../ReasLib/RingTheory/CompleteIntersection/ARCHITECTURE.md)
- [Divided powers](../../ReasLib/RingTheory/DividedPowers/ARCHITECTURE.md)
- [Koszul complexes and powered systems](../../ReasLib/RingTheory/Sequence/Koszul/ARCHITECTURE.md)

## Source Entry Policy

A source entry is a tagged check when the shared declaration has the same assumptions, objects,
quantifiers, and conclusion as the textbook item. Such a file directly imports
`StacksCheckRecall`, places `@[stacks TAG]` on its main `#check`, and may add untagged checks for
the companion API needed downstream.

A thin Chapter 23 declaration is retained only when it adds genuine source semantics: a concrete
specialization, a particular clause grouping, or a bridge between the textbook presentation and
the canonical owner. It must not be an exact-interface alias. If the source item contains several
independently useful clauses, their reusable directions live with the mathematical owner and the
tagged source check may retain the compact equivalence.

## Statement Reuse Test

A Chapter 23 statement has good library integration when all of the following hold:

- its mathematical core is already named under a non-chapter owner;
- its assumptions occur only at the layer that uses them;
- concrete maps, operations, stages, and comparison objects are explicit data with apply/spec API;
- canonical structure is inferred, while competing presentations and choices remain explicit;
- common consumers can import a narrow leaf and use a short statement without `letI`, local
  notation, binder dumps, or chapter-numbered wrappers;
- symmetry, identity, composition, naturality, and invariance API are present where the object is
  functorial or presentation-independent.

Integration is poor when a declaration merely renames an existing theorem, stores mathematics in
an existential witness that downstream code must choose, forces irrelevant finite or local
assumptions, or makes a shared owner depend on a chapter file. Compilation alone does not settle
this test; the relevant question is whether an unrelated future development would naturally import
and apply the same owner.

## Proof And Tag Boundary

Chapter files preserve labels; owner files preserve mathematics. Every main Chapter 23 entry has a
Stacks tag, and key reusable owner declarations carry the same tag where it identifies a genuine
mathematical definition or theorem. Tags do not determine namespaces or module placement.

Proof debt may remain in Prop-valued laws, naturality, coherence, and theorem statements. It may
not supply a carrier, operation, map, filtration stage, chosen comparison, or other non-Prop data.
This boundary allows the statement layer to be reorganized aggressively without making downstream
users depend on hidden `sorryAx` data.
