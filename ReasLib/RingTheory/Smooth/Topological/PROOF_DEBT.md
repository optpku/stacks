# Topological formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.FormallySmooth.exists_lift` | Gives the ring-hom-first square-zero lifting form of algebraic formal smoothness. |
| `RingHom.FormallySmoothTopologically` | Bundles continuity of the map with continuous lifting against square-zero quotients of discrete test rings. |
| `RingHom.FormallySmoothTopologically.exists_lift` | Exposes the class field through a short eliminator for proof use. |
| `RingHom.FormallySmoothTopologically.id` | Supplies the identity law as a canonical instance. |
| `RingHom.FormallySmoothTopologically.comp` | States composition stability with explicit proof inputs. |
| `RingHom.FormallySmoothTopologically.instComp` | Provides the same composition law to typeclass-driven consumers. |
| `RingHom.FormallySmoothTopologically.of_le` | Records preservation when the target topology is weakened to a pre-adic topology, with both topology instances pinned locally. |

The topological predicate is a Prop class. Although its lifting condition
quantifies over a lift `gLift`, that witness remains inside an existential Prop
and is not exposed as computational data. Continuity is a superclass because
every later lifting problem requires it canonically.

The class's public type intentionally needs only the commutative-ring and
topological-space structures. Continuity of the ring operations is required by
the construction and transport theorems that use it, rather than being an
unrelated mandatory parameter of every occurrence of the predicate.

`of_le` accepts the two target topologies as explicit structures and installs
their `IsTopologicalRing` instances only inside the statement. This avoids an
ambient topology instance diamond while preserving the direction of topology
weakening. Its explicit `hpre` hypothesis is evaluated with the new topology
`t'`: there is an ideal whose powers define that topology (`IsAdic` in mathlib;
no completeness or separatedness is required). Given a continuous map to a
discrete square-zero quotient, any algebraic lift maps some power of this
ideal into the square-zero ideal, hence kills twice that power and is continuous.
This is the sufficient hypothesis behind the adic specialization in tag 07EE.

## RL-1401 semantic correction

The former unrestricted topology-weakening statement is withdrawn: linearity
alone is insufficient. For example, the topology on `F₂[t]` induced by reduction
modulo `t²` is linear but not pre-adic. Lifting the reduction map through
`F₂[t]/t³ → F₂[t]/t²` cannot be continuous for this topology, since every lift
sends `t²` to the nonzero class of `t²`.

The lifting eliminator now requires the actual test ring to be discrete, as in
07EB, and uses exactly the class's test universe. Composition and its instance
use one common arbitrary test universe throughout, as required by the diagram
argument of 07EF. Identity retains an arbitrary test universe. These are no
universe-transfer principles. The predicate and existing valid adic API are
unchanged; earlier RL1204 work is not reverted.

The RL-1401 correction includes this document as well as `Topological.lean`:
the withdrawn transport claim and the exact proof-debt manifest must be updated
together with the theorem signatures.

## Exact proof-unit manifest

The following four declarations in
`ReasLib/RingTheory/Smooth/Topological.lean` have bodies exactly `:= sorry`:

1. `RingHom.FormallySmooth.exists_lift`
2. `RingHom.FormallySmoothTopologically.id`
3. `RingHom.FormallySmoothTopologically.comp`
4. `RingHom.FormallySmoothTopologically.of_le`

`FormallySmoothTopologically.exists_lift` is proved by the class field, and
`FormallySmoothTopologically.instComp` is proved by the composition theorem.
No new proof holes or computational data are introduced by RL-1401.
