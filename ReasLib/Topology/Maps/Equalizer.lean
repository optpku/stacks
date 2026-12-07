module

public import Mathlib.Data.Rel
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed Equality Loci

This module packages closedness of equality loci of continuous maps into a Hausdorff target.
-/

@[expose] public section

universe u v w

namespace Continuous

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : X → Z} {g : Y → Z}

/-- Lemma 5.3.4: the equality locus of continuous maps from two spaces to a Hausdorff target is
closed in their product.

This is the product-domain bridge for mathlib's same-domain theorem `isClosed_eq`; it saves users
from manually composing both maps with product projections. -/
@[stacks 08ZH]
theorem isClosed_eqLocus_prod [T2Space Z] (hf : Continuous f) (hg : Continuous g) :
    IsClosed {p : X × Y | f p.1 = g p.2} := sorry

/-- Lemma 5.3.2, tag 08ZF: the graph map of a continuous map into a Hausdorff space is a closed
embedding.

Mathlib already provides its inducing and injectivity part as `isEmbedding_graph`. -/
@[stacks 08ZF]
theorem isClosedEmbedding_graph {f : X → Y} [T2Space Y] (hf : Continuous f) :
    Topology.IsClosedEmbedding fun x => (x, f x) := sorry

end Continuous

section

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Vendored from Mathlib.Topology.Separation.Hausdorff, commit d0207795ac79.
-- Keep the upstream name, binder order, statement and proof in sync. At the mathlib bump,
-- remove this declaration and use the upstream theorem directly (or alias it in a facade).
-- This in-place copy needs the main agent's vendored-allowlist entry until then.
/-- The graph of a continuous function into a Hausdorff space is closed. -/
@[stacks 08ZF]
theorem Continuous.isClosed_graph [T2Space X] {f : Y → X} (hf : Continuous f) : IsClosed f.graph :=
  isClosed_eq (hf.comp continuous_fst) continuous_snd

end
