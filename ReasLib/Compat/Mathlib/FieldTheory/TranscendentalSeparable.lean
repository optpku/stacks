/-
Copyright (c) 2026 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatibility with Mathlib.FieldTheory.TranscendentalSeparable

The declaration below is vendored from
`Mathlib/FieldTheory/TranscendentalSeparable.lean`, introduced in mathlib commit
`d0207795ac79`. Its parameters, field and attributes match upstream.
When the mathlib pin includes that module, replace this copy with a public import of
`Mathlib.FieldTheory.TranscendentalSeparable`; keep legacy API aliases in
`ReasLib.FieldTheory.Separable.Generated`.
-/

@[expose] public section

section

variable (k : Type*) (K : Type*) [Field k] [Field K] [Algebra k K]

/-- A field extension is separably generated if there exists a transcendence basis such that
the extension above it is separable. -/
@[mk_iff, stacks 030O "Part 1"]
class Algebra.IsSeparablyGenerated : Prop where
  isSeparable : ∃ (s : Set K), IsTranscendenceBasis k ((↑) : s → K) ∧
    Algebra.IsSeparable (IntermediateField.adjoin k s) K

end
