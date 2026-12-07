module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Depth of Modules

@stack 00LI

The regular-sequence depth of a module `M` with respect to an ideal `I` is the supremum
of the lengths of `M`-regular sequences contained in `I`. When `IM = M`, it is `∞`.
Stacks tag 00LI states this definition for finite modules; here the same formula is
extended to arbitrary modules. This extension differs from the Ext-based `Ideal.depth`
in newer mathlib versions.

In the local case, the depth of `M` is the depth with respect to the maximal ideal.

## Main definitions

* `Ideal.regularSequenceLengths` — the set of lengths of regular sequences in an ideal.
* `Ideal.regularSequenceDepth` — regular-sequence depth with respect to an ideal.
* `moduleDepth` — depth of a module over a local ring (with respect to the maximal ideal).
-/

universe u v

open RingTheory.Sequence
open scoped ENat

namespace Ideal

variable {R : Type u} [CommRing R]

/-- The set of lengths of `M`-regular sequences whose terms all lie in the ideal `I`. -/
def regularSequenceLengths (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    Set ℕ∞ :=
  {d | ∃ rs : List R, IsRegular M rs ∧ Ideal.ofList rs ≤ I ∧ d = rs.length}

/-- The `I`-depth of `M` is `∞` when `IM = M`, and otherwise it
is the supremum of the lengths of `M`-regular sequences contained in `I`.

This extends the finite-module definition in Stacks tag 00LI to arbitrary modules.
It is distinct from the Ext-based `Ideal.depth` in newer mathlib versions. -/
@[stacks 00LI "Regular-sequence definition, extended here from finite to arbitrary modules."]
noncomputable def regularSequenceDepth (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] : ℕ∞ :=
  if I • (⊤ : Submodule R M) = ⊤ then ⊤
  else sSup (regularSequenceLengths I M)

/-- If `IM = M`, then the `I`-depth of `M` is infinite. -/
@[simp]
theorem depth_eq_top_of_smul_top (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M]
    (hIM : I • (⊤ : Submodule R M) = ⊤) : regularSequenceDepth I M = ⊤ := by
  classical
  simp only [regularSequenceDepth, if_pos hIM]

/-- If `IM ≠ M`, then the `I`-depth is the supremum of regular sequence lengths. -/
theorem depth_eq_sSup_lengths_of_smul_top_ne_top (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M]
    (hIM : I • (⊤ : Submodule R M) ≠ ⊤) :
    regularSequenceDepth I M = sSup (regularSequenceLengths I M) := by
  classical
  simp only [regularSequenceDepth, if_neg hIM]

end Ideal

section

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- In a local ring, the depth of `M` is the depth with respect to the maximal ideal. -/
@[stacks 00LI "local module depth"]
noncomputable abbrev moduleDepth (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Ideal.regularSequenceDepth (maximalIdeal R) M

/-- A subsingleton module over a local ring has infinite depth. -/
@[stacks 00LI "depth of a subsingleton module"]
theorem moduleDepth_eq_top_of_subsingleton
    {M : Type v} [AddCommGroup M] [Module R M] [Subsingleton M] :
    moduleDepth R M = ⊤ := by
  apply Ideal.depth_eq_top_of_smul_top
  ext x
  simp only [Subsingleton.elim x 0, Submodule.zero_mem, Submodule.mem_top]

end
