module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Distinguished degreewise-split triangles

This leaf exposes the forward-use API for mathlib's characterization of distinguished triangles
in the homotopy category by degreewise-split short complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (S : ShortComplex (CochainComplex C ℤ)) [HasBinaryBiproducts C]

/-- A degreewise splitting of a short complex determines a distinguished triangle in the
homotopy category.

Vendored from `Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit`,
commit `d0207795ac79` (Joël Riou, Apache 2.0), with upstream binder order and proof.
At the mathlib bump, replace this vendored declaration by the upstream lemma and retain
the Stacks attribute below. -/
@[stacks 09P6 "degreewise-split short complexes give distinguished triangles"]
lemma trianglehOfDegreewiseSplit_distinguished [HasZeroObject C]
    (σ : ∀ n, (S.map (eval _ _ n)).Splitting) :
    trianglehOfDegreewiseSplit S σ ∈ distTriang _ := by
  rw [rotate_distinguished_triangle, rotate_distinguished_triangle]
  refine isomorphic_distinguished _ ?_ _
    (CochainComplex.trianglehOfDegreewiseSplitRotateRotateIso S σ)
  exact ⟨_, _, _, ⟨Iso.refl _⟩⟩

end CochainComplex
