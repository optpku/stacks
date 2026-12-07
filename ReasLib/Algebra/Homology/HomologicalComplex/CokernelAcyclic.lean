module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclic cokernels of quasi-isomorphisms

This file is the monomorphic dual of `HomologicalComplex.KernelAcyclic`.  It packages the
short-exact-sequence criterion saying that the cokernel of a degreewise monomorphic
quasi-isomorphism is acyclic.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u w

namespace CategoryTheory.HomologicalComplex

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {ι : Type w} {c : ComplexShape ι}

/-- The cokernel of a degreewise monomorphic quasi-isomorphism of homological complexes is
acyclic. -/
@[stacks 013Q "acyclic cokernel of a degreewise monomorphic quasi-isomorphism"]
theorem cokernel_acyclic_of_quasiIso_of_mono {K L : HomologicalComplex A c} (f : K ⟶ L)
    (hquasi : QuasiIso f) (hmono : ∀ i : ι, Mono (f.f i)) :
    (cokernel f).Acyclic := by
  haveI : Mono f := _root_.HomologicalComplex.mono_of_mono_f f hmono
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f) }
  exact hS.acyclic_X₃ hquasi

end CategoryTheory.HomologicalComplex
