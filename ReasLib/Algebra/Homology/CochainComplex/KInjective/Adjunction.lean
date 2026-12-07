module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import ReasLib.CategoryTheory.Adjunction.HomologicalComplex
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Injectivity Under Exact Adjunctions

@stack 08BJ

This leaf specializes the neutral exact-adjunction complex map to the
K-injective condition.  It does not impose global additive instances: those
are already packaged by `Adjunction.Exact.mapHomologicalComplex`.
-/

open CategoryTheory
open ComplexShape

set_option backward.isDefEq.respectTransparency false

universe uA uB vA vB

namespace CochainComplex.IsKInjective

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B] [Abelian A] [Abelian B]
  {u : A ⥤ B} {v : B ⥤ A}

/-- With an ambient additive instance, the standard termwise complex map of the right adjoint
sends K-injective cochain complexes to K-injective cochain complexes. -/
@[stacks 08BJ]
theorem mapHomologicalComplex_of_exactLeftAdjoint
    (I : CochainComplex A ℤ) [I.IsKInjective]
    (adj : v ⊣ u) (h_exact : exactFunctor B A v) [u.Additive] :
    CochainComplex.IsKInjective ((u.mapHomologicalComplex (up ℤ)).obj I) := by
  letI : v.Additive := (exactFunctor_le_additiveFunctor B A) v h_exact
  letI : Limits.PreservesFiniteLimits v := h_exact.1
  letI : Limits.PreservesFiniteColimits v := h_exact.2
  letI : v.PreservesHomology := Functor.preservesHomologyOfExact v
  refine ⟨fun {K} f hK ↦ ?_⟩
  let g : (v.mapHomologicalComplex (up ℤ)).obj K ⟶ I :=
    { f n := (adj.homEquiv _ _).symm (f.f n)
      comm' i j hij := by
        change _ ≫ I.d i j = v.map (K.d i j) ≫ _
        rw [← adj.homEquiv_naturality_left_symm,
          ← adj.homEquiv_naturality_right_symm]
        exact congrArg (adj.homEquiv _ _).symm (f.comm i j) }
  have hg : ((v.mapHomologicalComplex (up ℤ)).obj K).Acyclic := by
    intro n
    exact (hK n).map v
  obtain ⟨h⟩ := CochainComplex.IsKInjective.nonempty_homotopy_zero g hg
  let t : ∀ i j, v.obj (K.X i) ⟶ I.X j := h.hom
  refine ⟨{ hom := fun i j ↦ adj.homEquiv _ _ (t i j)
            zero := fun i j hij ↦ by
              change adj.homEquiv _ _ (h.hom i j) = 0
              rw [h.zero i j hij]
              exact adj.homAddEquiv_zero _ _
            comm := fun i ↦ ?_ }⟩
  have hh := congrArg (adj.homEquiv (K.X i) (I.X i)) (h.comm i)
  change (adj.homEquiv (K.X i) (I.X i)) ((adj.homEquiv _ _).symm (f.f i)) =
    (adj.homEquiv (K.X i) (I.X i))
      (v.map (K.d i ((up ℤ).next i)) ≫ t ((up ℤ).next i) i +
        t i ((up ℤ).prev i) ≫ I.d ((up ℤ).prev i) i + 0) at hh
  change @Eq (K.X i ⟶ u.obj (I.X i)) (f.f i)
    (K.d i ((up ℤ).next i) ≫ adj.homEquiv _ _ (t ((up ℤ).next i) i) +
      adj.homEquiv _ _ (t i ((up ℤ).prev i)) ≫ u.map (I.d ((up ℤ).prev i) i) + 0)
  simpa only [adj.homAddEquiv_add, adj.homAddEquiv_zero, Equiv.apply_symm_apply,
    adj.homEquiv_naturality_left, adj.homEquiv_naturality_right] using hh

/-- The right adjoint of an exact functor sends K-injective
cochain complexes to K-injective cochain complexes. -/
@[stacks 08BJ]
theorem map_of_exactLeftAdjoint
    (I : CochainComplex A ℤ) [I.IsKInjective]
    (adj : v ⊣ u) (h_exact : exactFunctor B A v) :
    CochainComplex.IsKInjective
      ((CategoryTheory.Adjunction.Exact.mapHomologicalComplex adj h_exact
        (up ℤ)).obj I) := by
  letI : v.Additive := (exactFunctor_le_additiveFunctor B A) v h_exact
  letI : u.Additive := adj.right_adjoint_additive
  exact mapHomologicalComplex_of_exactLeftAdjoint I adj h_exact

end CochainComplex.IsKInjective
