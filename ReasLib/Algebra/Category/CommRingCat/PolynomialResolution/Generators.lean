module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra

public import Mathlib.AlgebraicTopology.SimplicialObject.Op

/-!
@stack 09CB

# Generator formulas for polynomial resolutions

This leaf exposes the comultiplication and low-degree face and degeneracy formulas on the
canonical free-algebra generators.
-/

@[expose] public section

open CategoryTheory
open Under

universe u

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u})

/-!
## Stacks indexing

Stacks counts the comonad factors from the outermost bracket (Tag 0G5M). The canonical
Lean `face` and `degeneracy` count in the opposite direction: on source degree `m`,
Stacks index `i` is Lean index `m - i`. In particular, the two maps in source degree one
are interchanged. The `.zero` and `.one` names below refer to **Stacks** indices.

We use Mathlib's canonical `SimplicialObject.opFunctor` to reverse the simplicial indexing.
The following abbreviations expose its maps on the existing iterated endofunctors; the
comparison lemmas identify them with the faces and degeneracies of that reindexed object.
This does not assert an isomorphism between a simplicial object and its reversal.
-/

/-- Stacks face `j` from degree `n + 1`, i.e. Lean face `j.rev`. -/
noncomputable abbrev stacksFace (n : ℕ) (j : Fin (n + 2)) :=
  face A n j.rev

/-- Stacks degeneracy `j` from degree `n`, i.e. Lean degeneracy `j.rev`. -/
noncomputable abbrev stacksDegeneracy (n : ℕ) (j : Fin (n + 1)) :=
  degeneracy A n j.rev

/-- The Stacks-indexed face is the face of the canonical resolution with reversed indexing. -/
theorem stacksFace_eq_opFunctor_δ (n : ℕ) (j : Fin (n + 2)) :
    stacksFace A n j =
      (SimplicialObject.opFunctor.obj (comonad A).simplicialResolution).δ j := by
  set_option backward.isDefEq.respectTransparency false in
    rw [SimplicialObject.opFunctor_obj_δ]
    change stacksFace A n j =
      𝟙 _ ≫ (comonad A).simplicialResolution.δ j.rev ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (Comonad.simplicialResolution.face (comonad A) j.rev).symm

/-- The Stacks-indexed degeneracy is the degeneracy of the resolution with reversed indexing. -/
theorem stacksDegeneracy_eq_opFunctor_σ (n : ℕ) (j : Fin (n + 1)) :
    stacksDegeneracy A n j =
      (SimplicialObject.opFunctor.obj (comonad A).simplicialResolution).σ j := by
  set_option backward.isDefEq.respectTransparency false in
    rw [SimplicialObject.opFunctor_obj_σ]
    change stacksDegeneracy A n j =
      𝟙 _ ≫ (comonad A).simplicialResolution.σ j.rev ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (Comonad.simplicialResolution.degeneracy (comonad A) j.rev).symm

/-- The comultiplication is the free-algebra image of the adjunction unit. -/
@[stacks 09CB "polynomial comultiplication from the unit"]
theorem comultiplication.app_eq_map_unit (B : Under A) :
    (comultiplication A).app B =
      (CommRingCat.Under.FreeAlgebra.functor A).map ((adjunction A).unit.app B.right) := sorry

/-- Stacks face `d₀` removes the outer bracket on a universal generator. -/
@[simp, stacks 09CB "Stacks d_0 on generators"]
theorem face.zero.generator
    (B : Under A) (x : (functor A).obj B |>.right) :
    ((stacksFace A 0 (0 : Fin 2)).app B).right
        (CommRingCat.Under.FreeAlgebra.generator A x) = x := sorry

/-- Stacks face `d₁` applies the counit inside the outer generator. -/
@[simp, stacks 09CB "Stacks d_1 on generators"]
theorem face.one.generator
    (B : Under A) (x : (functor A).obj B |>.right) :
    ((stacksFace A 0 (1 : Fin 2)).app B).right
        (CommRingCat.Under.FreeAlgebra.generator A x) =
      CommRingCat.Under.FreeAlgebra.generator A (((counit A).app B).right x) := sorry

/-- Stacks degeneracy `s₀` adds an outer free-algebra generator. -/
@[simp, stacks 09CB "Stacks s_0 on generators"]
theorem degeneracy.zero.generator
    (B : Under A) (x : (functor A).obj B |>.right) :
    ((stacksDegeneracy A 1 (0 : Fin 2)).app B).right
        (CommRingCat.Under.FreeAlgebra.generator A x) =
      CommRingCat.Under.FreeAlgebra.generator A
        (CommRingCat.Under.FreeAlgebra.generator A x) := sorry

/-- Stacks degeneracy `s₁` applies the polynomial extension of the unit before adding an outer
free-algebra generator. -/
@[simp, stacks 09CB "Stacks s_1 on generators"]
theorem degeneracy.one.generator
    (B : Under A) (x : (functor A).obj B |>.right) :
    ((stacksDegeneracy A 1 (1 : Fin 2)).app B).right
        (CommRingCat.Under.FreeAlgebra.generator A x) =
      CommRingCat.Under.FreeAlgebra.generator A
        (((comultiplication A).app B).right x) := sorry

end CategoryTheory.CommRingCat.Under.PolynomialResolution
