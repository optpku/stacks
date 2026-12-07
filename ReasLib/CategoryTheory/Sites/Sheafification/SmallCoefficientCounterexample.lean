module

public import ReasLib.CategoryTheory.Sites.Sheafification.LocalExactness
public import Mathlib.Logic.Small.Basic

/-!
# Obstructions to reflecting local exactness with small coefficients

A weak reflector alone does not assert that its unit detects local equality.
These two elementary obstructions isolate the size argument and the resulting
failure of an unconditional converse. On the dense site of finite words in a
non-small alphabet, a nonzero small sheaf section would give independent binary
choices on the disjoint immediate successors, contradicting the size obstruction.
Thus small sheaves can all vanish even though the topology is not chaotic.
The concrete tree site and its reflector are not constructed in this module.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheafification.SmallCoefficientCounterexample

/-- A small type cannot encode independent choices at a non-small family of
coordinates. Only injectivity of the encoding is required. -/
theorem not_injective_large_binary_family (I : Type u) (A : Type w)
    (hI : ¬ Small.{w} I) (encode : (I → Bool) → A) :
    ¬ Function.Injective encode := by
  classical
  intro h
  apply hI
  apply small_of_injective (f := fun i : I => encode (fun j => decide (j = i)))
  intro i j hij
  have he := congrFun (h hij) i
  by_contra hn
  simp [hn] at he

open Opposite Limits Sheafification.LocalExactness

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- If the reflector kills a presheaf with a section which is not locally
zero, exactness of its reflected zero-differential complex cannot detect
local exactness of the original complex. This is an obstruction, not an
additional hypothesis on an exactness transport theorem. -/
theorem not_reflects_localExactness_of_killed_section
    [HasWeakSheafify J AddCommGrpCat.{w}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (hP : IsZero ((presheafToSheaf J AddCommGrpCat).obj P))
    (U : C) (s : P.obj (op U))
    (hs : Presheaf.imageSieve (0 : P ⟶ P) s ∉ J U) :
    ¬ (∀ S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}),
      (sheafified J S).Exact → IsLocallyExact J S) := by
  intro h
  let S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
    ShortComplex.mk (0 : P ⟶ P) (0 : P ⟶ P) (by simp)
  have he : (sheafified J S).Exact :=
    ShortComplex.exact_of_isZero_X₂ _ hP
  exact hs (h S he U s (by simp [S]))

end CategoryTheory.Sheafification.SmallCoefficientCounterexample
