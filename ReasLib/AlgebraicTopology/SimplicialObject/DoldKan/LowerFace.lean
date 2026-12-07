module

public import ReasLib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.SimplicialObject.Op
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The lower-face normalized Moore complex

Reversing the simplex indexing turns Mathlib's normalized Moore complex into the convention whose
degree-`n` object is the intersection of the kernels of `d₀, ..., dₙ₋₁`. This file owns that chain
complex as a functor and equivalence, together with its subobject and differential coordinates.

@stack 017V
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Abelian.DoldKan.N

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The lower-face normalized Moore complex, obtained by reversing simplex indices before
applying Mathlib's normalized Moore functor. -/
@[stacks 017V "lower-face normalized Moore functor"]
noncomputable abbrev lowerFace :
    SimplicialObject A ⥤ ChainComplex A ℕ :=
  _root_.SimplicialObject.opFunctor ⋙ N

/-- The Dold--Kan equivalence in the lower-face normalization convention. -/
@[stacks 017W "lower-face Dold--Kan equivalence"]
noncomputable def lowerFace.equivalence :
    SimplicialObject A ≌ ChainComplex A ℕ :=
  _root_.SimplicialObject.opEquivalence.trans Abelian.DoldKan.equivalence

/-- The lower-face normalized Moore functor is an equivalence. -/
@[stacks 017W "lower-face normalization is an equivalence"]
instance lowerFace.isEquivalence :
    (lowerFace : SimplicialObject A ⥤ ChainComplex A ℕ).IsEquivalence := by
  change (_root_.SimplicialObject.opFunctor ⋙ N).IsEquivalence
  rw [← Abelian.DoldKan.equivalence_functor]
  exact (lowerFace.equivalence (A := A)).isEquivalence_functor

/-- The lower-face normalized Moore functor bundled as an exact functor. -/
@[stacks 017W "exact lower-face normalized Moore functor"]
noncomputable def lowerFace.exactFunctor :
    SimplicialObject A ⥤ₑ ChainComplex A ℕ :=
  ExactFunctor.of lowerFace

end CategoryTheory.Abelian.DoldKan.N

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The intersection of the kernels of the lower face maps in degree `n`. It is the normalized
Moore subobject after reversing the simplex indexing. -/
@[stacks 017U "lower-face normalized Moore subobject",
  stacks 017V "lower-face normalized Moore subobject"]
def normalizedMoore.lowerFace.subobject (U : SimplicialObject A) (n : ℕ) :
    Subobject (U.obj (op ⦋n⦌)) :=
  NormalizedMooreComplex.objX (_root_.SimplicialObject.opFunctor.obj U) n

attribute [local instance] Abelian.hasPullbacks

omit [Abelian A] in
private theorem reversed_δ (U : SimplicialObject A) {n : ℕ} (i : Fin (n + 2)) :
    (_root_.SimplicialObject.opFunctor.obj U).δ i = U.δ i.rev := by
  change U.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op = _
  rw [SimplexCategory.rev_map_δ]
  rfl

namespace normalizedMoore.lowerFace.subobject

/-- In degree zero, the lower-face normalized Moore subobject is the whole object. -/
@[simp, stacks 017U "degree-zero lower-face normalized Moore subobject",
  stacks 017V "degree-zero lower-face normalized Moore subobject"]
theorem zero (U : SimplicialObject A) :
    normalizedMoore.lowerFace.subobject U 0 = ⊤ := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In positive degree, the lower-face normalized Moore subobject is the intersection of the
kernels of `d₀, ..., dₙ`. -/
@[stacks 017U "positive-degree lower-face normalized Moore subobject",
  stacks 017V "positive-degree lower-face normalized Moore subobject"]
theorem add_one (U : SimplicialObject A) (n : ℕ) :
    normalizedMoore.lowerFace.subobject U (n + 1) =
      Finset.univ.inf (fun k : Fin (n + 1) ↦
        kernelSubobject (U.δ (Fin.castSucc k))) := by
  rw [normalizedMoore.lowerFace.subobject, NormalizedMooreComplex.objX_add_one]
  simp only [reversed_δ, Fin.rev_succ]
  apply le_antisymm
  · refine Finset.le_inf fun k _ => ?_
    simpa using (Finset.inf_le (f := fun k : Fin (n + 1) ↦
      kernelSubobject (U.δ k.rev.castSucc)) (Finset.mem_univ k.rev))
  · refine Finset.le_inf fun k _ => ?_
    exact Finset.inf_le (Finset.mem_univ k.rev)

/-- The map between lower-face normalized Moore subobjects induced by a simplicial morphism. -/
@[stacks 017U "functorial lower-face normalized Moore map",
  stacks 017V "functorial lower-face normalized Moore map"]
def map {U V : SimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    (normalizedMoore.lowerFace.subobject U n : A) ⟶
      (normalizedMoore.lowerFace.subobject V n : A) :=
  ((Abelian.DoldKan.N.lowerFace (A := A)).map f).f n

namespace map

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lower-face normalized Moore map commutes with the subobject inclusions. -/
@[reassoc, stacks 017U "lower-face map inclusion naturality",
  stacks 017V "lower-face map inclusion naturality"]
theorem arrow {U V : SimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    normalizedMoore.lowerFace.subobject.map f n ≫
        (normalizedMoore.lowerFace.subobject V n).arrow =
      (normalizedMoore.lowerFace.subobject U n).arrow ≫ f.app (op ⦋n⦌) := by
  dsimp only [normalizedMoore.lowerFace.subobject.map, Abelian.DoldKan.N.lowerFace,
    Functor.comp_map, Abelian.DoldKan.N, normalizedMooreComplex,
    NormalizedMooreComplex.map, ChainComplex.ofHom, NormalizedMooreComplex.obj,
    ChainComplex.of, normalizedMoore.lowerFace.subobject]
  rw [Subobject.factorThru_arrow]
  rfl

/-- The lower-face normalized Moore map of an identity is the identity. -/
@[simp, stacks 017U "lower-face map identity", stacks 017V "lower-face map identity"]
theorem id (U : SimplicialObject A) (n : ℕ) :
    normalizedMoore.lowerFace.subobject.map (𝟙 U) n =
      𝟙 (normalizedMoore.lowerFace.subobject U n : A) := by
  exact congrArg (fun f => f.f n)
    ((Abelian.DoldKan.N.lowerFace (A := A)).map_id U)

/-- Lower-face normalized Moore maps preserve composition. -/
@[stacks 017U "lower-face map composition", stacks 017V "lower-face map composition"]
theorem comp {U V W : SimplicialObject A}
    (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) :
    normalizedMoore.lowerFace.subobject.map (f ≫ g) n =
      normalizedMoore.lowerFace.subobject.map f n ≫
        normalizedMoore.lowerFace.subobject.map g n := by
  exact congrArg (fun f => f.f n)
    ((Abelian.DoldKan.N.lowerFace (A := A)).map_comp f g)

end map

end normalizedMoore.lowerFace.subobject

namespace normalizedMoore.lowerFace

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem objD_arrow (U : SimplicialObject A) (m : ℕ) :
    NormalizedMooreComplex.objD (_root_.SimplicialObject.opFunctor.obj U) m ≫
        (subobject U m).arrow =
      (subobject U (m + 1)).arrow ≫ U.δ (Fin.last (m + 1)) := by
  cases m <;>
    simp [NormalizedMooreComplex.objD, subobject, reversed_δ,
      -_root_.SimplicialObject.opFunctor_obj_δ]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The subobject inequality identifying the lower-face differential with the restricted last
face map. -/
@[stacks 017X "last-face restriction construction"]
theorem lastFace.le_pullback (U : SimplicialObject A) (m : ℕ) :
    subobject U (m + 1) ≤
      (Subobject.pullback (U.δ (Fin.last (m + 1)))).obj (subobject U m) := by
  rw [Subobject.pullback_obj]
  apply Subobject.le_mk_of_comm
    (pullback.lift
      (NormalizedMooreComplex.objD (_root_.SimplicialObject.opFunctor.obj U) m)
      (subobject U (m + 1)).arrow (objD_arrow U m))
  exact pullback.lift_snd _ _ _

/-- The lower-face normalized differential is the last face map restricted to consecutive
normalized subobjects. -/
@[stacks 017X "restricted last-face morphism"]
def lastFace (U : SimplicialObject A) (m : ℕ) :
    (subobject U (m + 1) : A) ⟶ (subobject U m : A) :=
  ((Abelian.DoldKan.N.lowerFace (A := A)).obj U).d (m + 1) m

/-- The restricted last face commutes with the inclusions of the lower-face normalized Moore
subobjects into the ambient simplicial object. -/
@[reassoc, stacks 017X "restricted last-face inclusion"]
theorem lastFace.arrow (U : SimplicialObject A) (m : ℕ) :
    lastFace U m ≫ (subobject U m).arrow =
      (subobject U (m + 1)).arrow ≫ U.δ (Fin.last (m + 1)) := by
  change ((normalizedMooreComplex A).obj (_root_.SimplicialObject.opFunctor.obj U)).d
    (m + 1) m ≫ _ = _
  rw [normalizedMooreComplex_objD]
  exact objD_arrow U m

end normalizedMoore.lowerFace

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Abelian.DoldKan.N.lowerFace

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The object in degree `n` of the lower-face normalized Moore functor is the canonical
lower-face normalized subobject. -/
@[simp, stacks 017V "lower-face normalized Moore object formula"]
theorem obj_X (U : SimplicialObject A) (n : ℕ) :
    ((lowerFace (A := A)).obj U).X n =
      (CategoryTheory.SimplicialObject.normalizedMoore.lowerFace.subobject U n : A) := rfl

/-- The degree-`n` component of a lower-face normalized Moore map is the canonical map between
lower-face normalized subobjects. -/
@[simp, stacks 017V "lower-face normalized Moore map formula"]
theorem map_f {U V : SimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    ((lowerFace (A := A)).map f).f n =
      CategoryTheory.SimplicialObject.normalizedMoore.lowerFace.subobject.map f n := rfl

/-- The differential of the lower-face normalized Moore functor is the restricted last face. -/
@[simp, stacks 017X "lower-face normalized Moore differential formula"]
theorem obj_d (U : SimplicialObject A) (m : ℕ) :
    ((lowerFace (A := A)).obj U).d (m + 1) m =
      CategoryTheory.SimplicialObject.normalizedMoore.lowerFace.lastFace U m := rfl

end CategoryTheory.Abelian.DoldKan.N.lowerFace
