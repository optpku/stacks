module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.LastExtraDegeneracy
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv

/-!
# Simplicial contractions from last extra degeneracies

A last extra degeneracy supplies an explicit section of the augmentation.  Its defining face and
degeneracy relations make the augmentation-section composite simplicially homotopic to the
identity.  This file packages those two maps as the canonical ReasLib `HomotopyEquiv`; downstream
resolution constructions should specialize this owner rather than rebuild the equivalence.

@stack 08ND
-/

@[expose] public section

open CategoryTheory
open Opposite
open scoped Simplicial

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] (X : SimplicialObject C)

private theorem opFunctor_obj_δ_eq {n : ℕ} (i : Fin (n + 2)) :
    (_root_.SimplicialObject.opFunctor.obj X).δ i = X.δ i.rev := by
  change X.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op = _
  rw [SimplexCategory.rev_map_δ]
  rfl

private theorem opFunctor_obj_σ_eq {n : ℕ} (i : Fin (n + 1)) :
    (_root_.SimplicialObject.opFunctor.obj X).σ i = X.σ i.rev := by
  change X.map (SimplexCategory.rev.map (SimplexCategory.σ i)).op = _
  rw [SimplexCategory.rev_map_σ]
  rfl

/-- Split off the final face at the target of an iterated final face. -/
@[reassoc]
theorem δLastIter_succ' (i : ℕ) {n m : ℕ} (h : n + (i + 1) = m) :
    X.δLastIter (i + 1) h =
      X.δLastIter i (by omega) ≫ X.δ (Fin.last (n + 1)) := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).δ₀Iter_succ' i h

/-- A face at or beyond the retained final vertex extends a final-face iteration. -/
@[reassoc]
theorem δ_δLastIter (i : ℕ) {n m : ℕ} (j : Fin (m + 2))
    (hi : n + i = m) (hj : n + 1 ≤ j.val) :
    X.δ j ≫ X.δLastIter i hi = X.δLastIter (i + 1) (by omega) := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).δ_δ₀Iter i j.rev hi (by
      simp only [Fin.val_rev]; omega)

/-- An earlier face commutes with a final-face iteration without changing its index. -/
@[reassoc]
theorem δ_δLastIter' {n : ℕ} (i : Fin (n + 2)) (j : ℕ) {m : ℕ}
    (i' : Fin (m + 2)) (h : n + j = m) (hi : i'.val = i.val) :
    X.δ i' ≫ X.δLastIter j h = X.δLastIter j (by omega) ≫ X.δ i := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).δ_δ₀Iter' i.rev j i'.rev h (by
      simp only [Fin.val_rev]; omega)

/-- A degeneracy in the removed final part cancels one final face. -/
@[reassoc]
theorem σ_δLastIter (i : ℕ) {n m : ℕ} (j : Fin (m + 1))
    (hi : n + (i + 1) = m + 1) (hj : n ≤ j.val) :
    X.σ j ≫ X.δLastIter (i + 1) hi = X.δLastIter i (by omega) := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).σ_δ₀Iter i j.rev hi (by
      simp only [Fin.val_rev]; omega)

/-- An earlier degeneracy commutes with a final-face iteration. -/
@[reassoc]
theorem σ_δLastIter' (i : ℕ) {n m : ℕ} (j : Fin (m + 1)) (j' : Fin (n + 1))
    (hi : n + i = m) (hj : j.val = j'.val) :
    X.σ j ≫ X.δLastIter i (by omega) = X.δLastIter i hi ≫ X.σ j' := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).σ_δ₀Iter' i j.rev j'.rev hi (by
      simp only [Fin.val_rev]; omega)

/-- A face in the repeated final part cancels one final degeneracy. -/
@[reassoc]
theorem σLastIter_δ {n : ℕ} (i : Fin (n + 2)) (j : ℕ) {m : ℕ}
    (h : m + (j + 1) = n + 1) (hi : m ≤ i.val) :
    X.σLastIter (n := m) (j + 1) h ≫ X.δ i =
      X.σLastIter j (by omega) := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).σ₀Iter_δ i.rev j h (by
      simp only [Fin.val_rev]; omega)

/-- An earlier face commutes with a final-degeneracy iteration. -/
@[reassoc]
theorem σLastIter_δ' {n : ℕ} (i : Fin (n + 2)) (j : ℕ) {m : ℕ}
    (i' : Fin (m + 2)) (h : m + j = n) (hi : i.val < m + 1)
    (hi' : i.val = i'.val) :
    X.σLastIter (n := m + 1) j (by omega) ≫ X.δ i =
      X.δ i' ≫ X.σLastIter j (by omega) := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).σ₀Iter_δ' i.rev j i'.rev h (by
      simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)

/-- A degeneracy in the repeated final part extends a final-degeneracy iteration. -/
@[reassoc]
theorem σLastIter_σ (i : ℕ) {n m : ℕ} (j : Fin (m + 1))
    (hi : n + i = m) (hj : n ≤ j.val) :
    X.σLastIter i hi ≫ X.σ j = X.σLastIter (i + 1) (by omega) := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).σ₀Iter_σ i j.rev hi (by
      simp only [Fin.val_rev]; omega)

/-- An earlier degeneracy commutes with a final-degeneracy iteration. -/
@[reassoc]
theorem σLastIter_σ' (i : ℕ) {n m : ℕ} (j : Fin (m + 1)) (j' : Fin (n + 1))
    (hi : n + i = m) (hj : j.val = j'.val) :
    X.σLastIter i hi ≫ X.σ j = X.σ j' ≫ X.σLastIter i (by omega) := by
  simpa only [opFunctor_obj_δ₀Iter, opFunctor_obj_σ₀Iter, opFunctor_obj_δ_eq,
    opFunctor_obj_σ_eq, Fin.rev_rev, Fin.rev_zero] using
    (_root_.SimplicialObject.opFunctor.obj X).σ₀Iter_σ' i j.rev j'.rev hi (by
      simp only [Fin.val_rev]; omega)

end CategoryTheory.SimplicialObject

namespace CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy

variable {C : Type u} [Category.{v} C]
variable {X : SimplicialObject.Augmented C}

namespace homotopy

/-- The degree-`n`, vertex-`i` operator of the contraction induced by a last extra degeneracy.
It first removes the final vertices after `i`, applies the last extra degeneracy in degree `i`,
and then restores those final vertices. -/
@[stacks 08ND "homotopy operator from a last extra degeneracy"]
def h (ed : LastExtraDegeneracy X) {n : ℕ} (i : Fin (n + 1)) :
    X.left _⦋n⦌ ⟶ X.left _⦋n + 1⦌ :=
  X.left.δLastIter i.rev.val i.add_rev_cast ≫ ed.s i.val ≫
    X.left.σLastIter i.succ.rev.val i.succ.add_rev_cast

/-- Write the homotopy operator using an explicit retained degree and iteration length. -/
@[reassoc]
theorem h_eq (ed : LastExtraDegeneracy X) {n : ℕ} (i : Fin (n + 1)) (a b : ℕ)
    (ha : a = i.val) (hb : a + b = n) :
    h ed i = X.left.δLastIter b hb ≫ ed.s a ≫
      X.left.σLastIter b (by omega) := by
  have hrev : b = i.rev.val := by have := i.add_rev_cast; omega
  subst a b
  simp only [h, Fin.rev_succ, Fin.val_castSucc]

/-- At the initial vertex, the homotopy operator followed by the initial face is the
augmentation-section composite. -/
@[stacks 08ND "initial face law for the last-extra-degeneracy homotopy"]
theorem h_zero_comp_δ_zero (ed : LastExtraDegeneracy X) (n : ℕ) :
    h ed (0 : Fin (n + 1)) ≫ X.left.δ 0 =
      (X.hom ≫ ed.section_).app (op ⦋n⦌) := by
  rw [h_eq_assoc ed (0 : Fin (n + 1)) 0 n rfl (by omega),
    X.left.σLastIter_δ' (n := n) (0 : Fin (n + 2)) n (0 : Fin 2)
      (by omega) (by simp) rfl,
    ed.s₀_comp_δ₀_assoc, X.δLastIter_hom_app_assoc n (by omega), ed.s'_σLastIter]
  rfl

/-- At the final vertex, the homotopy operator followed by the final face is the identity. -/
@[stacks 08ND "final face law for the last-extra-degeneracy homotopy"]
theorem h_last_comp_δ_last (ed : LastExtraDegeneracy X) (n : ℕ) :
    h ed (Fin.last n) ≫ X.left.δ (Fin.last (n + 1)) =
      𝟙 _ := by
  simp [h, ed.s_comp_δ_last]

/-- A successor-indexed homotopy operator commutes with an earlier face. -/
@[stacks 08ND "earlier-face law for the last-extra-degeneracy homotopy"]
theorem h_succ_comp_δ_castSucc_of_lt (ed : LastExtraDegeneracy X) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc) :
    h ed j.succ ≫ X.left.δ i.castSucc = X.left.δ i ≫ h ed j := by
  let k := j.rev.val
  have hk : j.val + k = n := j.add_rev_cast
  have hi : i.val ≤ j.val := hij
  let i' : Fin (j.val + 2) := ⟨i.val, by omega⟩
  rw [h_eq_assoc ed j.succ (j.val + 1) k rfl (by omega),
    h_eq ed j j.val k rfl hk,
    X.left.σLastIter_δ' i.castSucc k i'.castSucc (by omega) (by dsimp; omega) rfl,
    ed.s_comp_δ_assoc,
    ← X.left.δ_δLastIter'_assoc i' k i (by omega) rfl]

/-- The two adjacent homotopy operators agree after the face between their indices. -/
@[stacks 08ND "adjacent-face law for the last-extra-degeneracy homotopy"]
theorem h_succ_comp_δ_castSucc_succ (ed : LastExtraDegeneracy X) {n : ℕ}
    (j : Fin (n + 1)) :
    h ed j.succ ≫ X.left.δ j.castSucc.succ =
      h ed j.castSucc ≫ X.left.δ j.castSucc.succ := by
  let k := j.rev.val
  have hk : j.val + k = n := j.add_rev_cast
  rw [h_eq_assoc ed j.succ (j.val + 1) k rfl (by omega),
    h_eq_assoc ed j.castSucc j.val (k + 1) rfl (by omega),
    X.left.σLastIter_δ' j.castSucc.succ k (Fin.last (j.val + 1)).castSucc
      (by omega) (by simp) (by simp),
    ed.s_comp_δ_assoc,
    ← X.left.δLastIter_succ'_assoc k (by omega),
    X.left.σLastIter_δ j.castSucc.succ k (by omega) (by simp)]

/-- A cast-successor-indexed homotopy operator commutes with a later face. -/
@[stacks 08ND "later-face law for the last-extra-degeneracy homotopy"]
theorem h_castSucc_comp_δ_succ_of_lt (ed : LastExtraDegeneracy X) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i) :
    h ed j.castSucc ≫ X.left.δ i.succ = X.left.δ i ≫ h ed j := by
  let k := j.rev.val
  have hk : j.val + k = n := j.add_rev_cast
  have hi : j.val < i.val := hji
  rw [h_eq_assoc ed j.castSucc j.val (k + 1) rfl (by omega),
    h_eq ed j j.val k rfl hk,
    X.left.σLastIter_δ i.succ k (by omega) (by simp; omega),
    X.left.δ_δLastIter_assoc k i (by omega) (by omega)]

/-- A homotopy operator commutes with a degeneracy whose index is at most its own index. -/
@[stacks 08ND "earlier-codegeneracy law for the last-extra-degeneracy homotopy"]
theorem h_comp_σ_castSucc_of_le (ed : LastExtraDegeneracy X) {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    h ed j ≫ X.left.σ i.castSucc = X.left.σ i ≫ h ed j.succ := by
  let k := j.rev.val
  have hk : j.val + k = n := j.add_rev_cast
  have hi : i.val ≤ j.val := hij
  let i' : Fin (j.val + 1) := ⟨i.val, by omega⟩
  rw [h_eq_assoc ed j j.val k rfl hk,
    h_eq ed j.succ (j.val + 1) k rfl (by omega),
    X.left.σLastIter_σ' k i.castSucc i'.castSucc (by omega) rfl,
    ed.s_comp_σ_assoc,
    ← X.left.σ_δLastIter'_assoc k i i' (by omega) rfl]

/-- A homotopy operator commutes with a degeneracy whose index is at least its own index. -/
@[stacks 08ND "later-codegeneracy law for the last-extra-degeneracy homotopy"]
theorem h_comp_σ_succ_of_lt (ed : LastExtraDegeneracy X) {n : ℕ}
    (i j : Fin (n + 1)) (hji : j ≤ i) :
    h ed j ≫ X.left.σ i.succ = X.left.σ i ≫ h ed j.castSucc := by
  let k := j.rev.val
  have hk : j.val + k = n := j.add_rev_cast
  have hi : j.val ≤ i.val := hji
  rw [h_eq_assoc ed j j.val k rfl hk,
    h_eq ed j.castSucc j.val (k + 1) rfl (by omega),
    X.left.σLastIter_σ k i.succ (by omega) (by simp; omega),
    X.left.σ_δLastIter_assoc k i (by omega) hi]

end homotopy

/-- The concrete contraction from the identity to the augmentation-section composite supplied
by a last extra degeneracy. -/
@[stacks 08ND "simplicial homotopy from a last extra degeneracy"]
def homotopy (ed : LastExtraDegeneracy X) :
    SimplicialObject.Homotopy (𝟙 X.left) (X.hom ≫ ed.section_) where
  h := homotopy.h ed
  h_zero_comp_δ_zero := homotopy.h_zero_comp_δ_zero ed
  h_last_comp_δ_last := homotopy.h_last_comp_δ_last ed
  h_succ_comp_δ_castSucc_of_lt := homotopy.h_succ_comp_δ_castSucc_of_lt ed
  h_succ_comp_δ_castSucc_succ := homotopy.h_succ_comp_δ_castSucc_succ ed
  h_castSucc_comp_δ_succ_of_lt := homotopy.h_castSucc_comp_δ_succ_of_lt ed
  h_comp_σ_castSucc_of_le := homotopy.h_comp_σ_castSucc_of_le ed
  h_comp_σ_succ_of_lt := homotopy.h_comp_σ_succ_of_lt ed

/-- The components of the contraction are the explicit iterated-final-face operators. -/
@[simp, stacks 08ND "components of the last-extra-degeneracy homotopy"]
theorem homotopy_h (ed : LastExtraDegeneracy X) {n : ℕ} (i : Fin (n + 1)) :
    ed.homotopy.h i = homotopy.h ed i := rfl

/-- The augmentation followed by the section supplied by a last extra degeneracy is simplicially
homotopic to the identity, by reversing the concrete contraction `ed.homotopy`. -/
@[stacks 08ND "augmentation-section homotopy from a last extra degeneracy"]
theorem simplicialHomotopyEquiv.hom_inv_id (ed : LastExtraDegeneracy X) :
    SimplicialObject.Homotopic (X.hom ≫ ed.section_) (𝟙 X.left) := by
  exact (SimplicialObject.Homotopic.of_homotopy (homotopy ed)).symm

/-- The section supplied by a last extra degeneracy followed by the augmentation is simplicially
homotopic to the identity; this composite is already strictly the identity. -/
@[stacks 08ND "section-augmentation homotopy from a last extra degeneracy"]
theorem simplicialHomotopyEquiv.inv_hom_id (ed : LastExtraDegeneracy X) :
    SimplicialObject.Homotopic
      (ed.section_ ≫ X.hom) (𝟙 ((SimplicialObject.const C).obj X.right)) := by
  apply SimplicialObject.Homotopic.of_eq
  exact ed.section_comp_hom

/-- A last extra degeneracy packages its augmentation and canonical section as a simplicial
homotopy equivalence. -/
@[stacks 08ND "simplicial homotopy equivalence from a last extra degeneracy"]
def simplicialHomotopyEquiv (ed : LastExtraDegeneracy X) :
    SimplicialObject.HomotopyEquiv X.left
      ((SimplicialObject.const C).obj X.right) where
  hom := X.hom
  inv := ed.section_
  hom_inv_id := simplicialHomotopyEquiv.hom_inv_id ed
  inv_hom_id := simplicialHomotopyEquiv.inv_hom_id ed

/-- The forward map of the simplicial homotopy equivalence supplied by a last extra degeneracy is
the augmentation. -/
@[simp, stacks 08ND "forward map from a last extra degeneracy"]
theorem simplicialHomotopyEquiv.hom (ed : LastExtraDegeneracy X) :
    ed.simplicialHomotopyEquiv.hom = X.hom := rfl

/-- The inverse map of the simplicial homotopy equivalence supplied by a last extra degeneracy is
its canonical section. -/
@[simp, stacks 08ND "inverse map from a last extra degeneracy"]
theorem simplicialHomotopyEquiv.inv (ed : LastExtraDegeneracy X) :
    ed.simplicialHomotopyEquiv.inv = ed.section_ := rfl

/-- The inverse supplied by a last extra degeneracy is generated by its degree-zero section. -/
@[simp, stacks 08ND "inverse from a last extra degeneracy in degree zero"]
theorem simplicialHomotopyEquiv.inv_eq_fromZero (ed : LastExtraDegeneracy X) :
    ed.simplicialHomotopyEquiv.inv = X.left.fromZero ed.s' := rfl

/-- The augmentation of an augmented simplicial object with a last extra degeneracy is a
simplicial homotopy equivalence. -/
@[stacks 08ND "augmentation with a last extra degeneracy is a homotopy equivalence"]
theorem isHomotopyEquivalence (ed : LastExtraDegeneracy X) :
    SimplicialObject.IsHomotopyEquivalence X.hom :=
  ed.simplicialHomotopyEquiv.mem_equivalences

end CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy
