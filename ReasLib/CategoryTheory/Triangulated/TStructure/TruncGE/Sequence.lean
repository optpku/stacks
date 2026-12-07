module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Sequential

@[expose] public section

/-!
# Sequential Lower Truncations for a T-Structure

An antitone sequence of integer cutoffs determines a sequential inverse
system of lower truncations for any `t`-structure. This file owns the core
construction independently of derived categories, canonical `t`-structures,
and the particular sequence `n ↦ -n`.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Triangulated.TStructure.TruncGE.Sequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

noncomputable section

/-- The object at position `n` in the lower-truncation sequence selected by
the cutoff function `p`. -/
abbrev stage (t : TStructure C) (X : C) (p : ℕ → ℤ) (n : ℕ) : C :=
  (t.truncGE (p n)).obj X

/-- The successor transition in the lower-truncation sequence selected by an
antitone cutoff function. -/
abbrev step (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n : ℕ) :
    stage t X p (n + 1) ⟶ stage t X p n :=
  (t.natTransTruncGEOfLE (p (n + 1)) (p n)
    (hp (Nat.le_succ n))).app X

/-- The sequential inverse system of lower truncations selected by an
antitone sequence of integer cutoffs. -/
@[stacks 0H72]
def ofAntitone (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) : SequentialInverseSystem C :=
  Functor.ofOpSequence (step t X p hp)

/-- The object at `n` in an antitone lower-truncation sequence is the lower
truncation at `p n`. -/
@[simp]
theorem ofAntitone_obj (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n : ℕ) :
    (ofAntitone t X p hp).obj (op n) = stage t X p n := rfl

/-- The successor map of an antitone lower-truncation sequence is its
declared truncation comparison. -/
@[simp]
theorem ofAntitone_stepMap (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n : ℕ) :
    (ofAntitone t X p hp).stepMap n = step t X p hp n :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- Every transition of an antitone lower-truncation sequence is the direct
canonical comparison between the corresponding truncation functors. -/
theorem ofAntitone_transitionMap (t : TStructure C) (X : C)
    (p : ℕ → ℤ) (hp : Antitone p) {m n : ℕ} (h : m ≤ n) :
    (ofAntitone t X p hp).transitionMap h =
      (t.natTransTruncGEOfLE (p n) (p m) (hp h)).app X := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
      rw [SequentialInverseSystem.transitionMap_succ_factor _ h,
        ofAntitone_stepMap, ih]
      exact t.natTransTruncGEOfLE_trans_app _ _ _ _ _ X

/-- The integer cutoff sequence beginning at `c` and decreasing by one. -/
def offsetIndex (c : ℤ) (n : ℕ) : ℤ := c - (n : ℤ)

theorem offsetIndex_antitone (c : ℤ) : Antitone (offsetIndex c) := by
  intro i j hij
  exact sub_le_sub_left (Int.ofNat_le_ofNat_of_le hij) c

/-- The lower-truncation tower whose `n`th cutoff is `c - n`. -/
def offsetTower (t : TStructure C) (X : C) (c : ℤ) : SequentialInverseSystem C :=
  ofAntitone t X (offsetIndex c) (offsetIndex_antitone c)

@[simp]
theorem offsetTower_obj (t : TStructure C) (X : C) (c : ℤ) (n : ℕ) :
    (offsetTower t X c).obj (op n) = (t.truncGE (c - (n : ℤ))).obj X := rfl

@[simp]
theorem offsetTower_stepMap (t : TStructure C) (X : C) (c : ℤ) (n : ℕ) :
    (offsetTower t X c).stepMap n =
      (t.natTransTruncGEOfLE (c - ((n + 1 : ℕ) : ℤ)) (c - (n : ℤ))
        (offsetIndex_antitone c (Nat.le_succ n))).app X :=
  ofAntitone_stepMap t X _ _ n

/-- A finite tail is canonically the sequence with its cutoff function reindexed.
Its components are identity morphisms at the actual truncation objects. -/
def shiftIso (t : TStructure C) (X : C) (p : ℕ → ℤ) (hp : Antitone p) (n : ℕ) :
    (ofAntitone t X p hp).shift n ≅
      ofAntitone t X (fun i ↦ p (n + i))
        (fun _ _ h ↦ hp (Nat.add_le_add_left h n)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro i j f
    have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
    rw [hf]
    change ((ofAntitone t X p hp).shift n).transitionMap _ ≫ 𝟙 _ =
      𝟙 _ ≫ (ofAntitone t X (fun i ↦ p (n + i)) _).transitionMap _
    simp only [Category.comp_id, Category.id_comp,
      SequentialInverseSystem.shift_transitionMap, ofAntitone_transitionMap])

@[simp]
theorem shiftIso_hom_app (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n i : ℕ) :
    (shiftIso t X p hp n).hom.app (op i) = 𝟙 _ := rfl

/-- Equality of the cutoff functions gives a specified equality isomorphism of towers. -/
def congrIso (t : TStructure C) (X : C) (p q : ℕ → ℤ)
    (hp : Antitone p) (hq : Antitone q) (h : p = q) :
    ofAntitone t X p hp ≅ ofAntitone t X q hq :=
  eqToIso (by subst q; rfl)

/-- The specified reindexing isomorphism when a finite tail has cutoff function `q`. -/
def reindexIso (t : TStructure C) (X : C) (p q : ℕ → ℤ)
    (hp : Antitone p) (hq : Antitone q) (n : ℕ)
    (h : ∀ i, p (n + i) = q i) :
    (ofAntitone t X p hp).shift n ≅ ofAntitone t X q hq :=
  shiftIso t X p hp n ≪≫ congrIso t X _ q _ hq (funext h)

end

end CategoryTheory.Triangulated.TStructure.TruncGE.Sequence
