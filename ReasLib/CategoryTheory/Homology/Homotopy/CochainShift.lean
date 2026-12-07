module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies and Shifts of Cochain Complexes

Self-homotopies of a cochain map are identified with maps into the `(-1)`-shifted target.  The
nonempty set of homotopies between two fixed maps is recorded as a principal homogeneous space.
-/

@[expose] public section

open CategoryTheory

universe v u

variable {ι : Type*} {c : ComplexShape ι}
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K L : HomologicalComplex C c} {f g : K ⟶ L}

namespace Homotopy

/-- Transport both endpoints of a homotopy along equalities of morphisms. -/
def congrEquiv {f' g' : K ⟶ L} (hf : f = f') (hg : g = g') :
    Homotopy f g ≃ Homotopy f' g' :=
  Equiv.cast (congrArg₂ Homotopy hf hg)

/-- Translating a homotopy by a fixed reverse homotopy and then translating back is the
identity. -/
theorem translateEquivSelf_leftInverse (h : Homotopy f g) (k : Homotopy f g) :
    (k.trans h.symm).trans h = k := by
  ext i j
  simp [Homotopy.trans_hom, Homotopy.symm_hom, add_assoc]

/-- Translating a self-homotopy by a fixed homotopy and then by its reverse is the identity. -/
theorem translateEquivSelf_rightInverse (h : Homotopy f g) (k : Homotopy f f) :
    (k.trans h).trans h.symm = k := by
  ext i j
  simp [Homotopy.trans_hom, Homotopy.symm_hom, add_assoc]

/-- A chosen homotopy from `f` to `g` identifies all such homotopies with self-homotopies of
`f`. -/
def translateEquivSelf (h : Homotopy f g) : Homotopy f g ≃ Homotopy f f where
  toFun k := k.trans h.symm
  invFun k := k.trans h
  left_inv := translateEquivSelf_leftInverse h
  right_inv := translateEquivSelf_rightInverse h

/-- Self-homotopies of a morphism are equivalent to homotopies from zero to zero. -/
def selfEquivZero (f : K ⟶ L) :
    Homotopy f f ≃ Homotopy (0 : K ⟶ L) (0 : K ⟶ L) :=
  equivSubZero.trans (congrEquiv (sub_self f) rfl)

/-- If self-homotopies of `f` are identified with `G`, then homotopies from `f` to `g` are
either empty or equivalent to `G`. -/
theorem isEmpty_or_nonempty_equiv {G : Type*} (f g : K ⟶ L)
    (e : Homotopy f f ≃ G) :
    IsEmpty (Homotopy f g) ∨ Nonempty (Homotopy f g ≃ G) := sorry

/-- An identification of self-homotopies that preserves composition gives the explicit
translation torsor. The compatibility hypothesis is essential: a bare equivalence does not
specify an action of the given group. -/
@[reducible]
def addTorsorOfSelfEquiv {G : Type*} [AddGroup G]
    (e : Homotopy f f ≃ G)
    (he : ∀ h k : Homotopy f f, e (h.trans k) = e h + e k)
    [Nonempty (Homotopy f g)] : AddTorsor G (Homotopy f g) where
  vadd k h := (e.symm k).trans h
  zero_vadd h := by
    have hr : (Homotopy.refl f).trans (Homotopy.refl f) = Homotopy.refl f := by
      ext i j
      simp
    have h0 : e (Homotopy.refl f) = 0 := by
      apply add_left_cancel (a := e (Homotopy.refl f))
      simpa only [hr, add_zero] using (he (Homotopy.refl f) (Homotopy.refl f)).symm
    have h0' : e.symm 0 = Homotopy.refl f := by
      apply e.injective
      simpa using h0.symm
    change (e.symm 0).trans h = h
    rw [h0']
    ext i j
    simp
  add_vadd x y h := by
    have hxy : e.symm (x + y) = (e.symm x).trans (e.symm y) := by
      apply e.injective
      simp only [he, Equiv.apply_symm_apply]
    change (e.symm (x + y)).trans h = (e.symm x).trans ((e.symm y).trans h)
    rw [hxy]
    ext i j
    simp [add_assoc]
  vsub h₁ h₂ := e (h₁.trans h₂.symm)
  nonempty := inferInstance
  vsub_vadd' h₁ h₂ := by
    change (e.symm (e (h₁.trans h₂.symm))).trans h₂ = h₁
    rw [Equiv.symm_apply_apply]
    exact translateEquivSelf_leftInverse h₂ h₁
  vadd_vsub' k h := by
    change e (((e.symm k).trans h).trans h.symm) = k
    rw [translateEquivSelf_rightInverse, Equiv.apply_symm_apply]

/-- Transport of endpoints leaves the homotopy components unchanged. -/
@[simp] theorem congrEquiv_hom {f' g' : K ⟶ L} (hf : f = f') (hg : g = g')
    (h : Homotopy f g) (i j : ι) :
    (congrEquiv hf hg h).hom i j = h.hom i j := by
  subst f'
  subst g'
  rfl

/-- Passing from a self-homotopy to a zero self-homotopy preserves its components. -/
@[simp] theorem selfEquivZero_hom (f : K ⟶ L) (h : Homotopy f f) (i j : ι) :
    (selfEquivZero f h).hom i j = h.hom i j := by
  simp only [selfEquivZero, Equiv.trans_apply, congrEquiv_hom]
  rfl

end Homotopy

namespace CochainComplex

namespace Homotopy

open HomComplex

noncomputable section

variable {A B : CochainComplex C ℤ}

/-- For a degree `-1` cochain, the zero-homotopy equation is exactly the cocycle condition. -/
theorem zeroCochain_iff (z : Cochain A B (-1)) :
    Cochain.ofHom (0 : A ⟶ B) = δ (-1) 0 z + Cochain.ofHom (0 : A ⟶ B) ↔
      z ∈ cocycle A B (-1) := sorry

/-- Homotopies from the zero cochain map to itself are canonically degree `-1` cocycles. -/
noncomputable def zeroEquivCocycle :
    Homotopy (0 : A ⟶ B) 0 ≃ Cocycle A B (-1) :=
  (Cochain.equivHomotopy (0 : A ⟶ B) 0).trans
    (Equiv.subtypeEquivRight zeroCochain_iff)

/-- Self-homotopies of a cochain map are canonically maps into the `(-1)`-shifted target. -/
@[stacks 011I]
noncomputable def selfEquivShiftHom (a : A ⟶ B) :
    Homotopy a a ≃ (A ⟶ B⟦(-1 : ℤ)⟧) :=
  (_root_.Homotopy.selfEquivZero a).trans
    (zeroEquivCocycle.trans Cocycle.equivHomShift.symm.toEquiv)

/-- The canonical self-homotopy identification preserves addition of components. -/
theorem selfEquivShiftHom_trans (a : A ⟶ B) (h k : Homotopy a a) :
    selfEquivShiftHom a (h.trans k) = selfEquivShiftHom a h + selfEquivShiftHom a k := by
  change Cocycle.equivHomShift.symm
      (zeroEquivCocycle (_root_.Homotopy.selfEquivZero a (h.trans k))) =
    Cocycle.equivHomShift.symm (zeroEquivCocycle (_root_.Homotopy.selfEquivZero a h)) +
      Cocycle.equivHomShift.symm (zeroEquivCocycle (_root_.Homotopy.selfEquivZero a k))
  rw [← map_add]
  congr 1
  ext p q hpq
  change (_root_.Homotopy.selfEquivZero a (h.trans k)).hom p q =
    (_root_.Homotopy.selfEquivZero a h).hom p q +
      (_root_.Homotopy.selfEquivZero a k).hom p q
  simp only [_root_.Homotopy.selfEquivZero_hom, _root_.Homotopy.trans_hom]

/-- Shifted maps act by adding the corresponding self-homotopy. -/
noncomputable instance instVAdd (a b : A ⟶ B) :
    VAdd (A ⟶ B⟦(-1 : ℤ)⟧) (Homotopy a b) where
  vadd k h := ((selfEquivShiftHom a).symm k).trans h

/-- Computation rule for the canonical action. -/
@[simp] theorem vadd_eq {a b : A ⟶ B} (k : A ⟶ B⟦(-1 : ℤ)⟧)
    (h : Homotopy a b) :
    k +ᵥ h = ((selfEquivShiftHom a).symm k).trans h := rfl

/-- In each degree the action adds the corresponding self-homotopy component. -/
theorem vadd_hom {a b : A ⟶ B} (k : A ⟶ B⟦(-1 : ℤ)⟧)
    (h : Homotopy a b) (i j : ℤ) :
    (k +ᵥ h).hom i j = ((selfEquivShiftHom a).symm k).hom i j + h.hom i j := rfl

/-- When inhabited, homotopies form the torsor with the canonical translation action.
Subtraction sends `h₁ - h₂` to the shifted map associated to `h₁.trans h₂.symm`. -/
@[stacks 011I, reducible]
noncomputable def canonicalAddTorsor (a b : A ⟶ B) [Nonempty (Homotopy a b)] :
    AddTorsor (A ⟶ B⟦(-1 : ℤ)⟧) (Homotopy a b) :=
  _root_.Homotopy.addTorsorOfSelfEquiv (selfEquivShiftHom a) (selfEquivShiftHom_trans a)

@[simp] theorem canonicalAddTorsor_vadd (a b : A ⟶ B) [Nonempty (Homotopy a b)]
    (k : A ⟶ B⟦(-1 : ℤ)⟧) (h : Homotopy a b) :
    (canonicalAddTorsor a b).vadd k h = k +ᵥ h := rfl

@[simp] theorem canonicalAddTorsor_vsub (a b : A ⟶ B) [Nonempty (Homotopy a b)]
    (h₁ h₂ : Homotopy a b) :
    (canonicalAddTorsor a b).vsub h₁ h₂ = selfEquivShiftHom a (h₁.trans h₂.symm) := rfl

end

end Homotopy

end CochainComplex
