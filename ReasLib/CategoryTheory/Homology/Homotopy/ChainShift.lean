module

public import ReasLib.CategoryTheory.Homology.ChainShift
public import ReasLib.CategoryTheory.Homology.Homotopy.CochainShift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies and Shifts of Chain Complexes

Reindexing by integer negation transports the cochain self-homotopy description to chain
complexes, where self-homotopies correspond to maps into the `1`-shifted target.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace ChainComplex

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ChainCochain

namespace Homotopy

/-- The component family obtained by reindexing a chain homotopy along integer negation. -/
def toCochainHom {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy a b) (p q : ℤ) :
    ((chainToCochain C).obj A).X p ⟶ ((chainToCochain C).obj B).X q :=
  h.hom (-p) (-q)

/-- Reindexing a chain homotopy along negation preserves its shape condition. -/
theorem toCochainHom_zero {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy a b) (p q : ℤ) (hpq : ¬(ComplexShape.up ℤ).Rel q p) :
    toCochainHom h p q = 0 := sorry

/-- Reindexing a chain homotopy along negation preserves the homotopy equation. -/
theorem toCochainHom_comm {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy a b) (p : ℤ) :
    ((chainToCochain C).map a).f p =
      dNext p (toCochainHom h) +
        prevD p (toCochainHom h) +
          ((chainToCochain C).map b).f p := sorry

/-- Reindex a chain homotopy as a cochain homotopy by negating degrees. -/
def toCochain {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy a b) :
    Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b) :=
  Homotopy.mk (toCochainHom h)
    (toCochainHom_zero h) (toCochainHom_comm h)

/-- The component family obtained by transporting a reindexed cochain homotopy back to chain
degrees. -/
def toChainHom {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b))
    (i j : ℤ) : A.X i ⟶ B.X j :=
  (A.XIsoOfEq (Int.neg_neg i).symm).hom ≫ h.hom (-i) (-j) ≫
    (B.XIsoOfEq (Int.neg_neg j)).hom

/-- Transporting a reindexed homotopy back to chains preserves its shape condition. -/
theorem toChainHom_zero {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b))
    (i j : ℤ) (hij : ¬(ComplexShape.down ℤ).Rel j i) :
    toChainHom h i j = 0 := sorry

/-- Transporting a reindexed homotopy back to chains preserves the homotopy equation. -/
theorem toChainHom_comm {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b))
    (i : ℤ) :
    a.f i = dNext i (toChainHom h) +
      prevD i (toChainHom h) + b.f i := sorry

/-- Transport a homotopy of reindexed cochain maps back to the corresponding chain maps. -/
def toChain {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b)) :
    Homotopy a b :=
  Homotopy.mk (toChainHom h)
    (toChainHom_zero h) (toChainHom_comm h)

/-- Reindexing a chain homotopy to cochains and back is the identity. -/
theorem toChain_toCochain {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy a b) :
    toChain (toCochain h) = h := sorry

/-- Transporting a reindexed cochain homotopy back to chains and forward is the identity. -/
theorem toCochain_toChain {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b)) :
    toCochain (toChain h) = h := sorry

/-- Reindexing along integer negation gives an equivalence between chain and cochain
homotopies. -/
def equiv {A B : ChainComplex C ℤ} {a b : A ⟶ B} :
    Homotopy a b ≃
      Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b) where
  toFun := toCochain
  invFun := toChain
  left_inv := toChain_toCochain
  right_inv := toCochain_toChain

end Homotopy

namespace Shift

/-- The objectwise shift comparison for reindexing a chain complex as a cochain complex. -/
noncomputable def commIso (K : ChainComplex C ℤ) (k : ℤ) :
    (chainToCochain C).obj (K⟦k⟧) ≅
      (shiftFunctor (cochainShiftPullback C) k).obj ((chainToCochain C).obj K) :=
  ((chainToCochain C).commShiftIso k).app K

/-- Reindexing identifies the `k`-shift of a chain complex with the `(-k)`-shift of the
associated cochain complex. -/
noncomputable def iso (K : ChainComplex C ℤ) (k : ℤ) :
    ((chainToCochain C).obj (K⟦k⟧) : CochainComplex C ℤ) ≅
      (shiftFunctor (CochainComplex C ℤ) (-k)).obj ((chainToCochain C).obj K) :=
  commIso K k ≪≫
    (pullbackShiftIso (CochainComplex C ℤ) (negAddMonoidHom : ℤ →+ ℤ) k (-k) rfl).app
      ((chainToCochain C).obj K)

/-- Reindexing identifies cochain maps into a `(-k)`-shift with chain maps into the
corresponding `k`-shift. -/
noncomputable def homEquiv (A B : ChainComplex C ℤ) (k : ℤ) :
    (((chainToCochain C).obj A : CochainComplex C ℤ) ⟶
      (shiftFunctor (CochainComplex C ℤ) (-k)).obj ((chainToCochain C).obj B)) ≃
      (A ⟶ B⟦k⟧) :=
  (((chainCochainEquiv C).fullyFaithfulFunctor.homEquiv).trans
    ((Iso.refl _).homCongr (iso B k))).symm

end Shift

end ChainCochain

namespace Homotopy

/-- Self-homotopies of a chain map are canonically maps into the `1`-shifted target. -/
@[stacks 011C]
noncomputable def selfEquivShiftHom {A B : ChainComplex C ℤ} (a : A ⟶ B) :
    Homotopy a a ≃ (A ⟶ B⟦(1 : ℤ)⟧) :=
  ChainCochain.Homotopy.equiv.trans
    ((CochainComplex.Homotopy.selfEquivShiftHom ((chainToCochain C).map a)).trans
      (ChainCochain.Shift.homEquiv A B 1))

/-- Reindexing and the shift comparison preserve addition of morphisms. -/
theorem shiftHomEquiv_add {A B : ChainComplex C ℤ} (k : ℤ)
    (f g : ((chainToCochain C).obj A : CochainComplex C ℤ) ⟶
      (shiftFunctor (CochainComplex C ℤ) (-k)).obj ((chainToCochain C).obj B)) :
    ChainCochain.Shift.homEquiv A B k (f + g) =
      ChainCochain.Shift.homEquiv A B k f + ChainCochain.Shift.homEquiv A B k g := by
  have hadd (φ ψ : A ⟶ B⟦k⟧) :
      (chainCochainEquiv C).functor.map (φ + ψ) =
        (chainCochainEquiv C).functor.map φ + (chainCochainEquiv C).functor.map ψ := rfl
  apply (ChainCochain.Shift.homEquiv A B k).symm.injective
  simp [ChainCochain.Shift.homEquiv, Iso.homCongr, hadd, Preadditive.add_comp]

/-- The canonical self-homotopy identification preserves addition of components. -/
theorem selfEquivShiftHom_trans {A B : ChainComplex C ℤ} (a : A ⟶ B)
    (h k : Homotopy a a) :
    selfEquivShiftHom a (h.trans k) = selfEquivShiftHom a h + selfEquivShiftHom a k := by
  have ht : ChainCochain.Homotopy.toCochain (h.trans k) =
      (ChainCochain.Homotopy.toCochain h).trans (ChainCochain.Homotopy.toCochain k) := by
    ext i j
    rfl
  simp only [selfEquivShiftHom, Equiv.trans_apply, ChainCochain.Homotopy.equiv,
    Equiv.coe_fn_mk, ht, CochainComplex.Homotopy.selfEquivShiftHom_trans]
  exact shiftHomEquiv_add 1 _ _

/-- Shifted maps act by adding the corresponding self-homotopy. -/
noncomputable instance instVAdd {A B : ChainComplex C ℤ} (a b : A ⟶ B) :
    VAdd (A ⟶ B⟦(1 : ℤ)⟧) (Homotopy a b) where
  vadd k h := ((selfEquivShiftHom a).symm k).trans h

/-- Computation rule for the canonical action. -/
@[simp] theorem vadd_eq {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (k : A ⟶ B⟦(1 : ℤ)⟧) (h : Homotopy a b) :
    k +ᵥ h = ((selfEquivShiftHom a).symm k).trans h := rfl

/-- In each degree the action adds the corresponding self-homotopy component. -/
theorem vadd_hom {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (k : A ⟶ B⟦(1 : ℤ)⟧) (h : Homotopy a b) (i j : ℤ) :
    (k +ᵥ h).hom i j = ((selfEquivShiftHom a).symm k).hom i j + h.hom i j := rfl

/-- When inhabited, homotopies form the torsor with the canonical translation action.
Subtraction sends `h₁ - h₂` to the shifted map associated to `h₁.trans h₂.symm`. -/
@[stacks 011C, reducible]
noncomputable def canonicalAddTorsor {A B : ChainComplex C ℤ} (a b : A ⟶ B)
    [Nonempty (Homotopy a b)] : AddTorsor (A ⟶ B⟦(1 : ℤ)⟧) (Homotopy a b) :=
  _root_.Homotopy.addTorsorOfSelfEquiv (selfEquivShiftHom a) (selfEquivShiftHom_trans a)

@[simp] theorem canonicalAddTorsor_vadd {A B : ChainComplex C ℤ} (a b : A ⟶ B)
    [Nonempty (Homotopy a b)] (k : A ⟶ B⟦(1 : ℤ)⟧) (h : Homotopy a b) :
    (canonicalAddTorsor a b).vadd k h = k +ᵥ h := rfl

@[simp] theorem canonicalAddTorsor_vsub {A B : ChainComplex C ℤ} (a b : A ⟶ B)
    [Nonempty (Homotopy a b)] (h₁ h₂ : Homotopy a b) :
    (canonicalAddTorsor a b).vsub h₁ h₂ = selfEquivShiftHom a (h₁.trans h₂.symm) := rfl

end Homotopy

end

end ChainComplex
