module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.Pullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Chain Complex Shift

@stack 011A

The canonical shift on `ChainComplex C ℤ`, obtained by pulling back the cochain-complex shift
along integer negation and transporting across `ChainComplex.cochainComplexEquivalence`.

Mathlib provides `CochainComplex.shiftFunctorObjXIso` but not the chain-complex analogue.
This module fills that gap with the degree-identification API for `K⟦k⟧` in the chain setting.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u

namespace ChainComplex

noncomputable section

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The cochain-complex category equipped with the integer shift pulled back along negation. -/
abbrev cochainShiftPullback :=
  PullbackShift (CochainComplex C ℤ) (negAddMonoidHom : ℤ →+ ℤ)

/-- Reindexing by integer negation identifies chain complexes with the pullback shift owner. -/
abbrev chainCochainEquiv : ChainComplex C ℤ ≌ cochainShiftPullback C :=
  ChainComplex.cochainComplexEquivalence C

/-- The canonical reindexing functor from chain complexes to cochain complexes. -/
abbrev chainToCochain : ChainComplex C ℤ ⥤ cochainShiftPullback C :=
  (chainCochainEquiv C).functor

/-- The inverse reindexing functor from cochain complexes to chain complexes. -/
abbrev cochainToChain : cochainShiftPullback C ⥤ ChainComplex C ℤ :=
  (chainCochainEquiv C).inverse

/-- The chain-complex shift transported from the cochain-complex shift along reindexing. -/
abbrev shiftFunctorAux (k : ℤ) : ChainComplex C ℤ ⥤ ChainComplex C ℤ :=
  chainToCochain C ⋙ shiftFunctor (cochainShiftPullback C) k ⋙ cochainToChain C

/-- The transported shift evaluates in degree `n` as the original complex in degree `n + k`. -/
theorem shiftFunctorAux_obj_X (k : ℤ) (K : ChainComplex C ℤ) (n : ℤ) :
    ((shiftFunctorAux C k).obj K).X n = K.X (n + k) := by
  change K.X (-(-n + -k)) = K.X (n + k)
  congr 1
  omega

/-- The counit comparison defining `shiftFunctorAuxIso` is natural in the chain complex. -/
theorem shiftFunctorAuxIso_naturality (k : ℤ) {K L : ChainComplex C ℤ} (φ : K ⟶ L) :
    ((shiftFunctorAux C k ⋙ chainToCochain C).map φ) ≫
        ((chainCochainEquiv C).counitIso.app
          ((shiftFunctor (cochainShiftPullback C) k).obj ((chainToCochain C).obj L))).hom =
      ((chainCochainEquiv C).counitIso.app
          ((shiftFunctor (cochainShiftPullback C) k).obj ((chainToCochain C).obj K))).hom ≫
        ((chainToCochain C ⋙ shiftFunctor (cochainShiftPullback C) k).map φ) := by
  exact (chainCochainEquiv C).counitIso.hom.naturality
    ((shiftFunctor (cochainShiftPullback C) k).map ((chainToCochain C).map φ))

/-- Reindexing chain complexes as cochain complexes intertwines the transported shifts. -/
def shiftFunctorAuxIso (k : ℤ) :
    shiftFunctorAux C k ⋙ chainToCochain C ≅
      chainToCochain C ⋙ shiftFunctor (cochainShiftPullback C) k :=
  NatIso.ofComponents
    (fun K ↦ (chainCochainEquiv C).counitIso.app
      ((shiftFunctor (cochainShiftPullback C) k).obj ((chainToCochain C).obj K)))
    (fun φ ↦ shiftFunctorAuxIso_naturality C k φ)

/-- Chain complexes indexed by `ℤ` carry the canonical shift. -/
@[stacks 011A]
noncomputable instance instHasShift : HasShift (ChainComplex C ℤ) ℤ :=
  Functor.FullyFaithful.hasShift
    (Functor.FullyFaithful.ofFullyFaithful _)
    (fun k ↦ shiftFunctorAux C k)
    (fun k ↦ shiftFunctorAuxIso C k)

/-- Reindexing a chain complex as a cochain complex commutes with every integer shift. -/
noncomputable instance instChainToCochainCommShift : (chainToCochain C).CommShift ℤ :=
  Functor.CommShift.ofHasShiftOfFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (chainToCochain C))
    (shiftFunctorAux C) (shiftFunctorAuxIso C)

variable {C}

/-- The degree-`n` term of the shifted chain complex `K⟦k⟧` is `K.X (n + k)`. -/
theorem shiftFunctor_obj_X (k : ℤ) (K : ChainComplex C ℤ) (n : ℤ) :
    (K⟦k⟧).X n = K.X (n + k) :=
  shiftFunctorAux_obj_X C k K n

/-- The degree identification for a shifted chain complex after replacing `i + k` by an equal
index `j`. -/
theorem shiftFunctor_obj_X_eq (K : ChainComplex C ℤ) (k i j : ℤ) (h : j = i + k) :
    (K⟦k⟧).X i = K.X j := by
  rw [shiftFunctor_obj_X, h]

/-- The canonical degree isomorphism `(K⟦k⟧).X i ≅ K.X j` when `j = i + k`. -/
@[stacks 011A "chain-complex shift degree isomorphism", simp]
def shiftFunctorObjXIso (K : ChainComplex C ℤ) (k i j : ℤ) (h : j = i + k) :
    (K⟦k⟧).X i ≅ K.X j :=
  eqToIso (shiftFunctor_obj_X_eq K k i j h)

set_option backward.isDefEq.respectTransparency false in
/-- The differential formula with arbitrary names for the translated degrees. -/
@[reassoc]
theorem shiftFunctorObjXIso_d (K : ChainComplex C ℤ) (k i j i' j' : ℤ)
    (hi : i' = i + k) (hj : j' = j + k) :
    (K⟦k⟧).d i j ≫ (K.shiftFunctorObjXIso k j j' hj).hom =
      (K.shiftFunctorObjXIso k i i' hi).hom ≫ (k.negOnePow • K.d i' j') := by
  have h (a b a' b' : ℤ) (ha : a = a') (hb : b = b') :
      (k.negOnePow • K.d a b) ≫ (eqToIso (congrArg K.X hb)).hom =
        (eqToIso (congrArg K.X ha)).hom ≫ (k.negOnePow • K.d a' b') := by
    subst a' b'
    simp
  change ((-k).negOnePow • K.d _ _) ≫ (eqToIso _).hom = _
  rw [Int.negOnePow_neg]
  exact h (-(-i + -k)) (-(-j + -k)) i' j' (by omega) (by omega)

/-- The differential formula after transporting the source degree back. -/
@[reassoc]
theorem shiftFunctorObjXIso_inv_d (K : ChainComplex C ℤ) (k i j i' j' : ℤ)
    (hi : i' = i + k) (hj : j' = j + k) :
    (K.shiftFunctorObjXIso k i i' hi).inv ≫ (K⟦k⟧).d i j =
      (k.negOnePow • K.d i' j') ≫ (K.shiftFunctorObjXIso k j j' hj).inv := by
  apply (cancel_mono (K.shiftFunctorObjXIso k j j' hj).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [shiftFunctorObjXIso_d K k i j i' j' hi hj, Iso.inv_hom_id_assoc]

/-- Via the canonical degree identifications, the differential of `K⟦k⟧` is the signed
translation of the differential of `K`. -/
theorem shiftFunctor_obj_d (k : ℤ) (K : ChainComplex C ℤ) (i j : ℤ) :
    (K.shiftFunctorObjXIso k i (i + k) rfl).inv ≫ (K⟦k⟧).d i j =
      (k.negOnePow • K.d (i + k) (j + k)) ≫
        (K.shiftFunctorObjXIso k j (j + k) rfl).inv := by
  apply (cancel_mono (K.shiftFunctorObjXIso k j (j + k) rfl).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [shiftFunctorObjXIso_d K k i j (i + k) (j + k) rfl rfl,
    Iso.inv_hom_id_assoc]

/-- Via the canonical degree identifications, shifting a chain map translates its components. -/
theorem shiftFunctor_map_f (k : ℤ) {K L : ChainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (K.shiftFunctorObjXIso k n (n + k) rfl).inv ≫
        ((shiftFunctor (ChainComplex C ℤ) k).map f).f n =
      f.f (n + k) ≫ (L.shiftFunctorObjXIso k n (n + k) rfl).inv := by
  have h (a a' : ℤ) (ha : a = a') :
      (eqToIso (congrArg K.X ha)).inv ≫ f.f a =
        f.f a' ≫ (eqToIso (congrArg L.X ha)).inv := by
    subst a'
    simp
  exact h (-(-n + -k)) (n + k) (by omega)

namespace Shift.MinusOne

/-- The degree isomorphism for `K⟦-1⟧` at degree `n`. -/
@[stacks 011A "minus-one chain-shift degree isomorphism"]
abbrev xIso (K : ChainComplex C ℤ) (n : ℤ) :
    (K⟦(-1 : ℤ)⟧).X n ≅ K.X (n - 1) :=
  K.shiftFunctorObjXIso (-1) n (n - 1) (sub_eq_add_neg n 1)

/-- The degree isomorphism from `K⟦-1⟧` at `n + 1` to `K` at `n`. -/
abbrev succXIso (K : ChainComplex C ℤ) (n : ℤ) :
    (K⟦(-1 : ℤ)⟧).X (n + 1) ≅ K.X n :=
  xIso K (n + 1) ≪≫ K.XIsoOfEq (add_sub_cancel_right n 1)

/-- Shifting the natural degree `n + 1` down by one gives natural degree `n`. -/
theorem add_succNat_index (n : ℕ) :
    (-1 : ℤ) + ((Nat.succ n : ℕ) : ℤ) = (n : ℤ) := by omega

/-- The degree isomorphism from `K⟦-1⟧` at natural degree `n + 1` to `K` at natural degree
`n`. -/
@[stacks 011A "minus-one chain shift in a successor natural degree"]
def succNatXIso (K : ChainComplex C ℤ) (n : ℕ) :
    (K⟦(-1 : ℤ)⟧).X ((Nat.succ n : ℕ) : ℤ) ≅ K.X (n : ℤ) :=
  K.shiftFunctorObjXIso (-1) ((Nat.succ n : ℕ) : ℤ) (n : ℤ) <|
    (add_succNat_index n).symm.trans (add_comm (-1) ((Nat.succ n : ℕ) : ℤ))

/-- Under the standard degree identifications, the differential on `K⟦-1⟧` is the negative
of the translated differential on `K`. -/
theorem differential (K : ChainComplex C ℤ) (i j : ℤ) :
    (K⟦(-1 : ℤ)⟧).d i j =
      (xIso K i).hom ≫ (-K.d (i - 1) (j - 1)) ≫
        (xIso K j).inv := by
  apply (cancel_mono (xIso K j).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa [xIso] using
    shiftFunctorObjXIso_d K (-1) i j (i - 1) (j - 1)
      (sub_eq_add_neg i 1) (sub_eq_add_neg j 1)

end Shift.MinusOne

end

end ChainComplex
