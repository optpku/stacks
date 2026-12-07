module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Localizations

This file complements mathlib's left-fraction preadditive localization API with the dual
right-fraction construction.  The canonical localization also receives the additive and
finite-product instances needed to use it as an additive category.

The right-fraction instances have lower priority than mathlib's left-fraction instances.  Thus a
multiplicative system carrying both calculi uses the existing left-fraction owner, while a
right-only calculus still obtains the expected structure automatically.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory

open MorphismProperty

namespace Localization

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u} [Category.{w} D]

/-- The preadditive structure transported from the opposite of a right-fraction localization. -/
@[implicit_reducible]
noncomputable def preadditiveOfHasRightCalculusOfFractions
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] : Preadditive D :=
  @Preadditive.ofFullyFaithful D _ Dᵒᵖᵒᵖ _
    (@instPreadditiveOpposite Dᵒᵖ _ (preadditive L.op W.op)) (opOp D)
      (Functor.FullyFaithful.ofFullyFaithful (opOp D))

/-- The right-fraction preadditive structure makes the localization functor additive. -/
theorem functorAdditiveOfHasRightCalculusOfFractions
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] :
    @L.Additive C D _ _ _ (preadditiveOfHasRightCalculusOfFractions L W) := by
  letI : Preadditive Dᵒᵖ := preadditive L.op W.op
  letI : L.op.Additive := functor_additive L.op W.op
  letI : Preadditive D := preadditiveOfHasRightCalculusOfFractions L W
  letI : (opOp D).Additive :=
    (Functor.FullyFaithful.ofFullyFaithful (opOp D)).additive_ofFullyFaithful
  constructor
  intro X Y f g
  apply (opOp D).map_injective
  rw [(opOp D).map_add (f := L.map f) (g := L.map g)]
  exact congrArg Quiver.Hom.op (L.op.map_add (f := f.op) (g := g.op))

/-- An additive preadditive structure on the target of a left-fraction localization is uniquely
the canonical one. -/
theorem preadditive_eq_of_additive_of_hasLeftCalculusOfFractions
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasLeftCalculusOfFractions] (P : Preadditive D)
    (hP : @L.Additive C D _ _ _ P) : P = preadditive L W := by
  have hId : @Functor.Additive D D _ _ P (preadditive L W) (𝟭 D) :=
    (@functor_additive_iff C D _ _ _ L W _ _ D _ (preadditive L W) P hP (𝟭 D)).2
      (functor_additive L W)
  apply Preadditive.ext
  funext X Y
  apply AddCommGroup.ext
  funext f g
  exact hId.map_add

/-- An additive preadditive structure on the target of a right-fraction localization is uniquely
the structure transported from the opposite localization. -/
theorem preadditive_eq_of_additive_of_hasRightCalculusOfFractions
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] (P : Preadditive D)
    (hP : @L.Additive C D _ _ _ P) :
    P = preadditiveOfHasRightCalculusOfFractions L W := by
  letI : Preadditive D := P
  letI : L.Additive := hP
  have hPop := preadditive_eq_of_additive_of_hasLeftCalculusOfFractions
    L.op W.op (instPreadditiveOpposite D) (inferInstance : L.op.Additive)
  unfold preadditiveOfHasRightCalculusOfFractions
  rw [← hPop]
  apply Preadditive.ext
  funext X Y
  apply AddCommGroup.ext
  funext f g
  change f + g = (Functor.FullyFaithful.ofFullyFaithful (opOp D)).preimage
    ((opOp D).map f + (opOp D).map g)
  exact ((Functor.FullyFaithful.ofFullyFaithful (opOp D)).preimage_map (f + g)).symm

/-- A localization by a left or right calculus of fractions has a unique preadditive structure
making the localization functor additive. -/
@[stacks 05QD]
theorem existsUniquePreadditive
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (hW : W.HasLeftCalculusOfFractions ∨ W.HasRightCalculusOfFractions) :
    ∃! P : Preadditive D, @L.Additive C D _ _ _ P := by
  rcases hW with hW | hW
  · letI := hW
    exact ⟨preadditive L W, functor_additive L W,
      fun P hP => preadditive_eq_of_additive_of_hasLeftCalculusOfFractions L W P hP⟩
  · letI := hW
    exact ⟨preadditiveOfHasRightCalculusOfFractions L W,
      functorAdditiveOfHasRightCalculusOfFractions L W,
      fun P hP => preadditive_eq_of_additive_of_hasRightCalculusOfFractions L W P hP⟩

end Localization

namespace MorphismProperty.Localization

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The canonical localization is preadditive when only a right calculus of fractions is
available.  Its low priority avoids a diamond with mathlib's left-fraction instance. -/
noncomputable instance (priority := 100) instPreadditiveOfHasRightCalculusOfFractions
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions] : Preadditive W.Localization :=
  Localization.preadditiveOfHasRightCalculusOfFractions W.Q W

/-- The canonical right-fraction localization functor is additive. -/
instance (priority := 100) instQAdditiveOfHasRightCalculusOfFractions
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions] : W.Q.Additive :=
  Localization.functorAdditiveOfHasRightCalculusOfFractions W.Q W

/-- A right-fraction localization of a category with a zero object has a zero object. -/
noncomputable instance (priority := 100) instHasZeroObjectOfHasRightCalculusOfFractions
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions] [HasZeroObject C] :
    HasZeroObject W.Localization := by
  classical
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  haveI : W.Q.EssSurj := Localization.essSurj W.Q W
  refine ⟨⟨W.Q.obj Z, ?_⟩⟩
  constructor
  · intro Y
    let e := W.Q.objObjPreimageIso Y
    refine ⟨⟨⟨W.Q.map (hZ.to_ (W.Q.objPreimage Y)) ≫ e.hom⟩, ?_⟩⟩
    intro f
    rw [← cancel_mono e.inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction W.Q W (f ≫ e.inv)
    have hs : W.Q.map (hZ.to_ φ.X') ≫ W.Q.map φ.s = 𝟙 _ := by
      rw [← W.Q.map_comp, hZ.eq_of_src (hZ.to_ φ.X' ≫ φ.s) (𝟙 Z), W.Q.map_id]
    calc
      f ≫ e.inv = (W.Q.map (hZ.to_ φ.X') ≫ W.Q.map φ.s) ≫ (f ≫ e.inv) := by
        rw [hs, Category.id_comp]
      _ = W.Q.map (hZ.to_ φ.X') ≫ W.Q.map φ.f := by
        rw [Category.assoc, hφ, φ.map_s_comp_map]
      _ = W.Q.map (hZ.to_ (W.Q.objPreimage Y)) := by
        rw [← W.Q.map_comp]
        exact congrArg W.Q.map (hZ.eq_of_src _ _)
  · intro Y
    let e := W.Q.objObjPreimageIso Y
    refine ⟨⟨⟨e.inv ≫ W.Q.map (hZ.from_ (W.Q.objPreimage Y))⟩, ?_⟩⟩
    intro f
    rw [← cancel_epi e.hom]
    simp only [Iso.hom_inv_id_assoc]
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction W.Q W (e.hom ≫ f)
    rw [hφ, ← cancel_epi (W.Q.map φ.s), φ.map_s_comp_map, ← W.Q.map_comp]
    exact congrArg W.Q.map (hZ.eq_of_tgt _ _)

/-- A left-fraction localization of an additive category has finite products. -/
noncomputable instance (priority := 110) instHasFiniteProductsOfHasLeftCalculusOfFractions
    [Preadditive C] (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
    [HasFiniteProducts C] :
    HasFiniteProducts W.Localization :=
      Functor.hasFiniteProducts_of_additive_of_essSurj W.Q

omit [Preadditive C] in
private theorem exists_common_right_denominator
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions] {X Y Z : C}
    (f : W.Q.obj X ⟶ W.Q.obj Y) (g : W.Q.obj X ⟶ W.Q.obj Z) :
    ∃ (T : C) (s : T ⟶ X) (_ : W s) (a : T ⟶ Y) (b : T ⟶ Z),
      W.Q.map s ≫ f = W.Q.map a ∧ W.Q.map s ≫ g = W.Q.map b := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction W.Q W f
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction W.Q W g
  obtain ⟨γ, hγ⟩ := (LeftFraction.mk φ.s ψ.s ψ.hs).exists_rightFraction
  refine ⟨γ.X', γ.s ≫ φ.s, W.comp_mem _ _ γ.hs φ.hs,
    γ.s ≫ φ.f, γ.f ≫ ψ.f, ?_, ?_⟩
  · rw [W.Q.map_comp, Category.assoc, hφ, φ.map_s_comp_map, W.Q.map_comp]
  · rw [hγ, W.Q.map_comp, Category.assoc, hψ, ψ.map_s_comp_map, W.Q.map_comp]

omit [Preadditive C] in
private theorem map_prod_hom_ext
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions] {X Y Z : C}
    [HasBinaryProduct X Y] (f g : W.Q.obj Z ⟶ W.Q.obj (X ⨯ Y))
    (hfst : f ≫ W.Q.map prod.fst = g ≫ W.Q.map prod.fst)
    (hsnd : f ≫ W.Q.map prod.snd = g ≫ W.Q.map prod.snd) : f = g := by
  obtain ⟨T, s, hs, a, b, ha, hb⟩ := exists_common_right_denominator W f g
  haveI : IsIso (W.Q.map s) := W.Q_inverts _ hs
  have h₁ : W.Q.map (a ≫ prod.fst) = W.Q.map (b ≫ prod.fst) := by
    simpa only [Functor.map_comp, ← ha, ← hb, Category.assoc] using
      congrArg (fun k => W.Q.map s ≫ k) hfst
  obtain ⟨T₁, t, ht, h₁⟩ :=
    (MorphismProperty.map_eq_iff_precomp W.Q W _ _).1 h₁
  have h₂ : W.Q.map ((t ≫ a) ≫ prod.snd) = W.Q.map ((t ≫ b) ≫ prod.snd) := by
    simpa only [Functor.map_comp, ← ha, ← hb, Category.assoc] using
      congrArg (fun k => W.Q.map t ≫ W.Q.map s ≫ k) hsnd
  obtain ⟨T₂, r, hr, h₂⟩ :=
    (MorphismProperty.map_eq_iff_precomp W.Q W _ _).1 h₂
  rw [← cancel_epi (W.Q.map s), ha, hb]
  apply (MorphismProperty.map_eq_iff_precomp W.Q W a b).2
  refine ⟨T₂, r ≫ t, W.comp_mem _ _ hr ht, ?_⟩
  apply prod.hom_ext
  · simpa only [Category.assoc] using congrArg (fun k => r ≫ k) h₁
  · simpa only [Category.assoc] using h₂

/-- A right-fraction localization of an additive category has finite products. -/
noncomputable instance (priority := 100) instHasFiniteProductsOfHasRightCalculusOfFractions
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions] [HasFiniteProducts C] :
    HasFiniteProducts W.Localization := by
  classical
  haveI : W.Q.EssSurj := Localization.essSurj W.Q W
  letI : ∀ Y : W.Localization, Nonempty (Y ⟶ W.Q.obj (⊤_ C)) := fun Y =>
    ⟨(W.Q.objObjPreimageIso Y).inv ≫ W.Q.map (terminal.from (W.Q.objPreimage Y))⟩
  letI : ∀ Y : W.Localization, Subsingleton (Y ⟶ W.Q.obj (⊤_ C)) := fun Y => by
    constructor
    intro f g
    let e := W.Q.objObjPreimageIso Y
    rw [← cancel_epi e.hom]
    obtain ⟨T, s, hs, a, b, ha, hb⟩ :=
      exists_common_right_denominator W (e.hom ≫ f) (e.hom ≫ g)
    haveI : IsIso (W.Q.map s) := W.Q_inverts _ hs
    rw [← cancel_epi (W.Q.map s), ha, hb, terminal.hom_ext a b]
  haveI : HasTerminal W.Localization := hasTerminal_of_unique (W.Q.obj (⊤_ C))
  have hpair (X Y : C) : HasLimit (pair (W.Q.obj X) (W.Q.obj Y)) := by
    let c : BinaryFan (W.Q.obj X) (W.Q.obj Y) :=
      BinaryFan.mk (W.Q.map (prod.fst : X ⨯ Y ⟶ X)) (W.Q.map prod.snd)
    refine HasLimit.mk ⟨c, IsLimit.ofExistsUnique ?_⟩
    dsimp only [c, BinaryFan.mk]
    intro d
    let e := W.Q.objObjPreimageIso d.pt
    obtain ⟨T, s, hs, a, b, ha, hb⟩ :=
      exists_common_right_denominator W
        (e.hom ≫ d.π.app ⟨WalkingPair.left⟩) (e.hom ≫ d.π.app ⟨WalkingPair.right⟩)
    haveI : IsIso (W.Q.map s) := W.Q_inverts _ hs
    let l : d.pt ⟶ W.Q.obj (X ⨯ Y) :=
      e.inv ≫ inv (W.Q.map s) ≫ W.Q.map (prod.lift a b)
    have hfst : l ≫ W.Q.map prod.fst = d.π.app ⟨WalkingPair.left⟩ := by
      rw [← cancel_epi e.hom, ← cancel_epi (W.Q.map s)]
      simp only [l, Category.assoc, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
      rw [← W.Q.map_comp, prod.lift_fst]
      exact ha.symm
    have hsnd : l ≫ W.Q.map prod.snd = d.π.app ⟨WalkingPair.right⟩ := by
      rw [← cancel_epi e.hom, ← cancel_epi (W.Q.map s)]
      simp only [l, Category.assoc, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
      rw [← W.Q.map_comp, prod.lift_snd]
      exact hb.symm
    refine ⟨l, ?_, ?_⟩
    · rintro ⟨j⟩
      cases j
      · exact hfst
      · exact hsnd
    · intro m hm
      rw [← cancel_epi e.hom]
      apply map_prod_hom_ext W
      · rw [Category.assoc, Category.assoc]
        exact congrArg (fun k => e.hom ≫ k) ((hm ⟨WalkingPair.left⟩).trans hfst.symm)
      · rw [Category.assoc, Category.assoc]
        exact congrArg (fun k => e.hom ≫ k) ((hm ⟨WalkingPair.right⟩).trans hsnd.symm)
  haveI : ∀ {X Y : W.Localization}, HasLimit (pair X Y) := by
    intro X Y
    haveI := hpair (W.Q.objPreimage X) (W.Q.objPreimage Y)
    exact hasLimit_of_iso
      (F := pair (W.Q.obj (W.Q.objPreimage X)) (W.Q.obj (W.Q.objPreimage Y)))
      (mapPairIso (W.Q.objObjPreimageIso X) (W.Q.objObjPreimageIso Y))
  haveI : HasBinaryProducts W.Localization := hasBinaryProducts_of_hasLimit_pair W.Localization
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- Localization by either calculus of fractions preserves the existence of finite products of an
additive source category. -/
@[stacks 05QE]
theorem hasFiniteProducts
    (W : MorphismProperty C) [HasFiniteProducts C]
    (hW : W.HasLeftCalculusOfFractions ∨ W.HasRightCalculusOfFractions) :
    HasFiniteProducts W.Localization := by
  rcases hW with hW | hW
  · letI := hW
    exact Functor.hasFiniteProducts_of_additive_of_essSurj W.Q
  · letI := hW
    exact Functor.hasFiniteProducts_of_additive_of_essSurj W.Q

variable (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
  [W.HasRightCalculusOfFractions]

/-- A localized object is zero exactly when a zero morphism out of it is inverted. -/
theorem objectIsZero_iff_exists_zero_out (X : C) :
    IsZero (W.Q.obj X) ↔ ∃ Y : C, W (0 : X ⟶ Y) := by
  constructor
  · intro hX
    have hzero : W.Q.map (0 : X ⟶ X) = W.Q.map (𝟙 X) := by
      rw [Functor.map_zero, Functor.map_id]
      exact ((IsZero.iff_id_eq_zero _).1 hX).symm
    obtain ⟨Y, s, hs, h⟩ :=
      (MorphismProperty.map_eq_iff_postcomp W.Q W (0 : X ⟶ X) (𝟙 X)).1 hzero
    have hs0 : s = 0 := by simpa using h.symm
    exact ⟨Y, hs0 ▸ hs⟩
  · rintro ⟨Y, hs⟩
    letI : IsIso (W.Q.map (0 : X ⟶ Y)) := W.Q_inverts _ hs
    apply (IsZero.iff_id_eq_zero _).2
    rw [← cancel_mono (W.Q.map (0 : X ⟶ Y))]
    simp

/-- A localized object is zero exactly when a zero morphism into it is inverted. -/
theorem objectIsZero_iff_exists_zero_in (X : C) :
    IsZero (W.Q.obj X) ↔ ∃ Y : C, W (0 : Y ⟶ X) := by
  constructor
  · intro hX
    have hzero : W.Q.map (0 : X ⟶ X) = W.Q.map (𝟙 X) := by
      rw [Functor.map_zero, Functor.map_id]
      exact ((IsZero.iff_id_eq_zero _).1 hX).symm
    obtain ⟨Y, s, hs, h⟩ :=
      (MorphismProperty.map_eq_iff_precomp W.Q W (0 : X ⟶ X) (𝟙 X)).1 hzero
    have hs0 : s = 0 := by simpa using h.symm
    exact ⟨Y, hs0 ▸ hs⟩
  · rintro ⟨Y, hs⟩
    letI : IsIso (W.Q.map (0 : Y ⟶ X)) := W.Q_inverts _ hs
    apply (IsZero.iff_id_eq_zero _).2
    rw [← cancel_epi (W.Q.map (0 : Y ⟶ X))]
    simp

/-- The zero-object criterion for an object in an additive localization, in its symmetric
three-condition form. -/
@[stacks 05QF]
theorem objectIsZero_tfae (X : C) :
    List.TFAE [IsZero (W.Q.obj X), ∃ Y : C, W (0 : X ⟶ Y), ∃ Y : C, W (0 : Y ⟶ X)] :=
  by
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨objectIsZero_iff_exists_zero_out W X,
    (objectIsZero_iff_exists_zero_out W X).symm.trans
      (objectIsZero_iff_exists_zero_in W X), List.tfae_singleton _⟩

end MorphismProperty.Localization

end CategoryTheory
