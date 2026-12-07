module

public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Special and Co-special Triangles

This leaf separates the Hom-exactness properties of an arbitrary triangle from
the stronger hypothesis that it is distinguished.  The covariant property is
primitive; the contravariant property is its canonical opposite-category view.
This makes both properties available in settings where a chosen class of
triangles is not yet installed as a pretriangulated structure.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open CategoryTheory.Category CategoryTheory.Preadditive

universe v u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Pretriangulated.Triangle

open CategoryTheory.Pretriangulated.Opposite

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]

/-- Remark 13.4.4 (1), Stacks 09WA: a triangle is special when every shift has
exact covariant Hom sequences in all three adjacent positions. -/
@[stacks 09WA]
class IsSpecial (T : Triangle D) : Prop where
  /-- Exactness at the second object of each shifted special triangle. -/
  exact₂ (n : ℤ) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₁))
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₂))
  /-- Exactness at the third object of each shifted special triangle. -/
  exact₃ (n : ℤ) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₂))
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₃))
  /-- Exactness at the shifted first object of each shifted special triangle. -/
  exact₁ (n : ℤ) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₃))
      ((preadditiveCoyoneda.obj (op W)).map (((T⟦n⟧ : Triangle D).mor₁)⟦(1 : ℤ)⟧'))

/-- Covariant Hom exactness is invariant under an isomorphism of pairs. -/
private theorem exact_of_iso {X Y Z X' Y' Z' : D}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (e₁ : X ≅ X') (e₂ : Y ≅ Y') (e₃ : Z ≅ Z')
    (c₁ : e₁.hom ≫ f' = f ≫ e₂.hom) (c₂ : e₂.hom ≫ g' = g ≫ e₃.hom)
    (W : D) (h : ∀ W : D, Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map f)
      ((preadditiveCoyoneda.obj (op W)).map g)) :
    Function.Exact ((preadditiveCoyoneda.obj (op W)).map f')
      ((preadditiveCoyoneda.obj (op W)).map g') := by
  have ci : e₂.inv ≫ g = g' ≫ e₃.inv := by
    apply (cancel_mono e₃.hom).1
    simp [Category.assoc, ← c₂]
  have hz : f ≫ g = 0 := by
    have hx := (h X).apply_apply_eq_zero (𝟙 X)
    change (𝟙 X ≫ f) ≫ g = 0 at hx
    simpa only [Category.id_comp] using hx
  have hz' : f' ≫ g' = 0 := by
    apply (cancel_epi e₁.hom).1
    calc
      e₁.hom ≫ (f' ≫ g') = (f ≫ g) ≫ e₃.hom := by
        rw [← Category.assoc, c₁, Category.assoc, c₂, ← Category.assoc]
      _ = e₁.hom ≫ 0 := by simp [hz]
  intro y
  change y ≫ g' = 0 ↔ ∃ x, x ≫ f' = y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h W (y ≫ e₂.inv)).1 (by
      change (y ≫ e₂.inv) ≫ g = 0
      rw [Category.assoc, ci, ← Category.assoc, hy, zero_comp])
    change x ≫ f = y ≫ e₂.inv at hx
    refine ⟨x ≫ e₁.hom, ?_⟩
    rw [Category.assoc, c₁, ← Category.assoc, hx]
    simp
  · rintro ⟨x, rfl⟩
    simp [Category.assoc, hz']

/-- Hom exactness is preserved by an additive equivalence. -/
private theorem exact_of_equivalence (F : D ⥤ D) [F.IsEquivalence] [F.Additive]
    {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ W : D, Function.Exact ((preadditiveCoyoneda.obj (op W)).map f)
      ((preadditiveCoyoneda.obj (op W)).map g)) (W : D) :
    Function.Exact ((preadditiveCoyoneda.obj (op W)).map (F.map f))
      ((preadditiveCoyoneda.obj (op W)).map (F.map g)) := by
  have hz : f ≫ g = 0 := by
    have hx := (h X).apply_apply_eq_zero (𝟙 X)
    change (𝟙 X ≫ f) ≫ g = 0 at hx
    simpa only [Category.id_comp] using hx
  intro y
  change y ≫ F.map g = 0 ↔ ∃ x, x ≫ F.map f = y
  constructor
  · intro hy
    let e := F.objObjPreimageIso W
    let y' := F.preimage (e.hom ≫ y)
    have hy' : y' ≫ g = 0 := by
      apply F.map_injective
      simp [y', Functor.map_comp, Category.assoc, hy]
    obtain ⟨x, hx⟩ := (h (F.objPreimage W) y').1 hy'
    change x ≫ f = y' at hx
    refine ⟨e.inv ≫ F.map x, ?_⟩
    rw [Category.assoc, ← F.map_comp, hx]
    simp [y']
  · rintro ⟨x, rfl⟩
    simp [Category.assoc, ← F.map_comp, hz]

/-- Multiplying either arrow by a sign preserves Hom exactness. -/
private theorem exact_units_smul {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a b : ℤˣ) (h : ∀ W : D, Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map f)
      ((preadditiveCoyoneda.obj (op W)).map g)) (W : D) :
    Function.Exact ((preadditiveCoyoneda.obj (op W)).map (a • f))
      ((preadditiveCoyoneda.obj (op W)).map (b • g)) := by
  change ∀ y : W ⟶ Y, y ≫ (b • g) = 0 ↔ ∃ x : W ⟶ X, x ≫ (a • f) = y
  have h' (W : D) : ∀ y : W ⟶ Y, y ≫ g = 0 ↔ ∃ x : W ⟶ X, x ≫ f = y := h W
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    try simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, one_smul]
  · exact h' W
  · simpa only [Preadditive.comp_neg, neg_eq_zero] using h' W
  all_goals
    intro y
    constructor
    · intro hy
      have hy' : y ≫ g = 0 := by simpa only [Preadditive.comp_neg, neg_eq_zero] using hy
      obtain ⟨x, hx⟩ := (h' W y).1 hy'
      exact ⟨-x, by simpa only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg] using hx⟩
    · rintro ⟨x, rfl⟩
      have hx := (h' W _).2 ⟨x, rfl⟩
      simpa only [Preadditive.neg_comp, Preadditive.comp_neg, neg_eq_zero] using hx

/-- The three unshifted exact pairs suffice: equivalences preserve Hom exactness. -/
private theorem special_of_exact_pairs (T : Triangle D)
    (h₂ : ∀ W : D, Function.Exact ((preadditiveCoyoneda.obj (op W)).map T.mor₁)
      ((preadditiveCoyoneda.obj (op W)).map T.mor₂))
    (h₃ : ∀ W : D, Function.Exact ((preadditiveCoyoneda.obj (op W)).map T.mor₂)
      ((preadditiveCoyoneda.obj (op W)).map T.mor₃))
    (h₁ : ∀ W : D, Function.Exact ((preadditiveCoyoneda.obj (op W)).map T.mor₃)
      ((preadditiveCoyoneda.obj (op W)).map (T.mor₁⟦(1 : ℤ)⟧'))) : IsSpecial T := by
  constructor
  · intro n W
    exact exact_units_smul n.negOnePow n.negOnePow
      (exact_of_equivalence (CategoryTheory.shiftFunctor D n) h₂) W
  · intro n W
    exact exact_of_iso (Iso.refl _) (Iso.refl _) ((shiftFunctorComm D 1 n).app _)
      (by dsimp [Triangle.shiftFunctor]; simp) (by dsimp [Triangle.shiftFunctor]; simp) W
      (exact_units_smul n.negOnePow n.negOnePow
        (exact_of_equivalence (CategoryTheory.shiftFunctor D n) h₃))
  · intro n W
    exact exact_of_iso (Iso.refl _) ((shiftFunctorComm D 1 n).app _)
      ((shiftFunctorComm D 1 n).app _)
      (by dsimp [Triangle.shiftFunctor]; simp) (by
        dsimp [Triangle.shiftFunctor]
        simp only [Functor.map_units_smul]
        simpa only [Functor.comp_map, Linear.units_smul_comp, Linear.comp_units_smul] using
          congrArg (fun f => n.negOnePow • f)
            ((shiftFunctorComm D 1 n).hom.naturality T.mor₁).symm) W
      (exact_units_smul n.negOnePow n.negOnePow
        (exact_of_equivalence (CategoryTheory.shiftFunctor D n) h₁))

namespace IsSpecial

variable {T : Triangle D}

/-- The unshifted first covariant exact pair of a special triangle. -/
theorem exact₂_unshifted (hT : IsSpecial T) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map T.mor₁)
      ((preadditiveCoyoneda.obj (op W)).map T.mor₂) := by
  let e := (CategoryTheory.shiftFunctorZero (Triangle D) ℤ).app T
  exact exact_of_iso (Triangle.π₁.mapIso e) (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e)
    e.hom.comm₁.symm e.hom.comm₂.symm W (hT.exact₂ 0)

/-- The unshifted second covariant exact pair of a special triangle. -/
theorem exact₃_unshifted (hT : IsSpecial T) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map T.mor₂)
      ((preadditiveCoyoneda.obj (op W)).map T.mor₃) := by
  let e := (CategoryTheory.shiftFunctorZero (Triangle D) ℤ).app T
  exact exact_of_iso (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₁.mapIso e))
    e.hom.comm₂.symm e.hom.comm₃.symm W (hT.exact₃ 0)

/-- The unshifted third covariant exact pair of a special triangle. -/
theorem exact₁_unshifted (hT : IsSpecial T) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map T.mor₃)
      ((preadditiveCoyoneda.obj (op W)).map (T.mor₁⟦(1 : ℤ)⟧')) := by
  let e := (CategoryTheory.shiftFunctorZero (Triangle D) ℤ).app T
  exact exact_of_iso (Triangle.π₃.mapIso e) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₁.mapIso e)) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₂.mapIso e))
    e.hom.comm₃.symm (by
      change e.hom.hom₁⟦(1 : ℤ)⟧' ≫ _⟦(1 : ℤ)⟧' =
        _⟦(1 : ℤ)⟧' ≫ e.hom.hom₂⟦(1 : ℤ)⟧'
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun f => f⟦(1 : ℤ)⟧') e.hom.comm₁.symm) W (hT.exact₁ 0)

/-- Stacks 09WA: covariant Hom exactness at the second object, expressed as a
factorization through the first morphism. -/
@[stacks 09WA]
theorem coyoneda_exact₂ (hT : IsSpecial T) (n : ℤ) (W : D)
    {f : W ⟶ (T⟦n⟧ : Triangle D).obj₂}
    (hf : f ≫ (T⟦n⟧ : Triangle D).mor₂ = 0) :
    ∃ g : W ⟶ (T⟦n⟧ : Triangle D).obj₁,
      f = g ≫ (T⟦n⟧ : Triangle D).mor₁ := by
  obtain ⟨g, hg⟩ := (hT.exact₂ n W f).1 hf
  exact ⟨g, hg.symm⟩

/-- Stacks 09WA: covariant Hom exactness at the third object, expressed as a
factorization through the second morphism. -/
@[stacks 09WA]
theorem coyoneda_exact₃ (hT : IsSpecial T) (n : ℤ) (W : D)
    {f : W ⟶ (T⟦n⟧ : Triangle D).obj₃}
    (hf : f ≫ (T⟦n⟧ : Triangle D).mor₃ = 0) :
    ∃ g : W ⟶ (T⟦n⟧ : Triangle D).obj₂,
      f = g ≫ (T⟦n⟧ : Triangle D).mor₂ := by
  obtain ⟨g, hg⟩ := (hT.exact₃ n W f).1 hf
  exact ⟨g, hg.symm⟩

/-- Stacks 09WA: covariant Hom exactness at the shifted first object,
expressed as a factorization through the third morphism. -/
@[stacks 09WA]
theorem coyoneda_exact₁ (hT : IsSpecial T) (n : ℤ) (W : D)
    {f : W ⟶ (T⟦n⟧ : Triangle D).obj₁⟦(1 : ℤ)⟧}
    (hf : f ≫ (((T⟦n⟧ : Triangle D).mor₁)⟦(1 : ℤ)⟧') = 0) :
    ∃ g : W ⟶ (T⟦n⟧ : Triangle D).obj₃,
      f = g ≫ (T⟦n⟧ : Triangle D).mor₃ := by
  obtain ⟨g, hg⟩ := (hT.exact₁ n W f).1 hf
  exact ⟨g, hg.symm⟩

/-- The unshifted first covariant exactness factorization. -/
theorem coyoneda_exact₂_unshifted (hT : IsSpecial T) (W : D)
    {f : W ⟶ T.obj₂} (hf : f ≫ T.mor₂ = 0) :
    ∃ g : W ⟶ T.obj₁, f = g ≫ T.mor₁ := by
  obtain ⟨g, hg⟩ := (hT.exact₂_unshifted W f).1 hf
  exact ⟨g, hg.symm⟩

/-- The unshifted second covariant exactness factorization. -/
theorem coyoneda_exact₃_unshifted (hT : IsSpecial T) (W : D)
    {f : W ⟶ T.obj₃} (hf : f ≫ T.mor₃ = 0) :
    ∃ g : W ⟶ T.obj₂, f = g ≫ T.mor₂ := by
  obtain ⟨g, hg⟩ := (hT.exact₃_unshifted W f).1 hf
  exact ⟨g, hg.symm⟩

/-- The unshifted third covariant exactness factorization. -/
theorem coyoneda_exact₁_unshifted (hT : IsSpecial T) (W : D)
    {f : W ⟶ T.obj₁⟦(1 : ℤ)⟧} (hf : f ≫ (T.mor₁⟦(1 : ℤ)⟧') = 0) :
    ∃ g : W ⟶ T.obj₃, f = g ≫ T.mor₃ := by
  obtain ⟨g, hg⟩ := (hT.exact₁_unshifted W f).1 hf
  exact ⟨g, hg.symm⟩

/-- The first two morphisms of every shifted special triangle compose to zero. -/
theorem zero₁₂ (hT : IsSpecial T) (n : ℤ) :
    (T⟦n⟧ : Triangle D).mor₁ ≫ (T⟦n⟧ : Triangle D).mor₂ = 0 := by
  have h := (hT.exact₂ n (T⟦n⟧ : Triangle D).obj₁).apply_apply_eq_zero (𝟙 _)
  change (𝟙 _ ≫ _) ≫ _ = 0 at h
  simpa only [Category.id_comp] using h

/-- The second and third morphisms of every shifted special triangle compose to zero. -/
theorem zero₂₃ (hT : IsSpecial T) (n : ℤ) :
    (T⟦n⟧ : Triangle D).mor₂ ≫ (T⟦n⟧ : Triangle D).mor₃ = 0 := by
  have h := (hT.exact₃ n (T⟦n⟧ : Triangle D).obj₂).apply_apply_eq_zero (𝟙 _)
  change (𝟙 _ ≫ _) ≫ _ = 0 at h
  simpa only [Category.id_comp] using h

/-- The third and shifted first morphisms of every shifted special triangle
compose to zero. -/
theorem zero₃₁ (hT : IsSpecial T) (n : ℤ) :
    (T⟦n⟧ : Triangle D).mor₃ ≫ (((T⟦n⟧ : Triangle D).mor₁)⟦(1 : ℤ)⟧') = 0 := by
  have h := (hT.exact₁ n (T⟦n⟧ : Triangle D).obj₃).apply_apply_eq_zero (𝟙 _)
  change (𝟙 _ ≫ _) ≫ _ = 0 at h
  simpa only [Category.id_comp] using h

/-- The first two morphisms of a special triangle compose to zero. -/
theorem zero₁₂_unshifted (hT : IsSpecial T) : T.mor₁ ≫ T.mor₂ = 0 := by
  have h := (hT.exact₂_unshifted T.obj₁).apply_apply_eq_zero (𝟙 _)
  change (𝟙 _ ≫ _) ≫ _ = 0 at h
  simpa only [Category.id_comp] using h

/-- The second and third morphisms of a special triangle compose to zero. -/
theorem zero₂₃_unshifted (hT : IsSpecial T) : T.mor₂ ≫ T.mor₃ = 0 := by
  have h := (hT.exact₃_unshifted T.obj₂).apply_apply_eq_zero (𝟙 _)
  change (𝟙 _ ≫ _) ≫ _ = 0 at h
  simpa only [Category.id_comp] using h

/-- Specialness transports across an isomorphism of triangles. -/
@[stacks 09WA]
theorem ofIso {T' : Triangle D} (e : T ≅ T') (hT : IsSpecial T) :
    IsSpecial T' := by
  constructor
  · intro n W
    let e := (CategoryTheory.shiftFunctor (Triangle D) n).mapIso e
    exact exact_of_iso (Triangle.π₁.mapIso e) (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e)
      e.hom.comm₁.symm e.hom.comm₂.symm W (hT.exact₂ n)
  · intro n W
    let e := (CategoryTheory.shiftFunctor (Triangle D) n).mapIso e
    exact exact_of_iso (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₁.mapIso e))
      e.hom.comm₂.symm e.hom.comm₃.symm W (hT.exact₃ n)
  · intro n W
    let e := (CategoryTheory.shiftFunctor (Triangle D) n).mapIso e
    exact exact_of_iso (Triangle.π₃.mapIso e) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₁.mapIso e)) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₂.mapIso e))
      e.hom.comm₃.symm (by
      change e.hom.hom₁⟦(1 : ℤ)⟧' ≫ _⟦(1 : ℤ)⟧' =
        _⟦(1 : ℤ)⟧' ≫ e.hom.hom₂⟦(1 : ℤ)⟧'
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun f => f⟦(1 : ℤ)⟧') e.hom.comm₁.symm) W (hT.exact₁ n)

/-- Specialness is stable under an arbitrary triangle shift. -/
@[stacks 09WA]
theorem shift (hT : IsSpecial T) (n : ℤ) :
    IsSpecial (T⟦n⟧ : Triangle D) := by
  constructor
  · intro m W
    let e := (CategoryTheory.shiftFunctorAdd' (Triangle D) n m (n + m) rfl).app T
    exact exact_of_iso (Triangle.π₁.mapIso e) (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e)
      e.hom.comm₁.symm e.hom.comm₂.symm W (hT.exact₂ (n + m))
  · intro m W
    let e := (CategoryTheory.shiftFunctorAdd' (Triangle D) n m (n + m) rfl).app T
    exact exact_of_iso (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₁.mapIso e))
      e.hom.comm₂.symm e.hom.comm₃.symm W (hT.exact₃ (n + m))
  · intro m W
    let e := (CategoryTheory.shiftFunctorAdd' (Triangle D) n m (n + m) rfl).app T
    exact exact_of_iso (Triangle.π₃.mapIso e) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₁.mapIso e)) ((CategoryTheory.shiftFunctor D (1 : ℤ)).mapIso (Triangle.π₂.mapIso e))
      e.hom.comm₃.symm (by
      change e.hom.hom₁⟦(1 : ℤ)⟧' ≫ _⟦(1 : ℤ)⟧' =
        _⟦(1 : ℤ)⟧' ≫ e.hom.hom₂⟦(1 : ℤ)⟧'
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun f => f⟦(1 : ℤ)⟧') e.hom.comm₁.symm) W (hT.exact₁ (n + m))

/-- Triangle shifts preserve specialness through typeclass search. -/
instance instShift (n : ℤ) [IsSpecial T] :
    IsSpecial (T⟦n⟧ : Triangle D) := by
  exact shift (inferInstance : IsSpecial T) n

/-- Specialness is stable under rotation. -/
@[stacks 09WA]
theorem rotate (hT : IsSpecial T) : IsSpecial T.rotate := by
  apply special_of_exact_pairs
  · exact hT.exact₃_unshifted
  · simpa only [Triangle.rotate, Triangle.mk, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, one_smul] using exact_units_smul 1 (-1) hT.exact₁_unshifted
  · simpa only [Triangle.rotate, Triangle.mk, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, one_smul] using exact_units_smul (-1) 1
      (exact_of_equivalence (CategoryTheory.shiftFunctor D (1 : ℤ)) hT.exact₂_unshifted)

/-- Triangle rotation preserves specialness through typeclass search. -/
instance instRotate [IsSpecial T] : IsSpecial T.rotate := by
  exact rotate (inferInstance : IsSpecial T)

/-- Specialness is stable under inverse rotation. -/
@[stacks 09WA]
theorem invRotate (hT : IsSpecial T) : IsSpecial T.invRotate := by
  exact ofIso ((invRotateIsoRotateRotateShiftFunctorNegOne D).symm.app T)
    ((hT.rotate.rotate).shift (-1))

/-- Inverse triangle rotation preserves specialness through typeclass search. -/
instance instInvRotate [IsSpecial T] : IsSpecial T.invRotate := by
  exact invRotate (inferInstance : IsSpecial T)

end IsSpecial

/-- Remark 13.4.4 (2), Stacks 09WA: a triangle is co-special when its canonical
opposite-category triangle is special. This is the natural contravariant
Hom-exactness view. -/
@[stacks 09WA]
noncomputable abbrev IsCoSpecial (T : Triangle D) : Prop :=
  IsSpecial ((triangleOpEquivalence D).functor.obj (op T))

namespace IsCoSpecial

variable {T : Triangle D}

/-- Co-specialness transports across an isomorphism of triangles. -/
@[stacks 09WA]
theorem ofIso {T' : Triangle D} (e : T ≅ T') (hT : IsCoSpecial T) :
    IsCoSpecial T' := by
  exact IsSpecial.ofIso ((triangleOpEquivalence D).functor.mapIso e.op).symm hT

/-- Under the canonical opposite equivalence, rotation becomes inverse rotation. -/
private theorem rotate_iff (T : Triangle D) : IsCoSpecial T.rotate ↔ IsCoSpecial T := by
  let F := triangleOpEquivalence D
  let U := (F.functor.obj (op T)).invRotate
  let r : U.rotate ≅ F.functor.obj (op T) := (invRotCompRot).app _
  let a : (F.inverse.obj U.rotate).unop ≅ T :=
    (F.inverse.mapIso r).unop.symm ≪≫ (F.unitIso.app (op T)).unop
  let b : (F.inverse.obj U).unop ≅ T.rotate :=
    (rotateTriangleOpEquivalenceInverseObjRotateUnopIso U).symm ≪≫
      (CategoryTheory.Pretriangulated.rotate D).mapIso a
  let e : F.functor.obj (op T.rotate) ≅ U :=
    F.functor.mapIso b.op ≪≫ F.counitIso.app U
  constructor
  · intro h
    exact IsSpecial.ofIso r (IsSpecial.rotate (IsSpecial.ofIso e h))
  · intro h
    exact IsSpecial.ofIso e.symm (IsSpecial.invRotate h)

private theorem invRotate_aux (hT : IsCoSpecial T) : IsCoSpecial T.invRotate := by
  apply (rotate_iff T.invRotate).1
  exact ofIso ((invRotCompRot).app T).symm hT

/-- Co-specialness is stable under an arbitrary triangle shift. -/
@[stacks 09WA]
theorem shift (hT : IsCoSpecial T) (n : ℤ) :
    IsCoSpecial (T⟦n⟧ : Triangle D) := by
  induction n using Int.induction_on with
  | zero => exact ofIso ((CategoryTheory.shiftFunctorZero (Triangle D) ℤ).symm.app T) hT
  | succ n hn =>
    apply ofIso ((CategoryTheory.shiftFunctorAdd' (Triangle D) (n : ℤ) 1 (n + 1) rfl).app T).symm
    apply ofIso ((rotateRotateRotateIso D).app _)
    exact (rotate_iff _).2 ((rotate_iff _).2 ((rotate_iff _).2 hn))
  | pred n hn =>
    apply ofIso ((CategoryTheory.shiftFunctorAdd' (Triangle D) (-(n : ℤ)) (-1)
      (-n - 1) (by omega)).app T).symm
    apply ofIso ((invRotateInvRotateInvRotateIso D).app _)
    exact invRotate_aux (invRotate_aux (invRotate_aux hn))

/-- Triangle shifts preserve co-specialness through typeclass search. -/
instance instShift (n : ℤ) [IsCoSpecial T] :
    IsCoSpecial (T⟦n⟧ : Triangle D) := by
  exact shift (inferInstance : IsCoSpecial T) n

/-- Co-specialness is stable under rotation. -/
@[stacks 09WA]
theorem rotate (hT : IsCoSpecial T) : IsCoSpecial T.rotate := by
  exact (rotate_iff T).2 hT

/-- Triangle rotation preserves co-specialness through typeclass search. -/
instance instRotate [IsCoSpecial T] : IsCoSpecial T.rotate := by
  exact rotate (inferInstance : IsCoSpecial T)

/-- Co-specialness is stable under inverse rotation. -/
@[stacks 09WA]
theorem invRotate (hT : IsCoSpecial T) : IsCoSpecial T.invRotate := by
  exact invRotate_aux hT

/-- Inverse triangle rotation preserves co-specialness through typeclass search. -/
instance instInvRotate [IsCoSpecial T] : IsCoSpecial T.invRotate := by
  exact invRotate (inferInstance : IsCoSpecial T)

/-- The unshifted first contravariant exactness factorization. -/
theorem yoneda_exact₂_unshifted (hT : IsCoSpecial T) (W : D)
    {f : T.obj₂ ⟶ W} (hf : T.mor₁ ≫ f = 0) :
    ∃ g : T.obj₃ ⟶ W, f = T.mor₂ ≫ g := by
  obtain ⟨g, hg⟩ := IsSpecial.coyoneda_exact₂_unshifted hT (op W)
    (f := f.op) (by
      change f.op ≫ T.mor₁.op = 0
      simpa only [op_comp, op_zero] using congrArg Quiver.Hom.op hf)
  exact ⟨g.unop, Quiver.Hom.op_inj hg⟩

/-- The unshifted second contravariant exactness factorization. -/
theorem yoneda_exact₃_unshifted (hT : IsCoSpecial T) (W : D)
    {f : T.obj₃ ⟶ W} (hf : T.mor₂ ≫ f = 0) :
    ∃ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ W, f = T.mor₃ ≫ g := by
  exact hT.rotate.yoneda_exact₂_unshifted W hf

/-- The unshifted third contravariant exactness factorization. -/
theorem yoneda_exact₁_unshifted (hT : IsCoSpecial T) (W : D)
    {f : T.obj₁⟦(1 : ℤ)⟧ ⟶ W} (hf : T.mor₃ ≫ f = 0) :
    ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ W, f = (T.mor₁⟦(1 : ℤ)⟧') ≫ g := by
  obtain ⟨g, hg⟩ := hT.rotate.rotate.yoneda_exact₂_unshifted W hf
  exact ⟨-g, by simpa only [Triangle.rotate_mor₂, Triangle.rotate_mor₃, Preadditive.neg_comp,
    Preadditive.comp_neg] using hg⟩

/-- Stacks 09WA: contravariant Hom exactness at the second object. -/
@[stacks 09WA]
theorem yoneda_exact₂ (hT : IsCoSpecial T) (n : ℤ) (W : D)
    {f : (T⟦n⟧ : Triangle D).obj₂ ⟶ W}
    (hf : (T⟦n⟧ : Triangle D).mor₁ ≫ f = 0) :
    ∃ g : (T⟦n⟧ : Triangle D).obj₃ ⟶ W,
      f = (T⟦n⟧ : Triangle D).mor₂ ≫ g := by
  exact (hT.shift n).yoneda_exact₂_unshifted W hf

/-- Stacks 09WA: contravariant Hom exactness at the third object. -/
@[stacks 09WA]
theorem yoneda_exact₃ (hT : IsCoSpecial T) (n : ℤ) (W : D)
    {f : (T⟦n⟧ : Triangle D).obj₃ ⟶ W}
    (hf : (T⟦n⟧ : Triangle D).mor₂ ≫ f = 0) :
    ∃ g : (T⟦n⟧ : Triangle D).obj₁⟦(1 : ℤ)⟧ ⟶ W,
      f = (T⟦n⟧ : Triangle D).mor₃ ≫ g := by
  exact (hT.shift n).yoneda_exact₃_unshifted W hf

/-- Stacks 09WA: contravariant Hom exactness at the shifted first object. -/
@[stacks 09WA]
theorem yoneda_exact₁ (hT : IsCoSpecial T) (n : ℤ) (W : D)
    {f : (T⟦n⟧ : Triangle D).obj₁⟦(1 : ℤ)⟧ ⟶ W}
    (hf : (T⟦n⟧ : Triangle D).mor₃ ≫ f = 0) :
    ∃ g : (T⟦n⟧ : Triangle D).obj₂⟦(1 : ℤ)⟧ ⟶ W,
      f = (((T⟦n⟧ : Triangle D).mor₁)⟦(1 : ℤ)⟧') ≫ g := by
  exact (hT.shift n).yoneda_exact₁_unshifted W hf

/-- The first two morphisms of every shifted co-special triangle compose to zero. -/
theorem zero₁₂ (hT : IsCoSpecial T) (n : ℤ) :
    (T⟦n⟧ : Triangle D).mor₁ ≫ (T⟦n⟧ : Triangle D).mor₂ = 0 := by
  have h := (IsSpecial.zero₁₂_unshifted (hT.shift n))
  apply Quiver.Hom.op_inj
  exact h

/-- The second and third morphisms of every shifted co-special triangle compose to zero. -/
theorem zero₂₃ (hT : IsCoSpecial T) (n : ℤ) :
    (T⟦n⟧ : Triangle D).mor₂ ≫ (T⟦n⟧ : Triangle D).mor₃ = 0 := by
  have h := (IsSpecial.zero₁₂_unshifted ((hT.shift n).rotate))
  apply Quiver.Hom.op_inj
  exact h

/-- The third and shifted first morphisms of every shifted co-special triangle
compose to zero. -/
theorem zero₃₁ (hT : IsCoSpecial T) (n : ℤ) :
    (T⟦n⟧ : Triangle D).mor₃ ≫ (((T⟦n⟧ : Triangle D).mor₁)⟦(1 : ℤ)⟧') = 0 := by
  have h := (IsSpecial.zero₁₂_unshifted ((hT.shift n).rotate.rotate))
  have hz : (T⟦n⟧ : Triangle D).rotate.rotate.mor₁ ≫
      (T⟦n⟧ : Triangle D).rotate.rotate.mor₂ = 0 := Quiver.Hom.op_inj h
  simpa only [Triangle.rotate_mor₁, Triangle.rotate_mor₂, Triangle.rotate_mor₃,
    Preadditive.comp_neg, neg_eq_zero] using hz

end IsCoSpecial

section Distinguished

variable [HasZeroObject D] [Pretriangulated D]

/-- Remark 13.4.4 (9), Stacks 09WA: every distinguished triangle is special.
This is an explicit bridge theorem rather than a noncanonical instance carrying
a proof argument. -/
@[stacks 09WA]
theorem isSpecial_of_distinguished (T : Triangle D) (hT : T ∈ distTriang D) :
    IsSpecial T := by
  constructor
  · intro n W y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ ((Triangle.shift_distinguished_iff T n).2 hT) y hy
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, rfl⟩
      change (x ≫ _) ≫ _ = 0
      simp only [Category.assoc, comp_distTriang_mor_zero₁₂ _ ((Triangle.shift_distinguished_iff T n).2 hT), comp_zero]
  · intro n W y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ ((Triangle.shift_distinguished_iff T n).2 hT) y hy
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, rfl⟩
      change (x ≫ _) ≫ _ = 0
      simp only [Category.assoc, comp_distTriang_mor_zero₂₃ _ ((Triangle.shift_distinguished_iff T n).2 hT), comp_zero]
  · intro n W y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₁ _ ((Triangle.shift_distinguished_iff T n).2 hT) y hy
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, rfl⟩
      change (x ≫ _) ≫ _ = 0
      simp only [Category.assoc, comp_distTriang_mor_zero₃₁ _ ((Triangle.shift_distinguished_iff T n).2 hT), comp_zero]

/-- Remark 13.4.4 (10), Stacks 09WA: every distinguished triangle is
co-special. This is the opposite-category companion of
`isSpecial_of_distinguished`. -/
@[stacks 09WA]
theorem isCoSpecial_of_distinguished (T : Triangle D) (hT : T ∈ distTriang D) :
    IsCoSpecial T := by
  exact isSpecial_of_distinguished _ (op_distinguished T hT)

end Distinguished

/-- Remark 13.4.4 (3), Stacks 09WA: a morphism of special triangles whose outer
components are isomorphisms has an isomorphic middle component. -/
@[stacks 09WA]
theorem isIso₂_of_isIso₁₃_of_isSpecial {T T' : Triangle D} (φ : T ⟶ T')
    (hT : IsSpecial T) (hT' : IsSpecial T') (h₁ : IsIso φ.hom₁) (h₃ : IsIso φ.hom₃) :
    IsIso φ.hom₂ := by
  have : Mono φ.hom₂ := by
    rw [mono_iff_cancel_zero]
    intro A f hf
    obtain ⟨g, rfl⟩ := hT.coyoneda_exact₂_unshifted _
      (by rw [← cancel_mono φ.hom₃, assoc, φ.comm₂, reassoc_of% hf, zero_comp, zero_comp])
    rw [assoc] at hf
    obtain ⟨h, hh⟩ := (hT'.invRotate).coyoneda_exact₂_unshifted A
      (f := g ≫ φ.hom₁) (by dsimp; rw [assoc, ← φ.comm₁, hf])
    obtain ⟨k, rfl⟩ : ∃ (k : A ⟶ T.invRotate.obj₁), k ≫ T.invRotate.mor₁ = g := by
      refine ⟨h ≫ inv (φ.hom₃⟦(-1 : ℤ)⟧'), ?_⟩
      have eq := ((CategoryTheory.Pretriangulated.invRotate D).map φ).comm₁
      change T.invRotate.mor₁ ≫ φ.hom₁ =
        φ.hom₃⟦(-1 : ℤ)⟧' ≫ T'.invRotate.mor₁ at eq
      rw [← cancel_mono φ.hom₁, assoc, assoc, eq, IsIso.inv_hom_id_assoc, hh]
    erw [assoc, hT.invRotate.zero₁₂_unshifted, comp_zero]
  refine isIso_of_yoneda_map_bijective _ (fun A => ⟨?_, ?_⟩)
  · intro f₁ f₂ h
    simpa only [← cancel_mono φ.hom₂] using h
  · intro y₂
    obtain ⟨x₃, hx₃⟩ : ∃ (x₃ : A ⟶ T.obj₃), x₃ ≫ φ.hom₃ = y₂ ≫ T'.mor₂ :=
      ⟨y₂ ≫ T'.mor₂ ≫ inv φ.hom₃, by simp⟩
    obtain ⟨x₂, hx₂⟩ := hT.coyoneda_exact₃_unshifted A (f := x₃)
      (by rw [← cancel_mono (φ.hom₁⟦(1 : ℤ)⟧'), assoc, zero_comp, φ.comm₃, reassoc_of% hx₃,
        hT'.zero₂₃_unshifted, comp_zero])
    obtain ⟨y₁, hy₁⟩ := hT'.coyoneda_exact₂_unshifted A (f := y₂ - x₂ ≫ φ.hom₂)
      (by rw [sub_comp, assoc, ← φ.comm₂, ← reassoc_of% hx₂, hx₃, sub_self])
    obtain ⟨x₁, hx₁⟩ : ∃ (x₁ : A ⟶ T.obj₁), x₁ ≫ φ.hom₁ = y₁ := ⟨y₁ ≫ inv φ.hom₁, by simp⟩
    refine ⟨x₂ + x₁ ≫ T.mor₁, ?_⟩
    dsimp
    rw [add_comp, assoc, φ.comm₁, reassoc_of% hx₁, ← hy₁, add_sub_cancel]

/-- Remark 13.4.4 (4), Stacks 09WA: a morphism of special triangles whose first
two components are isomorphisms has an isomorphic third component. -/
@[stacks 09WA]
theorem isIso₃_of_isIso₁₂_of_isSpecial {T T' : Triangle D} (φ : T ⟶ T')
    (hT : IsSpecial T) (hT' : IsSpecial T') (h₁ : IsIso φ.hom₁) (h₂ : IsIso φ.hom₂) :
    IsIso φ.hom₃ := by
  letI := h₁
  exact isIso₂_of_isIso₁₃_of_isSpecial ((CategoryTheory.Pretriangulated.rotate D).map φ)
    hT.rotate hT'.rotate h₂ (by
      change IsIso (φ.hom₁⟦(1 : ℤ)⟧')
      infer_instance)

/-- Remark 13.4.4 (5), Stacks 09WA: a morphism of special triangles whose last
two components are isomorphisms has an isomorphic first component. -/
@[stacks 09WA]
theorem isIso₁_of_isIso₂₃_of_isSpecial {T T' : Triangle D} (φ : T ⟶ T')
    (hT : IsSpecial T) (hT' : IsSpecial T') (h₂ : IsIso φ.hom₂) (h₃ : IsIso φ.hom₃) :
    IsIso φ.hom₁ := by
  letI := h₃
  exact isIso₂_of_isIso₁₃_of_isSpecial ((CategoryTheory.Pretriangulated.invRotate D).map φ)
    hT.invRotate hT'.invRotate (by
      change IsIso (φ.hom₃⟦(-1 : ℤ)⟧')
      infer_instance) h₂

/-- Remark 13.4.4 (6), Stacks 09WA: a morphism of co-special triangles whose
outer components are isomorphisms has an isomorphic middle component. -/
@[stacks 09WA]
theorem isIso₂_of_isIso₁₃_of_isCoSpecial {T T' : Triangle D} (φ : T ⟶ T')
    (hT : IsCoSpecial T) (hT' : IsCoSpecial T') (h₁ : IsIso φ.hom₁) (h₃ : IsIso φ.hom₃) :
    IsIso φ.hom₂ := by
  letI := h₃
  letI := h₁
  have h := isIso₂_of_isIso₁₃_of_isSpecial
    ((triangleOpEquivalence D).functor.map φ.op) hT' hT
    (by change IsIso φ.hom₃.op; infer_instance)
    (by change IsIso φ.hom₁.op; infer_instance)
  letI : IsIso φ.hom₂.op := h
  exact isIso_of_op _

/-- Remark 13.4.4 (7), Stacks 09WA: a morphism of co-special triangles whose
first two components are isomorphisms has an isomorphic third component. -/
@[stacks 09WA]
theorem isIso₃_of_isIso₁₂_of_isCoSpecial {T T' : Triangle D} (φ : T ⟶ T')
    (hT : IsCoSpecial T) (hT' : IsCoSpecial T') (h₁ : IsIso φ.hom₁) (h₂ : IsIso φ.hom₂) :
    IsIso φ.hom₃ := by
  letI := h₂
  letI := h₁
  have h := isIso₁_of_isIso₂₃_of_isSpecial
    ((triangleOpEquivalence D).functor.map φ.op) hT' hT
    (by change IsIso φ.hom₂.op; infer_instance)
    (by change IsIso φ.hom₁.op; infer_instance)
  letI : IsIso φ.hom₃.op := h
  exact isIso_of_op _

/-- Remark 13.4.4 (8), Stacks 09WA: a morphism of co-special triangles whose
last two components are isomorphisms has an isomorphic first component. -/
@[stacks 09WA]
theorem isIso₁_of_isIso₂₃_of_isCoSpecial {T T' : Triangle D} (φ : T ⟶ T')
    (hT : IsCoSpecial T) (hT' : IsCoSpecial T') (h₂ : IsIso φ.hom₂) (h₃ : IsIso φ.hom₃) :
    IsIso φ.hom₁ := by
  letI := h₃
  letI := h₂
  have h := isIso₃_of_isIso₁₂_of_isSpecial
    ((triangleOpEquivalence D).functor.map φ.op) hT' hT
    (by change IsIso φ.hom₃.op; infer_instance)
    (by change IsIso φ.hom₂.op; infer_instance)
  letI : IsIso φ.hom₁.op := h
  exact isIso_of_op _

end CategoryTheory.Pretriangulated.Triangle
