module

public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Functor

/-!
# Truncation of Eilenberg-MacLane simplicial objects

This file compares the canonical Dold-Kan model `K(B, k)` with the truncated simplicial object
concentrated in degree `k`, both objectwise and functorially in `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe v u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.truncation

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

/-- The component embedding a concentrated truncated object into the truncation of its explicit
Eilenberg-MacLane object. -/
@[stacks 0191 "Eilenberg-MacLane truncation comparison component"]
noncomputable def homApp (B : A) (k : ℕ)
    (X : (SimplexCategory.Truncated k)ᵒᵖ) :
    (Truncated.concentrated B k).obj X ⟶
      ((SimplicialObject.truncation k).obj (eilenbergMacLane B k)).obj X :=
  if hX : X.unop.1.len = k then
    eqToHom (if_pos hX) ≫
      (singleObjXIsoOfEq (ComplexShape.down ℕ) k B X.unop.1.len hX).inv ≫
      ((AlgebraicTopology.DoldKan.Γ₀.splitting
        ((single A (ComplexShape.down ℕ) k).obj B)).cofan
          (Opposite.op X.unop.1)).inj
        (SimplicialObject.Splitting.IndexSet.id (Opposite.op X.unop.1))
  else 0

/-- Below the distinguished degree all summands of the Dold-Kan model vanish. -/
private theorem isZero_obj_of_lt (B : A) (k : ℕ) (Δ : SimplexCategoryᵒᵖ)
    (hΔ : Δ.unop.len < k) : IsZero ((eilenbergMacLane B k).obj Δ) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply (AlgebraicTopology.DoldKan.Γ₀.splitting
    ((single A (ComplexShape.down ℕ) k).obj B)).hom_ext'
  intro a
  exact (isZero_single_obj_X (ComplexShape.down ℕ) k B a.1.unop.len
    (ne_of_lt (lt_of_le_of_lt (SimplexCategory.len_le_of_epi a.e) hΔ))).eq_of_src _ _

/-- The concentrated object vanishes away from its top degree. -/
private theorem isZero_concentrated_obj (B : A) (k : ℕ)
    (X : (SimplexCategory.Truncated k)ᵒᵖ) (hX : X.unop.1.len ≠ k) :
    IsZero ((Truncated.concentrated B k).obj X) := by
  change IsZero (if X.unop.1.len = k then B else ⊥_ A)
  rw [if_neg hX]
  exact initialIsInitial.isZero

/-- The component projecting the truncation of an Eilenberg-MacLane object onto its unique
top-degree identity summand. -/
@[stacks 0191 "Eilenberg-MacLane truncation comparison inverse component"]
noncomputable def invApp (B : A) (k : ℕ)
    (X : (SimplexCategory.Truncated k)ᵒᵖ) :
    ((SimplicialObject.truncation k).obj (eilenbergMacLane B k)).obj X ⟶
      (Truncated.concentrated B k).obj X :=
  if hX : X.unop.1.len = k then
    (AlgebraicTopology.DoldKan.Γ₀.splitting
      ((single A (ComplexShape.down ℕ) k).obj B)).πSummand
        (SimplicialObject.Splitting.IndexSet.id (Opposite.op X.unop.1)) ≫
      (singleObjXIsoOfEq (ComplexShape.down ℕ) k B X.unop.1.len hX).hom ≫
        eqToHom (if_pos hX).symm
  else 0

/-- The explicit inclusion and projection cancel on the concentrated component. -/
private theorem homApp_invApp (B : A) (k : ℕ)
    (X : (SimplexCategory.Truncated k)ᵒᵖ) :
    homApp B k X ≫ invApp B k X = 𝟙 _ := by
  classical
  by_cases hX : X.unop.1.len = k
  · simp only [homApp, invApp, dif_pos hX, Category.assoc,
      Splitting.cofan_inj_πSummand_eq_id_assoc,
      Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]
  · exact (isZero_concentrated_obj B k X hX).eq_of_src _ _

/-- In the truncated range the identity summand accounts for every nonzero summand. -/
private theorem invApp_homApp (B : A) (k : ℕ)
    (X : (SimplexCategory.Truncated k)ᵒᵖ) :
    invApp B k X ≫ homApp B k X = 𝟙 _ := by
  classical
  by_cases hX : X.unop.1.len = k
  · apply (AlgebraicTopology.DoldKan.Γ₀.splitting
      ((single A (ComplexShape.down ℕ) k).obj B)).hom_ext'
    intro a
    by_cases ha : a = Splitting.IndexSet.id (Opposite.op X.unop.1)
    · subst a
      simp only [homApp, invApp, dif_pos hX, Category.assoc,
        Splitting.cofan_inj_πSummand_eq_id_assoc, Category.id_comp,
        eqToHom_trans_assoc, eqToHom_refl, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    · apply (isZero_single_obj_X (ComplexShape.down ℕ) k B a.1.unop.len _).eq_of_src
      intro h
      exact ha ((Splitting.IndexSet.eqId_iff_len_eq a).2 (h.trans hX.symm))
  · exact (isZero_obj_of_lt B k (Opposite.op X.unop.1)
      (by change X.unop.1.len < k; have := X.unop.2; omega)).eq_of_src _ _

/-- The truncation comparison components are natural in truncated simplex operators. -/
@[stacks 0191 "Eilenberg-MacLane truncation comparison naturality"]
theorem homApp.naturality (B : A) (k : ℕ)
    {X Y : (SimplexCategory.Truncated k)ᵒᵖ} (f : X ⟶ Y) :
    (Truncated.concentrated B k).map f ≫ homApp B k Y =
      homApp B k X ≫
        ((SimplicialObject.truncation k).obj (eilenbergMacLane B k)).map f := by
  classical
  by_cases hX : X.unop.1.len = k
  · by_cases hY : Y.unop.1.len = k
    · obtain rfl : X = Opposite.op (Truncated.concentrated.top k) := by
        apply Opposite.unop_injective
        apply ObjectProperty.FullSubcategory.ext
        exact SimplexCategory.ext hX
      obtain rfl : Y = Opposite.op (Truncated.concentrated.top k) := by
        apply Opposite.unop_injective
        apply ObjectProperty.FullSubcategory.ext
        exact SimplexCategory.ext hY
      by_cases hf : f.unop.hom = 𝟙 ⦋k⦌
      · have hf' : f = 𝟙 _ := by
          apply Quiver.Hom.unop_inj
          exact ObjectProperty.hom_ext _ hf
        subst f
        rw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      · have hIm : ⦋k⦌ ≠ image f.unop.hom := by
          intro h
          haveI : IsIso (image.ι f.unop.hom) :=
            (SimplexCategory.isIso_iff_of_mono _).2 (congrArg SimplexCategory.len h).symm
          haveI : Epi f.unop.hom := by
            rw [← image.fac f.unop.hom]
            infer_instance
          exact hf (SimplexCategory.eq_id_of_epi _)
        change Truncated.concentrated.raw.map B k f ≫ homApp B k _ =
          homApp B k _ ≫ (AlgebraicTopology.DoldKan.Γ₀.obj
            ((single A (ComplexShape.down ℕ) k).obj B)).map f.unop.hom.op
        simp only [Truncated.concentrated.raw.map,
          Truncated.concentrated.raw.topEndomorphism, eqToHom_refl,
          Category.id_comp, Category.comp_id, dite_true, if_neg hf,
          homApp, Category.assoc, zero_comp]
        rw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand']
        dsimp only [Splitting.IndexSet.id, Splitting.IndexSet.e, Quiver.Hom.unop_op]
        unfold AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono
        split_ifs with h hδ
        · exact (hIm (by simpa only [Category.comp_id] using h)).elim
        · simp only [single_obj_d, zero_comp, comp_zero]
        · simp only [zero_comp, comp_zero]
    · exact (isZero_obj_of_lt B k (Opposite.op Y.unop.1)
        (by change Y.unop.1.len < k; have := Y.unop.2; omega)).eq_of_tgt _ _
  · exact (isZero_concentrated_obj B k X hX).eq_of_src _ _

/-- The inverse truncation comparison components are natural in truncated simplex operators. -/
@[stacks 0191 "Eilenberg-MacLane truncation inverse naturality"]
theorem invApp.naturality (B : A) (k : ℕ)
    {X Y : (SimplexCategory.Truncated k)ᵒᵖ} (f : X ⟶ Y) :
    ((SimplicialObject.truncation k).obj (eilenbergMacLane B k)).map f ≫ invApp B k Y =
      invApp B k X ≫ (Truncated.concentrated B k).map f := by
  calc
    _ = (invApp B k X ≫ homApp B k X) ≫
        ((SimplicialObject.truncation k).obj (eilenbergMacLane B k)).map f ≫
          invApp B k Y := by rw [invApp_homApp, Category.id_comp]
    _ = invApp B k X ≫ ((Truncated.concentrated B k).map f ≫ homApp B k Y) ≫
        invApp B k Y := by
          rw [Category.assoc, homApp.naturality]
          simp only [Category.assoc]
    _ = _ := by simp only [Category.assoc, homApp_invApp, Category.comp_id]

/-- The natural transformation from the concentrated object to the truncated
Eilenberg-MacLane object. -/
@[stacks 0191 "Eilenberg-MacLane truncation comparison"]
noncomputable def hom (B : A) (k : ℕ) :
    Truncated.concentrated B k ⟶
      (SimplicialObject.truncation k).obj (eilenbergMacLane B k) where
  app := homApp B k
  naturality _ _ f := homApp.naturality B k f

/-- The natural transformation projecting a truncated Eilenberg-MacLane object onto the
concentrated object. -/
@[stacks 0191 "Eilenberg-MacLane truncation inverse"]
noncomputable def inv (B : A) (k : ℕ) :
    (SimplicialObject.truncation k).obj (eilenbergMacLane B k) ⟶
      Truncated.concentrated B k where
  app := invApp B k
  naturality _ _ f := invApp.naturality B k f

/-- The component of the truncation comparison is `homApp`. -/
@[simp, stacks 0191 "Eilenberg-MacLane truncation comparison component formula"]
theorem hom_app (B : A) (k : ℕ) (X : (SimplexCategory.Truncated k)ᵒᵖ) :
    (hom B k).app X = homApp B k X := rfl

/-- The component of the inverse truncation comparison is `invApp`. -/
@[simp, stacks 0191 "Eilenberg-MacLane truncation inverse component formula"]
theorem inv_app (B : A) (k : ℕ) (X : (SimplexCategory.Truncated k)ᵒᵖ) :
    (inv B k).app X = invApp B k X := rfl

/-- The truncation comparison followed by its projection is the identity. -/
@[simp, stacks 0191 "Eilenberg-MacLane truncation forward inverse law"]
theorem hom_comp_inv (B : A) (k : ℕ) : hom B k ≫ inv B k = 𝟙 _ := by
  ext X
  exact homApp_invApp B k X

/-- The projection followed by the truncation comparison is the identity. -/
@[simp, stacks 0191 "Eilenberg-MacLane truncation inverse forward law"]
theorem inv_comp_hom (B : A) (k : ℕ) : inv B k ≫ hom B k = 𝟙 _ := by
  ext X
  exact invApp_homApp B k X

/-- The explicit objectwise comparison between a concentrated truncated object and the
truncation of its Eilenberg-MacLane object. -/
@[stacks 0191 "truncation of an Eilenberg-MacLane object"]
noncomputable def objIso (B : A) (k : ℕ) :
    Truncated.concentrated B k ≅
      (SimplicialObject.truncation k).obj (eilenbergMacLane B k) where
  hom := hom B k
  inv := inv B k
  hom_inv_id := hom_comp_inv B k
  inv_hom_id := inv_comp_hom B k

/-- The forward map of `objIso` is the explicit truncation comparison. -/
@[simp, stacks 0191 "Eilenberg-MacLane truncation isomorphism forward map"]
theorem objIso.hom (B : A) (k : ℕ) : (objIso B k).hom = hom B k := rfl

/-- The inverse map of `objIso` is the explicit truncation projection. -/
@[simp, stacks 0191 "Eilenberg-MacLane truncation isomorphism inverse map"]
theorem objIso.inv (B : A) (k : ℕ) : (objIso B k).inv = inv B k := rfl

/-- The objectwise truncation comparisons are natural in the coefficient object. -/
@[stacks 0191 "naturality of the Eilenberg-MacLane truncation isomorphism"]
theorem objIso.hom_naturality (k : ℕ) {B D : A} (f : B ⟶ D) :
    Truncated.concentrated.map k f ≫ (objIso D k).hom =
      (objIso B k).hom ≫
        (eilenbergMacLane.functor k ⋙ SimplicialObject.truncation k).map f := by
  classical
  ext X
  change (Truncated.concentrated.map k f).app X ≫ homApp D k X =
    homApp B k X ≫ (AlgebraicTopology.DoldKan.Γ₀.map
      ((single A (ComplexShape.down ℕ) k).map f)).app (Opposite.op X.unop.1)
  by_cases hX : X.unop.1.len = k
  · obtain rfl : X = Opposite.op (Truncated.concentrated.top k) := by
      apply Opposite.unop_injective
      apply ObjectProperty.FullSubcategory.ext
      exact SimplexCategory.ext hX
    simp only [Truncated.concentrated.map, Truncated.concentrated.mapApp,
      homApp, dite_true, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, AlgebraicTopology.DoldKan.Γ₀.map_app, Splitting.ι_desc,
      Splitting.IndexSet.id_fst, Opposite.unop_op, single_map_f_self,
      singleObjXSelf, Iso.inv_hom_id_assoc]
  · exact (isZero_concentrated_obj B k X hX).eq_of_src _ _

/-- The inverse objectwise truncation comparisons are natural in the coefficient object. -/
@[stacks 0191 "inverse naturality of the Eilenberg-MacLane truncation isomorphism"]
theorem objIso.inv_naturality (k : ℕ) {B D : A} (f : B ⟶ D) :
    (eilenbergMacLane.functor k ⋙ SimplicialObject.truncation k).map f ≫
        (objIso D k).inv =
      (objIso B k).inv ≫ Truncated.concentrated.map k f := by
  rw [← cancel_mono (objIso D k).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [objIso.hom_naturality, Iso.inv_hom_id_assoc]

/-- Concentrated truncated objects are naturally isomorphic to truncations of the
Eilenberg-MacLane functor. -/
@[stacks 0191 "functorial Eilenberg-MacLane truncation comparison"]
noncomputable def iso (k : ℕ) :
    Truncated.concentrated.functor (A := A) k ≅
      eilenbergMacLane.functor k ⋙ SimplicialObject.truncation k :=
  NatIso.ofComponents (fun B ↦ objIso B k) (fun f ↦ objIso.hom_naturality k f)

/-- The component of the functorial truncation comparison is the explicit objectwise
isomorphism. -/
@[simp, stacks 0191 "functorial Eilenberg-MacLane truncation component formula"]
theorem iso_app (k : ℕ) (B : A) :
    (iso (A := A) k).app B = objIso B k := rfl

end CategoryTheory.SimplicialObject.eilenbergMacLane.truncation

namespace CategoryTheory.SimplicialObject.eilenbergMacLane

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

/-- The ambient degree-`k` term of the canonical Eilenberg--MacLane object is canonically `B`.
This coefficient-level comparison is separated from normalized-complex conventions so it can be
reused by both the `d₀` and source-signed lower-face APIs. -/
@[stacks 0191 "Eilenberg-MacLane top degree comparison"]
noncomputable def degreeIso (B : A) (k : ℕ) :
    (eilenbergMacLane B k).obj
        (Opposite.op ⦋k⦌) ≅ B where
  hom :=
    (truncation.objIso B k).inv.app
        (Opposite.op (Truncated.concentrated.top k)) ≫
      (Truncated.concentrated.topIso B k).inv
  inv :=
    (Truncated.concentrated.topIso B k).hom ≫
      (truncation.objIso B k).hom.app
        (Opposite.op (Truncated.concentrated.top k))
  hom_inv_id := by
    dsimp only [Truncated.concentrated.topIso, Truncated.concentrated.topHom,
      Truncated.concentrated.topInv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_app]
    rfl
  inv_hom_id := by
    dsimp only [Truncated.concentrated.topIso, Truncated.concentrated.topHom,
      Truncated.concentrated.topInv]
    rw [Category.assoc, Iso.hom_inv_id_app_assoc, eqToHom_trans, eqToHom_refl]

/-- The ambient top-degree comparison is natural in the coefficient object. -/
@[stacks 0191 "naturality of Eilenberg-MacLane top degree comparison"]
theorem degreeIso.hom_naturality (k : ℕ) {B D : A} (f : B ⟶ D) :
    ((eilenbergMacLane.functor k).map f).app (Opposite.op ⦋k⦌) ≫ (degreeIso D k).hom =
      (degreeIso B k).hom ≫ f := by
  have h := congrArg
    (fun t => t.app (Opposite.op (Truncated.concentrated.top k)))
    (truncation.objIso.inv_naturality k f)
  change ((eilenbergMacLane.functor k).map f).app (Opposite.op ⦋k⦌) ≫
      (truncation.objIso D k).inv.app (Opposite.op (Truncated.concentrated.top k)) =
    (truncation.objIso B k).inv.app (Opposite.op (Truncated.concentrated.top k)) ≫
      (Truncated.concentrated.map k f).app (Opposite.op (Truncated.concentrated.top k)) at h
  dsimp only [degreeIso]
  rw [← Category.assoc, h]
  simp only [Category.assoc]
  congr 1
  simp only [Truncated.concentrated.map, Truncated.concentrated.mapApp,
    Truncated.concentrated.topIso, Truncated.concentrated.topInv,
    dif_pos rfl, dite_true, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The inverse ambient top-degree comparison is natural in the coefficient object. -/
@[stacks 0191 "inverse naturality of Eilenberg-MacLane top degree comparison"]
theorem degreeIso.inv_naturality (k : ℕ) {B D : A} (f : B ⟶ D) :
    f ≫ (degreeIso D k).inv =
      (degreeIso B k).inv ≫
        ((eilenbergMacLane.functor k).map f).app (Opposite.op ⦋k⦌) := by
  rw [← cancel_mono (degreeIso D k).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [degreeIso.hom_naturality, Iso.inv_hom_id_assoc]

end CategoryTheory.SimplicialObject.eilenbergMacLane
