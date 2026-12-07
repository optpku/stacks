module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Truncation
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteConnected
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Skeleton.Skeletal
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension.Skeleton

/-!
@stack 0191

# Skeleton model of Eilenberg-MacLane simplicial objects

The left Kan extension of a truncated object concentrated in degree `k` is canonically the
Eilenberg-MacLane object `K(B, k)`. The objectwise comparison requires only the chosen pointwise
skeleton of that concentrated object. Uniform skeleton existence enters only when these
comparisons are assembled naturally in the coefficient object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe v u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.skeleton

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

variable (k : ℕ)

section Objectwise

variable (B : A)
variable [SimplicialObject.Truncated.HasPointwiseSkeleton
  (Truncated.concentrated B k)]

/-- The explicit inverse component from the Dold-Kan coproduct model to the skeleton extension.
Only summands landing in degree `k` contribute. -/
@[stacks 0191 "Eilenberg-MacLane skeleton inverse component"]
noncomputable def invApp (Δ : SimplexCategoryᵒᵖ) :
    (eilenbergMacLane B k).obj Δ ⟶
      (Truncated.concentrated B k).skeleton.obj Δ :=
  (AlgebraicTopology.DoldKan.Γ₀.splitting
    ((single A (ComplexShape.down ℕ) k).obj B)).desc Δ fun a ↦
      if hA : a.1.unop.len = k then
        (singleObjXIsoOfEq (ComplexShape.down ℕ) k B a.1.unop.len hA).hom ≫
          eqToHom (if_pos hA).symm ≫
          ((SimplexCategory.Truncated.inclusion k).op.leftKanExtensionUnit
            (Truncated.concentrated B k)).app
              (Opposite.op ⟨a.1.unop, hA.le⟩) ≫
          (Truncated.concentrated B k).skeleton.map a.e.op
      else 0

/-- The forward skeleton comparison in a fixed simplicial degree, obtained from the universal
descent of the truncation comparison. -/
@[stacks 0191 "Eilenberg-MacLane skeleton forward component"]
noncomputable def homApp (Δ : SimplexCategoryᵒᵖ) :
    (Truncated.concentrated B k).skeleton.obj Δ ⟶
      (eilenbergMacLane B k).obj Δ :=
  (Truncated.skeleton.desc (Truncated.concentrated B k)
    (eilenbergMacLane B k) (eilenbergMacLane.truncation.objIso B k).hom).app Δ

/-- The forward skeleton comparison components are natural in simplex operators. -/
@[stacks 0191 "Eilenberg-MacLane skeleton forward naturality"]
theorem homApp.naturality {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    (Truncated.concentrated B k).skeleton.map f ≫ homApp k B Δ' =
      homApp k B Δ ≫ (eilenbergMacLane B k).map f := by
  exact (Truncated.skeleton.desc (Truncated.concentrated B k)
    (eilenbergMacLane B k) (eilenbergMacLane.truncation.objIso B k).hom).naturality f

/-- The skeleton comparison from the left Kan extension to the Eilenberg-MacLane object. -/
@[stacks 0191 "Eilenberg-MacLane skeleton comparison"]
noncomputable def hom :
    (Truncated.concentrated B k).skeleton ⟶ eilenbergMacLane B k :=
  Truncated.skeleton.desc (Truncated.concentrated B k)
    (eilenbergMacLane B k) (eilenbergMacLane.truncation.objIso B k).hom

/-- Restricting the forward skeleton comparison along the skeleton unit recovers the
truncation comparison. -/
@[reassoc (attr := simp), stacks 0191 "Eilenberg-MacLane skeleton unit forward formula"]
theorem unit_hom :
    Truncated.skeleton.unit (Truncated.concentrated B k) ≫
        (SimplexCategory.Truncated.inclusion k).op.whiskerLeft (hom k B) =
      (eilenbergMacLane.truncation.objIso B k).hom := by
  exact Truncated.skeleton.unit_desc (Truncated.concentrated B k)
    (eilenbergMacLane B k) (eilenbergMacLane.truncation.objIso B k).hom

/-- The component of the forward skeleton comparison is `homApp`. -/
@[simp, stacks 0191 "Eilenberg-MacLane skeleton forward component formula"]
theorem hom_app (Δ : SimplexCategoryᵒᵖ) :
    (hom k B).app Δ = homApp k B Δ := rfl

/-- The inverse skeleton comparison components are natural in simplex operators. -/
@[stacks 0191 "Eilenberg-MacLane skeleton inverse naturality"]
theorem invApp.naturality {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    (eilenbergMacLane B k).map f ≫ invApp k B Δ' =
      invApp k B Δ ≫
        (Truncated.concentrated B k).skeleton.map f := by
  classical
  apply (AlgebraicTopology.DoldKan.Γ₀.splitting
    ((single A (ComplexShape.down ℕ) k).obj B)).hom_ext'
  intro a
  by_cases ha : a.1.unop.len = k
  · obtain ⟨⟨⟨n⟩⟩, e, he⟩ := a
    change n = k at ha
    subst n
    letI := he
    by_cases hf : Epi (f.unop ≫ e)
    · letI := hf
      erw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand_assoc
        ((single A (ComplexShape.down ℕ) k).obj B) (Splitting.IndexSet.mk e) f
        (i := 𝟙 ⦋k⦌) (e := f.unop ≫ e) (by
          simp only [Splitting.IndexSet.mk, Splitting.IndexSet.e, Category.comp_id]),
        AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id, Category.id_comp]
      dsimp only [invApp]
      erw [Splitting.ι_desc, Splitting.ι_desc_assoc]
      simp only [Splitting.IndexSet.mk, Opposite.unop_op, dif_pos rfl, dite_true,
        Splitting.IndexSet.e, Category.assoc, op_comp, Functor.map_comp,
        Quiver.Hom.op_unop]
    · erw [AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand'_assoc
        ((single A (ComplexShape.down ℕ) k).obj B) (Splitting.IndexSet.mk e) f]
      have hi : ⦋k⦌ ≠ image (f.unop ≫ e) := by
        intro h
        haveI : IsIso (image.ι (f.unop ≫ e)) :=
          (SimplexCategory.isIso_iff_of_mono _).2 (congrArg SimplexCategory.len h).symm
        haveI : Epi (f.unop ≫ e) := by
          rw [← image.fac (f.unop ≫ e)]
          infer_instance
        exact hf inferInstance
      have hz : AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono
          ((single A (ComplexShape.down ℕ) k).obj B) (image.ι (f.unop ≫ e)) = 0 := by
        unfold AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono
        split_ifs with h hδ
        · exact (hi h).elim
        · simp only [single_obj_d]
        · rfl
      dsimp only [Splitting.IndexSet.mk, Splitting.IndexSet.e]
      rw [hz, zero_comp, zero_comp]
      dsimp only [invApp]
      erw [Splitting.ι_desc_assoc]
      rw [dif_pos rfl]
      have hzero := Truncated.concentrated.skeleton.map_ι_of_not_epi B f.unop
        ⟨e, he⟩ hf
      rw [Truncated.concentrated.skeleton.ι.eq_unit_map] at hzero
      simpa only [Category.assoc, comp_zero, Truncated.concentrated.topHom,
        Truncated.concentrated.top, SimplexCategory.EpiHom.hom,
        Splitting.IndexSet.e, Quiver.Hom.op_unop] using congrArg
        (fun t => (singleObjXIsoOfEq (ComplexShape.down ℕ) k B k rfl).hom ≫ t)
        hzero.symm
  · exact (isZero_single_obj_X (ComplexShape.down ℕ) k B a.1.unop.len ha).eq_of_src _ _

/-- The inverse skeleton comparison assembled from its explicit coproduct components. -/
@[stacks 0191 "Eilenberg-MacLane skeleton inverse"]
noncomputable def inv :
    eilenbergMacLane B k ⟶ (Truncated.concentrated B k).skeleton where
  app := invApp k B
  naturality _ _ f := invApp.naturality k B f

/-- The inverse truncation comparison followed by the skeleton unit is the restriction of the
inverse skeleton comparison. -/
@[reassoc (attr := simp), stacks 0191 "Eilenberg-MacLane skeleton inverse unit formula"]
theorem inv_unit :
    (eilenbergMacLane.truncation.objIso B k).inv ≫
        Truncated.skeleton.unit (Truncated.concentrated B k) =
      (SimplexCategory.Truncated.inclusion k).op.whiskerLeft (inv k B) := by
  classical
  ext X
  change eilenbergMacLane.truncation.invApp B k X ≫
      (Truncated.skeleton.unit (Truncated.concentrated B k)).app X =
    invApp k B (Opposite.op X.unop.1)
  apply (AlgebraicTopology.DoldKan.Γ₀.splitting
    ((single A (ComplexShape.down ℕ) k).obj B)).hom_ext'
      (Δ := Opposite.op X.unop.1)
  intro a
  by_cases ha : a.1.unop.len = k
  · have hX : X.unop.1.len = k :=
      Nat.le_antisymm X.unop.2 (by simpa only [ha] using SimplexCategory.len_le_of_epi a.e)
    have hid : a = Splitting.IndexSet.id (Opposite.op X.unop.1) :=
      (Splitting.IndexSet.eqId_iff_len_eq a).2 (ha.trans hX.symm)
    subst a
    simp only [eilenbergMacLane.truncation.invApp, dif_pos hX, Category.assoc,
      Splitting.cofan_inj_πSummand_eq_id_assoc, Category.id_comp]
    dsimp only [invApp]
    erw [Splitting.ι_desc]
    simp only [Splitting.IndexSet.id_fst, Opposite.unop_op, dif_pos hX,
      Splitting.IndexSet.id, Splitting.IndexSet.e, op_id, Functor.map_id,
      Category.comp_id]
    erw [Functor.map_id, Category.comp_id]
    rfl
  · exact (isZero_single_obj_X (ComplexShape.down ℕ) k B a.1.unop.len ha).eq_of_src _ _

/-- The component of the inverse skeleton comparison is `invApp`. -/
@[simp, stacks 0191 "Eilenberg-MacLane skeleton inverse component formula"]
theorem inv_app (Δ : SimplexCategoryᵒᵖ) :
    (inv k B).app Δ = invApp k B Δ := rfl

/-- The skeleton comparison followed by its explicit inverse is the identity. -/
@[simp, stacks 0191 "forward-inverse law for the Eilenberg-MacLane skeleton comparison"]
theorem hom_comp_inv : hom k B ≫ inv k B = 𝟙 _ := by
  apply Functor.hom_ext_of_isLeftKanExtension _
    ((SimplexCategory.Truncated.inclusion k).op.leftKanExtensionUnit
      (Truncated.concentrated B k))
  change Truncated.skeleton.unit (Truncated.concentrated B k) ≫
      (SimplexCategory.Truncated.inclusion k).op.whiskerLeft (hom k B ≫ inv k B) =
    Truncated.skeleton.unit (Truncated.concentrated B k) ≫
      (SimplexCategory.Truncated.inclusion k).op.whiskerLeft (𝟙 _)
  simp only [Functor.whiskerLeft_comp, ← Category.assoc, unit_hom,
    ← inv_unit, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp,
    Functor.whiskerLeft_id', Category.comp_id]

/-- The explicit inverse followed by the skeleton comparison is the identity. -/
@[simp, stacks 0191 "inverse-forward law for the Eilenberg-MacLane skeleton comparison"]
theorem inv_comp_hom : inv k B ≫ hom k B = 𝟙 _ := by
  classical
  ext Δ
  apply (AlgebraicTopology.DoldKan.Γ₀.splitting
    ((single A (ComplexShape.down ℕ) k).obj B)).hom_ext'
  intro a
  by_cases ha : a.1.unop.len = k
  · change _ ≫ invApp k B Δ ≫ (hom k B).app Δ = _ ≫ 𝟙 _
    rw [invApp, Splitting.ι_desc_assoc, dif_pos ha]
    simp only [Category.assoc]
    erw [(hom k B).naturality a.e.op]
    have hu := NatTrans.congr_app (unit_hom k B)
      (Opposite.op ⟨a.1.unop, ha.le⟩)
    change (Truncated.skeleton.unit (Truncated.concentrated B k)).app
        (Opposite.op ⟨a.1.unop, ha.le⟩) ≫ (hom k B).app a.1 =
      eilenbergMacLane.truncation.homApp B k (Opposite.op ⟨a.1.unop, ha.le⟩) at hu
    have hu_assoc := congrArg
      (fun t => t ≫ (eilenbergMacLane B k).map a.e.op) hu
    simp only [Category.assoc] at hu_assoc
    erw [hu_assoc]
    simp only [eilenbergMacLane.truncation.homApp, dif_pos ha, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc,
      Category.comp_id, Splitting.cofan_inj_id]
    erw [Splitting.cofan_inj_eq]
    dsimp only [Splitting.IndexSet.id, Splitting.IndexSet.e]
    erw [Functor.map_id, Category.comp_id]
    exact ((AlgebraicTopology.DoldKan.Γ₀.splitting
      ((single A (ComplexShape.down ℕ) k).obj B)).cofan_inj_eq a).symm
  · exact (isZero_single_obj_X (ComplexShape.down ℕ) k B a.1.unop.len ha).eq_of_src _ _

/-- The skeleton extension of a concentrated object is explicitly isomorphic to its canonical
Eilenberg-MacLane object. -/
@[stacks 0191 "skeleton model of the Eilenberg-MacLane object"]
noncomputable def objIso :
    (Truncated.concentrated B k).skeleton ≅ eilenbergMacLane B k where
  hom := hom k B
  inv := inv k B
  hom_inv_id := hom_comp_inv k B
  inv_hom_id := inv_comp_hom k B

/-- The forward map of `objIso` is the canonical skeleton comparison. -/
@[simp, stacks 0191 "Eilenberg-MacLane skeleton isomorphism forward map"]
theorem objIso.hom : (objIso k B).hom = hom k B := rfl

/-- The inverse map of `objIso` is the explicit coproduct comparison. -/
@[simp, stacks 0191 "Eilenberg-MacLane skeleton isomorphism inverse map"]
theorem objIso.inv : (objIso k B).inv = inv k B := rfl

end Objectwise

section Functorial

variable [SimplicialObject.Truncated.HasPointwiseSkeletons A k]

/-- The objectwise skeleton comparisons are natural in the coefficient object. -/
@[stacks 0191 "naturality of the Eilenberg-MacLane skeleton comparison"]
theorem objIso.hom_naturality {B D : A} (f : B ⟶ D) :
    (Truncated.concentrated.functor (A := A) k ⋙ Truncated.sk k).map f ≫
        (objIso k D).hom =
      (objIso k B).hom ≫ (eilenbergMacLane.functor k).map f := by
  apply Functor.hom_ext_of_isLeftKanExtension _
    ((SimplexCategory.Truncated.inclusion k).op.leftKanExtensionUnit
      (Truncated.concentrated B k))
  change Truncated.skeleton.unit (Truncated.concentrated B k) ≫
      (SimplexCategory.Truncated.inclusion k).op.whiskerLeft
        (Truncated.skeleton.map (Truncated.concentrated.map k f) ≫
          eilenbergMacLane.skeleton.hom k D) =
    Truncated.skeleton.unit (Truncated.concentrated B k) ≫
      (SimplexCategory.Truncated.inclusion k).op.whiskerLeft
        (eilenbergMacLane.skeleton.hom k B ≫ (eilenbergMacLane.functor k).map f)
  simp only [Functor.whiskerLeft_comp, ← Category.assoc]
  rw [Truncated.skeleton.unit_map]
  simp only [Category.assoc, unit_hom, unit_hom_assoc]
  exact eilenbergMacLane.truncation.objIso.hom_naturality k f

/-- The inverse objectwise skeleton comparisons are natural in the coefficient object. -/
@[stacks 0191 "inverse naturality of the Eilenberg-MacLane skeleton comparison"]
theorem objIso.inv_naturality {B D : A} (f : B ⟶ D) :
    (eilenbergMacLane.functor k).map f ≫ (objIso k D).inv =
      (objIso k B).inv ≫
        (Truncated.concentrated.functor (A := A) k ⋙ Truncated.sk k).map f := by
  rw [← cancel_mono (objIso k D).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [objIso.hom_naturality, Iso.inv_hom_id_assoc]

/-- Skeleton extensions of concentrated objects are naturally isomorphic to the
Eilenberg-MacLane functor. -/
@[stacks 0191 "functorial skeleton model of Eilenberg-MacLane objects"]
noncomputable def iso :
    Truncated.concentrated.functor (A := A) k ⋙ Truncated.sk k ≅
      eilenbergMacLane.functor k :=
  NatIso.ofComponents (fun B ↦ objIso k B) (fun f ↦ objIso.hom_naturality k f)

/-- The component of the functorial skeleton comparison is the explicit objectwise
isomorphism. -/
@[simp, stacks 0191 "functorial Eilenberg-MacLane skeleton component formula"]
theorem iso_app (B : A) :
    (iso (A := A) k).app B = objIso k B := rfl

end Functorial

end CategoryTheory.SimplicialObject.eilenbergMacLane.skeleton

namespace CategoryTheory.SimplicialObject.eilenbergMacLane

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

/-- The Eilenberg-MacLane simplicial object `K(B, k)` is intrinsically `k`-skeletal. -/
@[stacks 0191 "Eilenberg-MacLane objects are skeletal"]
instance isSkeletal (B : A) (k : ℕ) :
    (eilenbergMacLane B k).IsSkeletal k := sorry

variable (B : A) (k : ℕ)

end CategoryTheory.SimplicialObject.eilenbergMacLane
