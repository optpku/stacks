module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Special cocontinuous functors of sites

Special cocontinuity is the source-facing five-condition comparison criterion for a functor of
sites.  It is weaker than being a dense-subsite presentation, so the two notions are kept
separate and connected by a one-way bridge.
-/

@[expose] public section

open CategoryTheory

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- A functor is source-locally faithful when arrows identified by the functor
become equal after restriction along a covering sieve in the source site. -/
class IsSourceLocallyFaithful (G : C ⥤ D) (J : GrothendieckTopology C) : Prop where
  /-- The equalizer sieve of two arrows identified by `G` is covering. -/
  equalizer_mem {U' U : C} (a b : U' ⟶ U) (h : G.map a = G.map b) :
    Sieve.equalizer a b ∈ J U'

/-- A functor is source-locally full when arrows between objects in its image
locally lift along a covering sieve in the source site. -/
class IsSourceLocallyFull (G : C ⥤ D) (J : GrothendieckTopology C) : Prop where
  /-- The image sieve of an arrow between image objects is covering. -/
  imageSieve_mem {U' U : C} (c : G.obj U' ⟶ G.obj U) : G.imageSieve c ∈ J U'

/-- A special cocontinuous functor is continuous and cocontinuous, is locally faithful and
locally full over the source topology, and is cover-dense in the target. These are five
independent conditions; a dense-subsite presentation is a stronger notion. -/
@[stacks 03CG]
class IsSpecialCocontinuous (G : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) : Prop where
  /-- The functor is continuous. -/
  toIsContinuous : G.IsContinuous J K
  /-- The functor is cocontinuous. -/
  toIsCocontinuous : G.IsCocontinuous J K
  /-- Arrows identified by `G` become equal after restriction along a source cover. -/
  sourceLocallyFaithful :
    ∀ {U' U : C} (a b : U' ⟶ U), G.map a = G.map b → Sieve.equalizer a b ∈ J U'
  /-- Arrows between objects in the image of `G` locally lift over the source topology. -/
  sourceLocallyFull :
    ∀ {U' U : C} (c : G.obj U' ⟶ G.obj U), G.imageSieve c ∈ J U'
  /-- Every target object is covered by objects in the image of `G`. -/
  toIsCoverDense : G.IsCoverDense K

attribute [instance] IsSpecialCocontinuous.toIsContinuous
attribute [instance] IsSpecialCocontinuous.toIsCocontinuous
attribute [instance] IsSpecialCocontinuous.toIsCoverDense

/-- Extract source-local faithfulness from special cocontinuity. This is an
explicit projection rather than a global instance because the target topology
of `IsSpecialCocontinuous` is not determined by the standalone mixin. -/
theorem IsSpecialCocontinuous.toSourceLocallyFaithful
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsSpecialCocontinuous J K] : G.IsSourceLocallyFaithful J := sorry

/-- Extract source-local fullness from special cocontinuity. This is an
explicit projection for the same target-topology inference reason as
`toSourceLocallyFaithful`. -/
theorem IsSpecialCocontinuous.toSourceLocallyFull
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsSpecialCocontinuous J K] : G.IsSourceLocallyFull J := sorry

section Comparison

open Opposite

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Source-local fullness and faithfulness identify the right Kan extension counit on
sheaves. This adapts mathlib's `IsDenseSubsite.isIso_ranCounit_app_of_isDenseSubsite` to the
source-local hypotheses of 03A0, without requiring a dense-subsite topology. -/
theorem isIso_ranCounit_app_of_sourceLocallyFullyFaithful
    {J : GrothendieckTopology C} (G : C ⥤ D)
    [G.IsSourceLocallyFaithful J] [G.IsSourceLocallyFull J]
    {A : Type*} [Category* A]
    [∀ P : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension P]
    (Y : Sheaf J A) (U : C) (X : A) :
    IsIso ((yoneda.map ((G.op.ranCounit.app Y.obj).app (op U))).app (op X)) := by
  rw [isIso_iff_bijective]
  constructor
  · intro f₁ f₂ e
    refine (isPointwiseRightKanExtensionRanCounit G.op Y.1 (.op (G.obj U))).hom_ext (fun g ↦ ?_)
    obtain ⟨⟨W⟩, ⟨g : G.obj W ⟶ G.obj U⟩, rfl⟩ := g.mk_surjective
    refine (Y.2 X _ (IsSourceLocallyFull.imageSieve_mem (G := G) (J := J) g)).isSeparatedFor.ext
      (fun V iVW ⟨iVU, h⟩ ↦ ?_)
    have := congr($e ≫ Y.1.map iVU.op)
    dsimp at this ⊢
    simp only [Category.assoc, ← NatTrans.naturality] at this ⊢
    simpa [h] using! this
  · intro f
    have (X Y Z) (f : X ⟶ Y) (g : G.obj Y ⟶ G.obj Z) (hf : G.imageSieve g f) : Exists _ := hf
    choose l hl using this
    let c : Limits.Cone (StructuredArrow.proj (op (G.obj U)) G.op ⋙ Y.obj) := by
      refine ⟨X, ⟨fun g ↦ ?_, fun g₁ g₂ i ↦ ?_⟩⟩
      · refine Y.2.amalgamate ⟨_, IsSourceLocallyFull.imageSieve_mem (G := G) (J := J) g.hom.unop⟩
          (fun I ↦ f ≫ Y.1.map (l _ _ _ _ _ I.hf).op) fun I₁ I₂ r ↦ ?_
        apply (Y.2 X _ (IsSourceLocallyFaithful.equalizer_mem (G := G) (J := J) (r.g₁ ≫ l _ _ _ _ _ I₁.hf)
          (r.g₂ ≫ l _ _ _ _ _ I₂.hf) ?_)).isSeparatedFor.ext fun V iUV (hiUV : _ = _) ↦ ?_
        · rw [map_comp, hl, map_comp, hl, ← map_comp_assoc, r.w, map_comp_assoc]
        · simp [← map_comp, ← op_comp, hiUV]
      · obtain ⟨⟨W₁⟩, ⟨g₁⟩, rfl⟩ := g₁.mk_surjective
        obtain ⟨⟨W₂⟩, ⟨g₂⟩, rfl⟩ := g₂.mk_surjective
        obtain ⟨⟨i⟩, hi, rfl⟩ := StructuredArrow.homMk_surjective i
        replace hi := Quiver.Hom.op_inj hi
        dsimp at g₁ g₂ i hi ⊢
        subst hi
        rw [Category.id_comp]
        apply Y.2.hom_ext ⟨_, IsSourceLocallyFull.imageSieve_mem (G := G) (J := J) (G.map i ≫ g₁)⟩
        intro I
        simp only [Presheaf.IsSheaf.amalgamate_map, Category.assoc, ← Functor.map_comp]
        let I' : GrothendieckTopology.Cover.Arrow ⟨_, IsSourceLocallyFull.imageSieve_mem (G := G) (J := J) g₁⟩ :=
          ⟨_, I.f ≫ i, ⟨l _ _ _ _ _ I.hf, by simp [hl]⟩⟩
        refine Eq.trans ?_ (Y.2.amalgamate_map _ _ _ I').symm
        apply (Y.2 X _ (IsSourceLocallyFaithful.equalizer_mem (G := G) (J := J) (l _ _ _ _ _ I.hf)
          (l _ _ _ _ _ I'.hf) (by simp [I', hl]))).isSeparatedFor.ext
            fun V iUV (hiUV : _ = _) ↦ ?_
        simp [I', ← Functor.map_comp, ← op_comp, hiUV]
    refine ⟨(isPointwiseRightKanExtensionRanCounit G.op Y.1 (.op (G.obj U))).lift c, ?_⟩
    · have := (isPointwiseRightKanExtensionRanCounit G.op Y.1 (.op (G.obj U))).fac c (.mk (𝟙 _))
      simp only [id_obj, comp_obj, StructuredArrow.proj_obj, StructuredArrow.mk_right,
        RightExtension.coneAt_pt, RightExtension.mk_left, RightExtension.coneAt_π_app,
        const_obj_obj, op_obj, StructuredArrow.mk_hom_eq_self, map_id, whiskeringLeft_obj_obj,
        RightExtension.mk_hom, Category.id_comp] at this
      simp only [c, id_obj, yoneda_map_app, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, this]
      apply Y.2.hom_ext ⟨_, IsSourceLocallyFull.imageSieve_mem (G := G) (J := J) (𝟙 (G.obj U))⟩ _ _ fun I ↦ ?_
      apply (Y.2 X _ (IsSourceLocallyFaithful.equalizer_mem (G := G) (J := J) (l _ _ _ _ _ I.hf)
        I.f (by simp [hl]))).isSeparatedFor.ext fun V iUV (hiUV : _ = _) ↦ ?_
      simp [← Functor.map_comp, ← op_comp, hiUV]

/-- Cover-dense restriction detects isomorphisms of sheaves of sets. Only coverage of the
target is needed: sections are detected, and preimages exist locally, over image objects. -/
theorem isIso_of_restrict_of_isCoverDense
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (G : C ⥤ D)
    [G.IsContinuous J K] [G.IsCoverDense K]
    {F F' : Sheaf K (Type w)} (α : F ⟶ F')
    (h : IsIso ((G.sheafPushforwardContinuous (Type w) J K).map α)) : IsIso α := by
  letI := h
  have hbij (U : C) : Function.Bijective (α.hom.app (op (G.obj U))) := by
    rw [← isIso_iff_bijective]
    change IsIso ((((G.sheafPushforwardContinuous (Type w) J K).map α).hom).app (op U))
    infer_instance
  apply (Sheaf.isLocallyBijective_iff_isIso α).mp
  constructor
  · apply Presheaf.isLocallyInjective_of_injective
    intro X x y hxy
    apply IsCoverDense.ext G F X.unop
    intro U f
    apply (hbij U).1
    simpa only [NatTrans.naturality_apply] using congrArg (F'.obj.map f.op) hxy
  · constructor
    intro X s
    apply K.superset_covering ?_ (G.is_cover_of_isCoverDense K X)
    rintro Y f ⟨⟨U, a, b, fac⟩⟩
    obtain ⟨t, ht⟩ := (hbij U).2 (F'.obj.map b.op s)
    refine ⟨F.obj.map a.op t, ?_⟩
    rw [NatTrans.naturality_apply, ht, ← Functor.map_comp_apply, ← op_comp, fac]

end Comparison

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A continuous, cocontinuous, source-locally faithful, source-locally full, cover-dense
functor induces an equivalence through its cocontinuous direct image on set-valued sheaves. -/
@[stacks 03A0]
theorem directImage_isEquivalence {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} (G : C ⥤ D)
    [G.IsContinuous J K] [G.IsCocontinuous J K]
    [G.IsSourceLocallyFaithful J] [G.IsSourceLocallyFull J] [G.IsCoverDense K]
    [∀ P : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension P] :
    (G.sheafPushforwardCocontinuous (Type w) J K).IsEquivalence := by
  let adj := G.sheafAdjunctionCocontinuous (Type w) J K
  haveI (Y : Sheaf J (Type w)) : IsIso (adj.counit.app Y) := by
    apply +allowSynthFailures ReflectsIsomorphisms.reflects (sheafToPresheaf J (Type w))
    rw [NatTrans.isIso_iff_isIso_app]
    intro ⟨U⟩
    apply +allowSynthFailures ReflectsIsomorphisms.reflects yoneda
    rw [NatTrans.isIso_iff_isIso_app]
    intro ⟨X⟩
    simpa [adj, sheafAdjunctionCocontinuous_counit_app_hom] using!
      isIso_ranCounit_app_of_sourceLocallyFullyFaithful G Y U X
  haveI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  haveI (X : Sheaf K (Type w)) : IsIso (adj.unit.app X) := by
    apply isIso_of_restrict_of_isCoverDense (J := J) G
    haveI : IsIso ((G.sheafPushforwardContinuous (Type w) J K).map (adj.unit.app X) ≫
        adj.counit.app ((G.sheafPushforwardContinuous (Type w) J K).obj X)) := by
      erw [adj.left_triangle_components X]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (adj.counit.app _)
  haveI : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact adj.toEquivalence.isEquivalence_inverse

/-- The direct-image comparison theorem specialized to a special cocontinuous
functor. -/
theorem IsSpecialCocontinuous.directImage_isEquivalence
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (G : C ⥤ D)
    [G.IsSpecialCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension P] :
    (G.sheafPushforwardCocontinuous (Type w) J K).IsEquivalence := by
  letI : G.IsSourceLocallyFaithful J :=
    ⟨IsSpecialCocontinuous.sourceLocallyFaithful (K := K)⟩
  letI : G.IsSourceLocallyFull J :=
    ⟨IsSpecialCocontinuous.sourceLocallyFull (K := K)⟩
  exact CategoryTheory.Functor.directImage_isEquivalence G

namespace IsSpecialCocontinuous

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The source-local faithfulness condition of a special cocontinuous functor. -/
theorem equalizer_mem (G : C ⥤ D) [G.IsSpecialCocontinuous J K]
    {U' U : C} (a b : U' ⟶ U) (h : G.map a = G.map b) :
    Sieve.equalizer a b ∈ J U' := sorry

/-- The source-local fullness condition of a special cocontinuous functor. -/
theorem imageSieve_mem (G : C ⥤ D) [G.IsSpecialCocontinuous J K]
    {U' U : C} (c : G.obj U' ⟶ G.obj U) : G.imageSieve c ∈ J U' := sorry

end IsSpecialCocontinuous

/-- Special cocontinuity is equivalent to its five source-facing comparison conditions. -/
theorem isSpecialCocontinuous_iff
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) :
    G.IsSpecialCocontinuous J K ↔
      G.IsContinuous J K ∧ G.IsCocontinuous J K ∧
        (∀ {U' U : C} (a b : U' ⟶ U),
          G.map a = G.map b → Sieve.equalizer a b ∈ J U') ∧
        (∀ {U' U : C} (c : G.obj U' ⟶ G.obj U), G.imageSieve c ∈ J U') ∧
        G.IsCoverDense K := sorry

namespace IsDenseSubsite

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A dense subsite is a canonical strengthening of special cocontinuity. -/
theorem isSpecialCocontinuous (G : C ⥤ D) [G.IsDenseSubsite J K] :
    G.IsSpecialCocontinuous J K := by
  letI := IsDenseSubsite.isCoverDense J K G
  letI := IsDenseSubsite.isLocallyFull J K G
  letI := IsDenseSubsite.isLocallyFaithful J K G
  exact
    { toIsContinuous := IsCoverDense.isContinuous J K G
        (IsDenseSubsite.coverPreserving J K G)
      toIsCocontinuous :=
        { cover_lift := fun hS ↦ IsDenseSubsite.functorPushforward_mem_iff.mp
            (IsCoverDense.functorPullback_pushforward_covering ⟨_, hS⟩) }
      sourceLocallyFaithful := fun a b h ↦
        IsDenseSubsite.functorPushforward_mem_iff.mp
          (G.functorPushforward_equalizer_mem K a b h)
      sourceLocallyFull := fun c ↦
        IsDenseSubsite.functorPushforward_mem_iff.mp
          (G.functorPushforward_imageSieve_mem K c)
      toIsCoverDense := inferInstance }

end IsDenseSubsite

attribute [instance] IsDenseSubsite.isSpecialCocontinuous

end CategoryTheory.Functor
