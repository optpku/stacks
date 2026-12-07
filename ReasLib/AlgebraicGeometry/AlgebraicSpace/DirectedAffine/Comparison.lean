module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import ReasLib.AlgebraicGeometry.Scheme.Limit.DirectedAffine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Atlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.PointPresentation

/-!
# Comparison of a presentation quotient with a directed sheaf limit

This module constructs the limiting atlas, relation, coequalizer, and comparison morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

open AlgebraicSpace Atlas

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
variable (i0 : I) (P : Presentation (D.obj (OrderDual.toDual i0)))

/-- A chosen upper bound of two indices in a directed preorder. -/
def directedBound (a b : I) : I :=
  Classical.choose (directed_of (· ≤ ·) a b)

/-- The chosen upper bound is at least its first argument. -/
theorem directedBound_le_left (a b : I) : a ≤ directedBound a b :=
  (Classical.choose_spec (directed_of (· ≤ ·) a b)).1

/-- The chosen upper bound is at least its second argument. -/
theorem directedBound_le_right (a b : I) : b ≤ directedBound a b :=
  (Classical.choose_spec (directed_of (· ≤ ·) a b)).2

/-- The inverse limit of the sheaf-valued algebraic-space diagram. -/
def sheafLimit : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  limit (D ⋙ toSheaf)

/-- The projection from the sheaf limit to a stage. -/
def sheafLimit_π (i : OrderDual I) :
    sheafLimit D ⟶ toSheaf.obj (D.obj i) :=
  limit.π (D ⋙ toSheaf) i

/-- The inverse limit of the stagewise sheaf atlases on the cofinal tail. -/
def limitAtlas : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  limit (Atlas.atlasDiagram D i0 P)

/-- The projection from the limiting atlas to a stage. -/
def limitAtlas_π (i : I) (hi : i0 ≤ i) :
    limitAtlas D i0 P ⟶ Atlas.atlasStage D i0 P i hi :=
  limit.π (Atlas.atlasDiagram D i0 P) (OrderDual.toDual ⟨i, hi⟩)

/-- The composite from the limiting atlas to a stage of the original system. -/
def limitAtlasToStageSheaf (i : I) (hi : i0 ≤ i) :
    limitAtlas D i0 P ⟶ toSheaf.obj (D.obj (OrderDual.toDual i)) :=
  limitAtlas_π D i0 P i hi ≫ Atlas.stageAtlas D i0 P i hi

/-- The relation diagram obtained from the stagewise kernel pairs. -/
def limitRelation : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  limit (Atlas.relationDiagram D i0 P)

/-- The first map from the limiting relation to the limiting atlas. -/
def limitRelationFst :
    limitRelation D i0 P ⟶ limitAtlas D i0 P :=
  limMap (Atlas.relationDiagramFst D i0 P)

/-- The second map from the limiting relation to the limiting atlas. -/
def limitRelationSnd :
    limitRelation D i0 P ⟶ limitAtlas D i0 P :=
  limMap (Atlas.relationDiagramSnd D i0 P)

/-- The coequalizer of the two limiting relation projections. -/
def limitQuotient : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  coequalizer (limitRelationFst D i0 P) (limitRelationSnd D i0 P)

/-- The quotient map from the limiting atlas to its coequalizer. -/
def limitQuotientMap :
    limitAtlas D i0 P ⟶ limitQuotient D i0 P :=
  coequalizer.π (limitRelationFst D i0 P) (limitRelationSnd D i0 P)

/-- The component of the atlas cone at an arbitrary index. -/
def coneFromLimitAtlas_π (j : OrderDual I) :
    limitAtlas D i0 P ⟶ (D ⋙ toSheaf).obj j :=
  limitAtlasToStageSheaf D i0 P (directedBound i0 (OrderDual.ofDual j))
      (directedBound_le_left i0 (OrderDual.ofDual j)) ≫
    toSheaf.map (D.map (homOfLE (directedBound_le_right i0 (OrderDual.ofDual j))))

set_option backward.isDefEq.respectTransparency false in
/-- The maps from the limiting atlas to tail stages commute with transitions. -/
theorem limitAtlasToStageSheaf_naturality {i j : I}
    (hi : i0 ≤ i) (hj : i0 ≤ j) (hij : j ≤ i) :
    limitAtlasToStageSheaf D i0 P i hi ≫ toSheaf.map (D.map (homOfLE hij)) =
      limitAtlasToStageSheaf D i0 P j hj := by
  unfold limitAtlasToStageSheaf
  rw [Category.assoc, ← Atlas.atlasStageHom_fst D i0 P hi hj hij, ← Category.assoc]
  exact congrArg (fun f => f ≫ Atlas.stageAtlas D i0 P j hj)
    (limit.w (Atlas.atlasDiagram D i0 P)
      (homOfLE hij : OrderDual.toDual (⟨i, hi⟩ : Tail i0) ⟶
        OrderDual.toDual (⟨j, hj⟩ : Tail i0)))

set_option backward.isDefEq.respectTransparency false in
/-- Any tail stage above an index computes the corresponding atlas cone component. -/
theorem coneFromLimitAtlas_π_eq (j : OrderDual I) (i : I)
    (hi : i0 ≤ i) (hji : OrderDual.ofDual j ≤ i) :
    coneFromLimitAtlas_π D i0 P j =
      limitAtlasToStageSheaf D i0 P i hi ≫ toSheaf.map (D.map (homOfLE hji)) := by
  let k := directedBound i0 (OrderDual.ofDual j)
  let b := directedBound k i
  have hk : i0 ≤ k := directedBound_le_left _ _
  have hb : i0 ≤ b := le_trans hk (directedBound_le_left k i)
  have h₁ := limitAtlasToStageSheaf_naturality D i0 P hb hk
    (directedBound_le_left k i)
  have h₂ := limitAtlasToStageSheaf_naturality D i0 P hb hi
    (directedBound_le_right k i)
  change limitAtlasToStageSheaf D i0 P k hk ≫ _ = _
  rw [← h₁, ← h₂]
  simp only [Category.assoc, ← Functor.map_comp]
  rfl

/-- The tail component of the atlas cone is its stage projection. -/
theorem coneFromLimitAtlas_π_tail (i : Tail i0) :
    coneFromLimitAtlas_π D i0 P (OrderDual.toDual i) =
      limitAtlasToStageSheaf D i0 P i.1 i.2 := by
  exact limitAtlasToStageSheaf_naturality D i0 P
    (directedBound_le_left i0 i.1) i.2 (directedBound_le_right i0 i.1)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the atlas cone components. -/
theorem coneFromLimitAtlas_naturality ⦃j j' : OrderDual I⦄ (f : j ⟶ j') :
    ((Functor.const (OrderDual I)).obj (limitAtlas D i0 P)).map f ≫
        coneFromLimitAtlas_π D i0 P j' =
      coneFromLimitAtlas_π D i0 P j ≫ (D ⋙ toSheaf).map f := by
  change coneFromLimitAtlas_π D i0 P j' =
    coneFromLimitAtlas_π D i0 P j ≫ toSheaf.map (D.map f)
  rw [coneFromLimitAtlas_π_eq D i0 P j'
    (directedBound i0 (OrderDual.ofDual j)) (directedBound_le_left _ _)
    (le_trans (leOfHom f) (directedBound_le_right _ _))]
  dsimp only [coneFromLimitAtlas_π]
  simp only [Category.assoc, ← Functor.map_comp]
  rfl

/-- The cone from the limiting atlas to the original sheaf diagram. -/
def coneFromLimitAtlas : Cone (D ⋙ toSheaf) where
  pt := limitAtlas D i0 P
  π :=
    { app := coneFromLimitAtlas_π D i0 P
      naturality := coneFromLimitAtlas_naturality D i0 P }

/-- The canonical map from the limiting atlas to the sheaf limit. -/
def limitAtlasToSheafLimit :
    limitAtlas D i0 P ⟶ sheafLimit D :=
  limit.lift (D ⋙ toSheaf) (coneFromLimitAtlas D i0 P)

set_option backward.isDefEq.respectTransparency false in
/-- The limiting relation is the kernel pair of the canonical atlas map. -/
theorem limitRelation_isKernelPair :
    IsKernelPair (limitAtlasToSheafLimit D i0 P)
      (limitRelationFst D i0 P) (limitRelationSnd D i0 P) := by
  have p₁ (i : OrderDual (Tail i0)) :
      limitRelationFst D i0 P ≫ limitAtlas_π D i0 P i.1 i.2 =
        limit.π (Atlas.relationDiagram D i0 P) i ≫
          Atlas.relationStageFst D i0 P i.1 i.2 :=
    limMap_π (Atlas.relationDiagramFst D i0 P) i
  have p₂ (i : OrderDual (Tail i0)) :
      limitRelationSnd D i0 P ≫ limitAtlas_π D i0 P i.1 i.2 =
        limit.π (Atlas.relationDiagram D i0 P) i ≫
          Atlas.relationStageSnd D i0 P i.1 i.2 :=
    limMap_π (Atlas.relationDiagramSnd D i0 P) i
  have stage_w (i : I) (hi : i0 ≤ i) :
      limitRelationFst D i0 P ≫ limitAtlasToStageSheaf D i0 P i hi =
        limitRelationSnd D i0 P ≫ limitAtlasToStageSheaf D i0 P i hi := by
    unfold limitAtlasToStageSheaf
    rw [← Category.assoc, ← Category.assoc]
    erw [p₁ (OrderDual.toDual ⟨i, hi⟩), p₂ (OrderDual.toDual ⟨i, hi⟩)]
    simp only [Category.assoc, Atlas.relationStageFst, Atlas.relationStageSnd,
      Atlas.stageAtlas, pullback.condition]
  have w : limitRelationFst D i0 P ≫ limitAtlasToSheafLimit D i0 P =
      limitRelationSnd D i0 P ≫ limitAtlasToSheafLimit D i0 P := by
    apply limit.hom_ext
    intro j
    simp only [Category.assoc, limitAtlasToSheafLimit, limit.lift_π]
    change limitRelationFst D i0 P ≫ coneFromLimitAtlas_π D i0 P j =
      limitRelationSnd D i0 P ≫ coneFromLimitAtlas_π D i0 P j
    simpa only [coneFromLimitAtlas_π, Category.assoc] using
      congrArg (fun f => f ≫
        toSheaf.map (D.map (homOfLE (directedBound_le_right i0 (OrderDual.ofDual j)))))
        (stage_w (directedBound i0 (OrderDual.ofDual j)) (directedBound_le_left _ _))
  have stage_condition (s : PullbackCone (limitAtlasToSheafLimit D i0 P)
      (limitAtlasToSheafLimit D i0 P)) (i : OrderDual (Tail i0)) :
      (s.fst ≫ limitAtlas_π D i0 P i.1 i.2) ≫ Atlas.stageAtlas D i0 P i.1 i.2 =
        (s.snd ≫ limitAtlas_π D i0 P i.1 i.2) ≫ Atlas.stageAtlas D i0 P i.1 i.2 := by
    have h := congrArg (fun f => f ≫ sheafLimit_π D (OrderDual.toDual i.1)) s.condition
    simp only [Category.assoc, limitAtlasToSheafLimit, sheafLimit_π, limit.lift_π] at h
    change s.fst ≫ coneFromLimitAtlas_π D i0 P (OrderDual.toDual i.1) =
      s.snd ≫ coneFromLimitAtlas_π D i0 P (OrderDual.toDual i.1) at h
    erw [coneFromLimitAtlas_π_tail D i0 P (⟨i.1, i.2⟩ : Tail i0)] at h
    simpa only [limitAtlasToStageSheaf, Category.assoc] using! h
  let c (s : PullbackCone (limitAtlasToSheafLimit D i0 P)
      (limitAtlasToSheafLimit D i0 P)) : Cone (Atlas.relationDiagram D i0 P) :=
    { pt := s.pt
      π :=
        { app := fun i => pullback.lift (s.fst ≫ limitAtlas_π D i0 P i.1 i.2)
            (s.snd ≫ limitAtlas_π D i0 P i.1 i.2) (stage_condition s i)
          naturality := by
            intro i j f
            change 𝟙 _ ≫ pullback.lift _ _ _ =
              pullback.lift _ _ _ ≫ Atlas.relationStageHom D i0 P i.2 j.2 (leOfHom f)
            apply pullback.hom_ext
            · simp only [Category.id_comp, Category.assoc, Atlas.relationStageHom,
                pullback.lift_fst, pullback.lift_fst_assoc]
              exact (congrArg (fun g => s.fst ≫ g)
                (limit.w (Atlas.atlasDiagram D i0 P) f)).symm
            · simp only [Category.id_comp, Category.assoc, Atlas.relationStageHom,
                pullback.lift_snd, pullback.lift_snd_assoc]
              exact (congrArg (fun g => s.snd ≫ g)
                (limit.w (Atlas.atlasDiagram D i0 P) f)).symm } }
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => limit.lift (Atlas.relationDiagram D i0 P) (c s)) ?_ ?_ ?_⟩⟩
  · intro s
    apply limit.hom_ext
    intro i
    change (limit.lift _ (c s) ≫ limitRelationFst D i0 P) ≫
      limitAtlas_π D i0 P i.1 i.2 = s.fst ≫ limitAtlas_π D i0 P i.1 i.2
    rw [Category.assoc, p₁ i, ← Category.assoc, limit.lift_π]
    exact pullback.lift_fst _ _ _
  · intro s
    apply limit.hom_ext
    intro i
    change (limit.lift _ (c s) ≫ limitRelationSnd D i0 P) ≫
      limitAtlas_π D i0 P i.1 i.2 = s.snd ≫ limitAtlas_π D i0 P i.1 i.2
    rw [Category.assoc, p₂ i, ← Category.assoc, limit.lift_π]
    exact pullback.lift_snd _ _ _
  · intro s m hm₁ hm₂
    apply limit.hom_ext
    intro i
    rw [limit.lift_π]
    apply pullback.hom_ext
    · change (m ≫ limit.π (Atlas.relationDiagram D i0 P) i) ≫
        Atlas.relationStageFst D i0 P i.1 i.2 =
          (c s).π.app i ≫ Atlas.relationStageFst D i0 P i.1 i.2
      rw [Category.assoc, ← p₁ i, ← Category.assoc, hm₁]
      exact (pullback.lift_fst _ _ _).symm
    · change (m ≫ limit.π (Atlas.relationDiagram D i0 P) i) ≫
        Atlas.relationStageSnd D i0 P i.1 i.2 =
          (c s).π.app i ≫ Atlas.relationStageSnd D i0 P i.1 i.2
      rw [Category.assoc, ← p₂ i, ← Category.assoc, hm₂]
      exact (pullback.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map from the limiting atlas to the sheaf limit is an epimorphism. -/
theorem limitAtlasToSheafLimit_epi : Epi (limitAtlasToSheafLimit D i0 P) := by
  let J := Scheme.fppfTopology.over S
  -- A lift to the base atlas gives compatible lifts at every tail stage.
  have lift_exists {T : Sheaf J (Type (u + 1))} (a : T ⟶ sheafLimit D)
      (b : T ⟶ J.uliftYoneda.{u + 1}.obj P.U)
      (w : a ≫ sheafLimit_π D (OrderDual.toDual i0) = b ≫ atlasToSheaf P) :
      ∃ l : T ⟶ limitAtlas D i0 P, l ≫ limitAtlasToSheafLimit D i0 P = a := by
    have stage_condition (i : OrderDual (Tail i0)) :
        (a ≫ sheafLimit_π D (OrderDual.toDual i.1)) ≫
            Atlas.stageTransition D i0 i.1 i.2 = b ≫ atlasToSheaf P := by
      rw [Category.assoc]
      change a ≫ limit.π (D ⋙ toSheaf) (OrderDual.toDual i.1) ≫
        (D ⋙ toSheaf).map (homOfLE i.2) = _
      rw [limit.w]
      exact w
    let c : Cone (Atlas.atlasDiagram D i0 P) :=
      { pt := T
        π :=
          { app := fun i => pullback.lift
              (a ≫ sheafLimit_π D (OrderDual.toDual i.1)) b (stage_condition i)
            naturality := by
              intro i j f
              change 𝟙 _ ≫ pullback.lift _ _ _ =
                pullback.lift _ _ _ ≫ Atlas.atlasStageHom D i0 P i.2 j.2 (leOfHom f)
              apply pullback.hom_ext
              · simp only [Category.id_comp, Category.assoc, Atlas.atlasStageHom, Atlas.stageAtlas,
                  pullback.lift_fst, pullback.lift_fst_assoc]
                exact (congrArg (fun g => a ≫ g)
                  (limit.w (D ⋙ toSheaf)
                    (homOfLE (leOfHom f) : OrderDual.toDual i.1 ⟶
                      OrderDual.toDual j.1))).symm
              · simp only [Category.id_comp, Category.assoc, Atlas.atlasStageHom, Atlas.atlasStage_snd,
                  pullback.lift_snd] } }
    refine ⟨limit.lift (Atlas.atlasDiagram D i0 P) c, ?_⟩
    apply limit.hom_ext
    intro j
    simp only [Category.assoc, limitAtlasToSheafLimit, limit.lift_π]
    change limit.lift (Atlas.atlasDiagram D i0 P) c ≫ coneFromLimitAtlas_π D i0 P j =
      a ≫ sheafLimit_π D j
    dsimp only [coneFromLimitAtlas_π, limitAtlasToStageSheaf, limitAtlas_π]
    rw [← Category.assoc, ← Category.assoc, limit.lift_π]
    change (pullback.lift _ _ _ ≫ Atlas.stageAtlas D i0 P
      (directedBound i0 (OrderDual.ofDual j)) (directedBound_le_left _ _)) ≫ _ = _
    unfold Atlas.stageAtlas
    erw [pullback.lift_fst]
    change (a ≫ limit.π (D ⋙ toSheaf) _) ≫
      (D ⋙ toSheaf).map (homOfLE (directedBound_le_right i0 (OrderDual.ofDual j))) = _
    rw [Category.assoc, limit.w]
    rfl
  -- The base atlas is locally surjective also for the fppf topology and after ULift.
  have h_top : Scheme.etaleTopology ≤ Scheme.fppfTopology :=
    Precoverage.toGrothendieck_mono
      (Scheme.precoverage_mono fun _ _ _ _ => ⟨inferInstance, inferInstance⟩)
  have h_over : Scheme.etaleTopology.over S ≤ J := by
    intro T R hR
    rw [GrothendieckTopology.mem_over_iff] at hR ⊢
    exact h_top _ hR
  have hs := Presheaf.isLocallySurjective_of_le h_over P.atlas P.atlas_locallySurjective
  have hU : Sheaf.IsLocallySurjective (atlasToSheaf P) := by
    constructor
    intro T s
    apply J.superset_covering _ (hs.imageSieve_mem s.down)
    rintro V g ⟨t, ht⟩
    exact ⟨⟨t⟩, congrArg ULift.up ht⟩
  have hf : Sheaf.IsLocallySurjective (limitAtlasToSheafLimit D i0 P) := by
    constructor
    intro T s
    let x₀ := (sheafLimit_π D (OrderDual.toDual i0)).hom.app (Opposite.op T) s
    apply J.superset_covering _ (hU.imageSieve_mem x₀)
    rintro V g ⟨b, hb⟩
    let a := (GrothendieckTopology.uliftYonedaEquiv.{u + 1} J).symm
      ((sheafLimit D).obj.map g.op s)
    let b' := (GrothendieckTopology.uliftYonedaEquiv.{u + 1} J).symm b
    have w : a ≫ sheafLimit_π D (OrderDual.toDual i0) = b' ≫ atlasToSheaf P := by
      apply (GrothendieckTopology.uliftYonedaEquiv.{u + 1} J).injective
      simp only [GrothendieckTopology.uliftYonedaEquiv_comp, a, b', Equiv.apply_symm_apply]
      exact (NatTrans.naturality_apply
        (sheafLimit_π D (OrderDual.toDual i0)).hom g.op s).trans hb.symm
    obtain ⟨l, hl⟩ := lift_exists a b' w
    refine ⟨GrothendieckTopology.uliftYonedaEquiv.{u + 1} J l, ?_⟩
    simpa only [GrothendieckTopology.uliftYonedaEquiv_comp, a, Equiv.apply_symm_apply]
      using congrArg (GrothendieckTopology.uliftYonedaEquiv.{u + 1} J) hl
  letI := hf
  infer_instance

/-- The canonical atlas map equalizes the two limiting relation projections. -/
theorem limitAtlasToSheafLimit_equalizes :
    limitRelationFst D i0 P ≫ limitAtlasToSheafLimit D i0 P =
      limitRelationSnd D i0 P ≫ limitAtlasToSheafLimit D i0 P :=
  (limitRelation_isKernelPair D i0 P).w

/-- The comparison from the limiting quotient to the sheaf limit. -/
def quotientToSheafLimit :
    limitQuotient D i0 P ⟶ sheafLimit D :=
  coequalizer.desc (limitAtlasToSheafLimit D i0 P)
    (limitAtlasToSheafLimit_equalizes D i0 P)

/-- The comparison factors the quotient map through the atlas map. -/
theorem quotientToSheafLimit_spec :
    limitQuotientMap D i0 P ≫ quotientToSheafLimit D i0 P =
      limitAtlasToSheafLimit D i0 P :=
  coequalizer.π_desc _ _

/-- The comparison has the expected projection at every stage. -/
theorem quotientToSheafLimit_π (i : OrderDual I) :
    limitQuotientMap D i0 P ≫ quotientToSheafLimit D i0 P ≫ sheafLimit_π D i =
      coneFromLimitAtlas_π D i0 P i := by
  rw [← Category.assoc, quotientToSheafLimit_spec]
  exact limit.lift_π (coneFromLimitAtlas D i0 P) i

/-- The comparison from the quotient of the limiting atlas to the sheaf limit is an isomorphism. -/
theorem quotientToSheafLimit_isIso
    [h_affine : ∀ {i i' : I} (h : i ≤ i'), AlgebraicSpace.Affine (D.map (homOfLE h))] :
    IsIso (quotientToSheafLimit D i0 P) := by
  letI := limitAtlasToSheafLimit_epi D i0 P
  exact (IsColimit.nonempty_isColimit_iff_isIso_desc
    (colimit.isColimit (parallelPair (limitRelationFst D i0 P)
      (limitRelationSnd D i0 P)))).mp
    ⟨(limitRelation_isKernelPair D i0 P).toCoequalizer
      (regularEpiOfEpi (limitAtlasToSheafLimit D i0 P))⟩


namespace Atlas.AffineBase

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

attribute [local instance] IsCofiltered.isConnected

variable [AlgebraicGeometry.IsAffine P.U.left]
variable [∀ {i j : OrderDual I} (f : i ⟶ j), Affine (D.map f)]

/-- The affine stage diagram admits a genuine scheme limit: its underlying
cone is constructed as `Spec` of the colimit of the rings of global sections.
The connected over-category construction supplies the structure map to `S`. -/
instance atlasDiagram_hasLimit : HasLimit (atlasDiagram D i0 P) := by
  let F := atlasDiagram D i0 P ⋙ Over.forget S
  letI : ∀ i, AlgebraicGeometry.IsAffine (F.obj i) := fun i => stageScheme_isAffine D i0 P i
  letI : HasLimit F := HasLimit.mk
    { cone := Scheme.Limit.DirectedAffine.cone F
      isLimit := Scheme.Limit.DirectedAffine.cone_isLimit F }
  exact hasLimit_of_created (atlasDiagram D i0 P) (Over.forget S)

/-- The actual limiting atlas cone over `S`, constructed from affine schemes. -/
def atlasCone : Cone (atlasDiagram D i0 P) := limit.cone _

/-- The atlas cone has the scheme-limit universal property. -/
def atlasConeIsLimit : IsLimit (atlasCone D i0 P) := limit.isLimit _


/-- The actual affine atlas cone gives the required bijection of scheme points. -/
theorem atlasConePoints_bijective :
    Function.Bijective (PointPresentation.schemeConePoints (atlasDiagram D i0 P)
      (atlasCone D i0 P)) := by
  letI {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
      IsAffineHom (((atlasDiagram D i0 P).map f).left) :=
    @isAffineHom_of_isAffine _ _ _ (stageScheme_isAffine D i0 P i)
      (stageScheme_isAffine D i0 P j)
  exact PointPresentation.bijective_schemeConePoints _ _ (atlasConeIsLimit D i0 P)

/-- The same limiting atlas comparison on algebraic-space points. -/
theorem atlasSpaceConePoints_bijective :
    Function.Bijective (PointPresentation.spaceConePoints (atlasDiagram D i0 P)
      (atlasCone D i0 P)) :=
  PointPresentation.bijective_spaceConePoints_of_scheme _ _ (atlasConePoints_bijective D i0 P)


set_option backward.isDefEq.respectTransparency false in
/-- The atlas cone maps to every algebraic-space stage on the tail. -/
def atlasConeToStage (cU : Cone (atlasDiagram D i0 P)) (i : Tail i0) :
    ofOver cU.pt ⟶ D.obj (OrderDual.toDual i.1) :=
  (yoneda.map (cU.π.app (OrderDual.toDual i)) ≫ stageAtlas D i0 P (OrderDual.toDual i) :
    yoneda.obj cU.pt ⟶ (D.obj (OrderDual.toDual i.1)).functorOfPoints)

set_option backward.isDefEq.respectTransparency false in
/-- These maps form the canonical cone on the tail. -/
theorem atlasConeToStage_naturality (cU : Cone (atlasDiagram D i0 P))
    {i j : Tail i0} (h : j ≤ i) :
    atlasConeToStage D i0 P cU i ≫ D.map (homOfLE h) =
      atlasConeToStage D i0 P cU j := by
  unfold atlasConeToStage
  change (yoneda.map (cU.π.app _) ≫ stageAtlas D i0 P _) ≫ D.map _ = _
  have e := stageHom_fst D i0 P (i := OrderDual.toDual i) (j := OrderDual.toDual j)
    (homOfLE h : OrderDual.toDual i ⟶ OrderDual.toDual j)
  rw [Category.assoc, ← e, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun k => yoneda.map k ≫ stageAtlas D i0 P (OrderDual.toDual j))
    (cU.w (homOfLE h : OrderDual.toDual i ⟶ OrderDual.toDual j))

/-- A component at any index is computed using an actual upper bound in the tail. -/
def atlasConeToDComponent (cU : Cone (atlasDiagram D i0 P)) (j : OrderDual I) :
    ofOver cU.pt ⟶ D.obj j :=
  atlasConeToStage D i0 P cU
      ⟨directedBound i0 (OrderDual.ofDual j), directedBound_le_left _ _⟩ ≫
    D.map (homOfLE (directedBound_le_right i0 (OrderDual.ofDual j)))

set_option backward.isDefEq.respectTransparency false in
/-- The extension is independent of the upper bound used to compute it. -/
theorem atlasConeToDComponent_eq (cU : Cone (atlasDiagram D i0 P))
    (j : OrderDual I) (i : Tail i0) (hji : OrderDual.ofDual j ≤ i.1) :
    atlasConeToDComponent D i0 P cU j =
      atlasConeToStage D i0 P cU i ≫ D.map (homOfLE hji) := by
  let k : Tail i0 := ⟨directedBound i0 (OrderDual.ofDual j), directedBound_le_left _ _⟩
  let b : Tail i0 := ⟨directedBound k.1 i.1,
    le_trans k.2 (directedBound_le_left k.1 i.1)⟩
  have h₁ := atlasConeToStage_naturality D i0 P cU
    (i := b) (j := k) (directedBound_le_left k.1 i.1)
  have h₂ := atlasConeToStage_naturality D i0 P cU
    (i := b) (j := i) (directedBound_le_right k.1 i.1)
  change atlasConeToStage D i0 P cU k ≫ _ = _
  rw [← h₁, ← h₂]
  simp only [Category.assoc, ← D.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The geometric scheme cone induces a cone on the entire algebraic-space system. -/
def atlasConeToD (cU : Cone (atlasDiagram D i0 P)) : Cone D where
  pt := ofOver cU.pt
  π :=
    { app := atlasConeToDComponent D i0 P cU
      naturality := by
        intro j j' f
        change atlasConeToDComponent D i0 P cU j' =
          atlasConeToDComponent D i0 P cU j ≫ D.map f
        rw [atlasConeToDComponent_eq D i0 P cU j'
          ⟨directedBound i0 (OrderDual.ofDual j), directedBound_le_left _ _⟩
          (le_trans (leOfHom f) (directedBound_le_right _ _))]
        dsimp only [atlasConeToDComponent]
        simp only [Category.assoc, ← D.map_comp]
        rfl }

/-- The canonical map to any supplied algebraic-space limit cone. The data is
its universal-property lift, without choosing an isomorphism of cone points. -/
def atlasToLimit (c : Cone D) (hc : IsLimit c) :
    ofOver (atlasCone D i0 P).pt ⟶ c.pt :=
  hc.lift (atlasConeToD D i0 P (atlasCone D i0 P))

/-- The canonical comparison has the prescribed projections at every index. -/
theorem atlasToLimit_π (c : Cone D) (hc : IsLimit c) (j : OrderDual I) :
    atlasToLimit D i0 P c hc ≫ c.π.app j =
      atlasConeToDComponent D i0 P (atlasCone D i0 P) j :=
  hc.fac _ j

set_option backward.isDefEq.respectTransparency false in
/-- On the tail, the comparison square is the actual atlas projection square. -/
theorem atlasToLimit_π_tail (c : Cone D) (hc : IsLimit c) (i : Tail i0) :
    atlasToLimit D i0 P c hc ≫ c.π.app (OrderDual.toDual i.1) =
      atlasConeToStage D i0 P (atlasCone D i0 P) i := by
  rw [atlasToLimit_π]
  have h := atlasConeToDComponent_eq D i0 P (atlasCone D i0 P)
    (OrderDual.toDual i.1) i le_rfl
  exact h.trans (by simp only [homOfLE_refl, D.map_id, Category.comp_id])

/-- The point comparison commutes with every tail-stage projection of any
specified algebraic-space limit cone. -/
theorem atlasPointsToLimit_commutes (c : Cone D) (hc : IsLimit c)
    (x : Points (ofOver (atlasCone D i0 P).pt)) (i : Tail i0) :
    Points.map (c.π.app (OrderDual.toDual i.1))
        (Points.map (atlasToLimit D i0 P c hc) x) =
      Points.map (stageAtlas D i0 P (OrderDual.toDual i))
        ((PointPresentation.spaceConePoints (atlasDiagram D i0 P)
          (atlasCone D i0 P) x).val (OrderDual.toDual i)) := by
  rw [← Points.map_comp]
  have h := congrArg (fun k => Points.map k x) (atlasToLimit_π_tail D i0 P c hc i)
  refine h.trans ?_
  rw [PointPresentation.spaceConePoints_apply, ← Points.map_comp]
  rfl


/-- The base stage in the tail. -/
abbrev baseIndex : OrderDual (Tail i0) := OrderDual.toDual ⟨i0, le_rfl⟩

/-- The scheme atlas diagram, retaining its natural map to the base atlas. -/
def atlasOverBase : OrderDual (Tail i0) ⥤ Over P.U where
  obj i := Over.mk (stageSnd D i0 P i)
  map f := Over.homMk (stageHom D i0 P f) (stageHom_snd D i0 P f)
  map_id i := Over.OverMorphism.ext (stageHom_id D i0 P i)
  map_comp f g := Over.OverMorphism.ext (stageHom_comp D i0 P f g)

/-- The atlas limit has the natural projection to the original atlas. -/
def atlasBaseProjection : (atlasCone D i0 P).pt ⟶ P.U :=
  (atlasCone D i0 P).π.app (baseIndex i0) ≫ stageSnd D i0 P (baseIndex i0)

/-- The constructed atlas over any given space limit represents its pullback
along the original atlas. This characterizes the chosen geometric comparison. -/
theorem atlasToLimit_isPullback (c : Cone D) (hc : IsLimit c) :
    IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) (atlasToLimit D i0 P c hc :
      (ofOver (atlasCone D i0 P).pt).functorOfPoints ⟶ c.pt.functorOfPoints)
      (yoneda.map (atlasBaseProjection D i0 P))
      (c.π.app (OrderDual.toDual i0) : c.pt.functorOfPoints ⟶
        (D.obj (OrderDual.toDual i0)).functorOfPoints) P.atlas := by
  let A := atlasCone D i0 P
  let b : Tail i0 := ⟨i0, le_rfl⟩
  let π (i : OrderDual I) : c.pt.functorOfPoints ⟶ (D.obj i).functorOfPoints := c.π.app i
  let a : yoneda.obj A.pt ⟶ c.pt.functorOfPoints := atlasToLimit D i0 P c hc
  have hA : IsLimit (yoneda.mapCone A) := isLimitOfPreserves yoneda (atlasConeIsLimit D i0 P)
  have hX := isLimit_forgetToPresheaf_mapCone hc
  have hbase (i : OrderDual (Tail i0)) :
      A.π.app i ≫ stageSnd D i0 P i = atlasBaseProjection D i0 P := by
    change (A.π.app i ≫ stageSnd D i0 P i : A.pt ⟶ P.U) =
      A.π.app (OrderDual.toDual b) ≫ stageSnd D i0 P (OrderDual.toDual b)
    have h := congrArg (fun k => k ≫ stageSnd D i0 P (OrderDual.toDual b))
      (A.w (homOfLE i.2 : i ⟶ OrderDual.toDual b))
    simpa only [atlasDiagram, Category.assoc, stageHom_snd] using h
  have ha (i : Tail i0) : a ≫ π (OrderDual.toDual i.1) =
      yoneda.map (A.π.app (OrderDual.toDual i)) ≫ stageAtlas D i0 P (OrderDual.toDual i) :=
    atlasToLimit_π_tail D i0 P c hc i
  have w : a ≫ π (OrderDual.toDual i0) = yoneda.map (atlasBaseProjection D i0 P) ≫ P.atlas := by
    rw [ha b]
    have hw := (stage_isPullback D i0 P (OrderDual.toDual b)).w
    change stageAtlas D i0 P (OrderDual.toDual b) ≫ D.map (𝟙 (OrderDual.toDual i0)) = _ at hw
    have hid : (D.map (𝟙 (OrderDual.toDual i0)) :
        (D.obj (OrderDual.toDual i0)).functorOfPoints ⟶
          (D.obj (OrderDual.toDual i0)).functorOfPoints) = 𝟙 _ := D.map_id _
    have hw' := (congrArg (fun k : (D.obj (OrderDual.toDual i0)).functorOfPoints ⟶
        (D.obj (OrderDual.toDual i0)).functorOfPoints =>
      stageAtlas D i0 P (OrderDual.toDual b) ≫ k) hid).symm.trans hw
    have hw'' : stageAtlas D i0 P (OrderDual.toDual b) = _ :=
      (Category.comp_id _).symm.trans hw'
    rw [hw'', ← Category.assoc, ← CategoryTheory.Functor.map_comp, hbase]
  let atStage (t : PullbackCone (π (OrderDual.toDual i0)) P.atlas)
      (i : OrderDual (Tail i0)) : t.pt ⟶ yoneda.obj (stageScheme D i0 P i) :=
    (stage_isPullback D i0 P i).lift (t.fst ≫ π (OrderDual.toDual i.1)) t.snd (by
      rw [Category.assoc]
      have h := c.w (homOfLE i.2 : OrderDual.toDual i.1 ⟶ OrderDual.toDual i0)
      change π (OrderDual.toDual i.1) ≫ D.map (homOfLE i.2) = π (OrderDual.toDual i0) at h
      rw [h]
      exact t.condition)
  have atStage_fst (t) (i) : atStage t i ≫ stageAtlas D i0 P i =
      t.fst ≫ π (OrderDual.toDual i.1) := IsPullback.lift_fst _ _ _ _
  have atStage_snd (t) (i) : atStage t i ≫ yoneda.map (stageSnd D i0 P i) = t.snd :=
    IsPullback.lift_snd _ _ _ _
  let toA (t : PullbackCone (π (OrderDual.toDual i0)) P.atlas) :
      Cone (atlasDiagram D i0 P ⋙ yoneda) :=
    { pt := t.pt
      π :=
        { app := atStage t
          naturality := by
            intro i j f
            change atStage t j = atStage t i ≫ yoneda.map (stageHom D i0 P f)
            apply (stage_isPullback D i0 P j).hom_ext
            · calc
                atStage t j ≫ stageAtlas D i0 P j = t.fst ≫ π (OrderDual.toDual j.1) :=
                  atStage_fst t j
                _ = (t.fst ≫ π (OrderDual.toDual i.1)) ≫ D.map (homOfLE (leOfHom f)) := by
                  rw [Category.assoc]
                  exact congrArg (fun k : c.pt.functorOfPoints ⟶
                    (D.obj (OrderDual.toDual j.1)).functorOfPoints => t.fst ≫ k)
                    (c.w (homOfLE (leOfHom f) : OrderDual.toDual i.1 ⟶ OrderDual.toDual j.1)).symm
                _ = (atStage t i ≫ stageAtlas D i0 P i) ≫ D.map (homOfLE (leOfHom f)) :=
                  congrArg (fun k : t.pt ⟶ (D.obj (OrderDual.toDual i.1)).functorOfPoints =>
                    k ≫ (D.map (homOfLE (leOfHom f)) :
                      (D.obj (OrderDual.toDual i.1)).functorOfPoints ⟶
                        (D.obj (OrderDual.toDual j.1)).functorOfPoints)) (atStage_fst t i).symm
                _ = (atStage t i ≫ yoneda.map (stageHom D i0 P f)) ≫ stageAtlas D i0 P j := by
                  exact (Category.assoc _ _ _).trans
                    ((congrArg (fun k : yoneda.obj (stageScheme D i0 P i) ⟶
                        (D.obj (OrderDual.toDual j.1)).functorOfPoints => atStage t i ≫ k)
                      (stageHom_fst D i0 P f).symm).trans (Category.assoc _ _ _).symm)
            · rw [Category.assoc, ← CategoryTheory.Functor.map_comp, stageHom_snd,
                atStage_snd, atStage_snd] } }
  let lift (t : PullbackCone (π (OrderDual.toDual i0)) P.atlas) : t.pt ⟶ yoneda.obj A.pt :=
    hA.lift (toA t)
  have lift_π (t) (i) : lift t ≫ yoneda.map (A.π.app i) = atStage t i := hA.fac (toA t) i
  have lift_fst (t) : lift t ≫ a = t.fst := by
    apply hX.hom_ext
    intro j
    change (lift t ≫ a) ≫ π j = t.fst ≫ π j
    rw [Category.assoc]
    have hp : a ≫ π j = atlasConeToDComponent D i0 P A j := atlasToLimit_π D i0 P c hc j
    rw [hp]
    let k : Tail i0 := ⟨directedBound i0 (OrderDual.ofDual j), directedBound_le_left _ _⟩
    change lift t ≫ (yoneda.map (A.π.app (OrderDual.toDual k)) ≫
      stageAtlas D i0 P (OrderDual.toDual k)) ≫ D.map _ = _
    rw [← Category.assoc, ← Category.assoc, lift_π, atStage_fst, Category.assoc]
    exact congrArg (fun h : c.pt.functorOfPoints ⟶ (D.obj j).functorOfPoints => t.fst ≫ h)
      (c.w (homOfLE (directedBound_le_right i0 (OrderDual.ofDual j)) :
        OrderDual.toDual k.1 ⟶ j))
  have lift_snd (t) : lift t ≫ yoneda.map (atlasBaseProjection D i0 P) = t.snd := by
    rw [← hbase (OrderDual.toDual b), CategoryTheory.Functor.map_comp,
      ← Category.assoc, lift_π, atStage_snd]
  change IsPullback a (yoneda.map (atlasBaseProjection D i0 P)) (π (OrderDual.toDual i0)) P.atlas
  apply IsPullback.of_isLimit (c := PullbackCone.mk a (yoneda.map (atlasBaseProjection D i0 P)) w)
  refine PullbackCone.IsLimit.mk w lift lift_fst lift_snd ?_
  intro t m hm₁ hm₂
  apply hA.hom_ext
  intro i
  change m ≫ yoneda.map (A.π.app i) = lift t ≫ yoneda.map (A.π.app i)
  rw [lift_π]
  apply (stage_isPullback D i0 P i).hom_ext
  · have hi : a ≫ π (OrderDual.toDual i.1) =
        yoneda.map (A.π.app i) ≫ stageAtlas D i0 P i := ha (OrderDual.ofDual i)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k : yoneda.obj A.pt ⟶
          (D.obj (OrderDual.toDual i.1)).functorOfPoints => m ≫ k) hi.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun k : t.pt ⟶ c.pt.functorOfPoints => k ≫ π (OrderDual.toDual i.1)) hm₁).trans
            (atStage_fst t i).symm)))
  · rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hbase, hm₂, atStage_snd]


/-- All tail projections give the same map to the base atlas. -/
theorem atlasBaseProjection_fac (i : OrderDual (Tail i0)) :
    (atlasCone D i0 P).π.app i ≫ stageSnd D i0 P i = atlasBaseProjection D i0 P := by
  change ((atlasCone D i0 P).π.app i ≫ stageSnd D i0 P i :
    (atlasCone D i0 P).pt ⟶ P.U) =
      (atlasCone D i0 P).π.app (baseIndex i0) ≫ stageSnd D i0 P (baseIndex i0)
  have h := congrArg (fun k => k ≫ stageSnd D i0 P (baseIndex i0))
    ((atlasCone D i0 P).w (homOfLE i.2 : i ⟶ baseIndex i0))
  simpa only [atlasDiagram, Category.assoc, stageHom_snd] using h

/-- The actual atlas limit cone in schemes over the base atlas. -/
def atlasBaseCone : Cone (atlasOverBase D i0 P) where
  pt := Over.mk (atlasBaseProjection D i0 P)
  π :=
    { app i := Over.homMk ((atlasCone D i0 P).π.app i) (atlasBaseProjection_fac D i0 P i)
      naturality := by
        intro i j f
        apply Over.OverMorphism.ext
        change 𝟙 _ ≫ (atlasCone D i0 P).π.app j =
          (atlasCone D i0 P).π.app i ≫ (atlasDiagram D i0 P).map f
        simpa only [Category.id_comp] using ((atlasCone D i0 P).w f).symm }

/-- Forgetting the structure map recovers the genuine atlas limit. -/
def atlasBaseConeIsLimit : IsLimit (atlasBaseCone D i0 P) :=
  isLimitOfReflects (Over.forget P.U) (atlasConeIsLimit D i0 P)

/-- The relation diagram as the actual base change `U_i ×_{U_0} R_0`.
This construction works even when the relation schemes are not affine. -/
def baseRelationDiagram : OrderDual (Tail i0) ⥤ Over S :=
  atlasOverBase D i0 P ⋙ Over.pullback P.R.t ⋙ Over.forget P.R.left

/-- The relation limit is the finite scheme pullback `U ×_{U_0} R_0`. -/
def baseRelationCone : Cone (baseRelationDiagram D i0 P) :=
  (Over.forget P.R.left).mapCone ((Over.pullback P.R.t).mapCone (atlasBaseCone D i0 P))

/-- Base change is a right adjoint, so the explicit relation cone is limiting. -/
def baseRelationConeIsLimit : IsLimit (baseRelationCone D i0 P) :=
  isLimitOfPreserves (Over.forget P.R.left)
    (isLimitOfPreserves (Over.pullback P.R.t) (atlasBaseConeIsLimit D i0 P))

/-- The first stage relation projection. -/
def baseRelationFst (i : OrderDual (Tail i0)) :
    (baseRelationDiagram D i0 P).obj i ⟶ stageScheme D i0 P i :=
  pullback.fst (stageSnd D i0 P i) P.R.t

/-- First projections commute with the base-change diagram transitions. -/
@[reassoc (attr := simp)] theorem baseRelationFst_naturality
    {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    (baseRelationDiagram D i0 P).map f ≫ baseRelationFst D i0 P j =
      baseRelationFst D i0 P i ≫ stageHom D i0 P f := by
  simp [baseRelationDiagram, atlasOverBase, baseRelationFst, Over.pullback]

/-- First projections form a natural transformation of actual scheme diagrams. -/
def baseRelationDiagramFst : baseRelationDiagram D i0 P ⟶ atlasDiagram D i0 P where
  app := baseRelationFst D i0 P
  naturality := fun _ _ f => baseRelationFst_naturality D i0 P f

/-- The equation constructing the second projection uses the original kernel pair. -/
theorem baseRelationSnd_w (i : OrderDual (Tail i0)) :
    (yoneda.map (baseRelationFst D i0 P i) ≫ stageAtlas D i0 P i) ≫
        D.map (homOfLE i.2) =
      yoneda.map (pullback.snd (stageSnd D i0 P i) P.R.t ≫ P.R.s) ≫ P.atlas := by
  rw [Category.assoc, (stage_isPullback D i0 P i).w, ← Category.assoc, ← Functor.map_comp]
  change yoneda.map (pullback.fst (stageSnd D i0 P i) P.R.t ≫ stageSnd D i0 P i) ≫ _ = _
  rw [pullback.condition]
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg (fun k : yoneda.obj P.R.left ⟶
      (D.obj (OrderDual.toDual i0)).functorOfPoints =>
      yoneda.map (pullback.snd (stageSnd D i0 P i) P.R.t) ≫ k) P.isKernelPair.w

/-- The second stage relation projection is an explicit pullback lift. -/
def baseRelationSnd (i : OrderDual (Tail i0)) :
    (baseRelationDiagram D i0 P).obj i ⟶ stageScheme D i0 P i :=
  Yoneda.fullyFaithful.preimage
    (pullback.lift (yoneda.map (baseRelationFst D i0 P i) ≫ stageAtlas D i0 P i)
      (yoneda.map (pullback.snd (stageSnd D i0 P i) P.R.t ≫ P.R.s))
      (baseRelationSnd_w D i0 P i) ≫ (stageIso D i0 P i).inv)

/-- Both explicit projections have the same image in the algebraic-space stage. -/
theorem baseRelation_condition (i : OrderDual (Tail i0)) :
    yoneda.map (baseRelationFst D i0 P i) ≫ stageAtlas D i0 P i =
      yoneda.map (baseRelationSnd D i0 P i) ≫ stageAtlas D i0 P i := by
  simp [baseRelationSnd, stageAtlas, Category.assoc, Iso.inv_hom_id_assoc]

/-- Readout of the second projection in the algebraic-space stage. -/
@[reassoc (attr := simp)] theorem baseRelationSnd_fst (i : OrderDual (Tail i0)) :
    yoneda.map (baseRelationSnd D i0 P i) ≫ stageAtlas D i0 P i =
      yoneda.map (baseRelationFst D i0 P i) ≫ stageAtlas D i0 P i :=
  (baseRelation_condition D i0 P i).symm

/-- Readout of the second projection in the original atlas. -/
@[reassoc (attr := simp)] theorem baseRelationSnd_snd (i : OrderDual (Tail i0)) :
    baseRelationSnd D i0 P i ≫ stageSnd D i0 P i =
      pullback.snd (stageSnd D i0 P i) P.R.t ≫ P.R.s := by
  apply yoneda.map_injective
  simp [baseRelationSnd, stageSnd_map, Category.assoc, Iso.inv_hom_id_assoc]

/-- Pasting the two actual pullback squares identifies the base-change relation
with the stage kernel pair. -/
theorem baseRelation_isKernelPair (i : OrderDual (Tail i0)) :
    IsKernelPair (stageAtlas D i0 P i) (yoneda.map (baseRelationFst D i0 P i))
      (yoneda.map (baseRelationSnd D i0 P i)) := by
  have hpb := (IsPullback.of_hasPullback (stageSnd D i0 P i) P.R.t).flip.map yoneda
  have ho := hpb.paste_horiz P.isKernelPair.flip
  have ho' : IsPullback
      (yoneda.map (baseRelationSnd D i0 P i) ≫ yoneda.map (stageSnd D i0 P i))
      (yoneda.map (baseRelationFst D i0 P i)) P.atlas
      (stageAtlas D i0 P i ≫ D.map (homOfLE i.2)) := by
    rw [← CategoryTheory.Functor.map_comp, baseRelationSnd_snd,
      CategoryTheory.Functor.map_comp, (stage_isPullback D i0 P i).w]
    exact ho
  exact (ho'.of_right (baseRelation_condition D i0 P i).symm
    (stage_isPullback D i0 P i).flip).flip

/-- The explicit second projections are compatible with the stage transitions. -/
theorem baseRelationSnd_naturality {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    (baseRelationDiagram D i0 P).map f ≫ baseRelationSnd D i0 P j =
      baseRelationSnd D i0 P i ≫ stageHom D i0 P f := by
  apply stage_hom_ext D i0 P
  · simp only [Functor.map_comp, Category.assoc, baseRelationSnd_fst,
      baseRelationSnd_fst_assoc, stageHom_fst, stageHom_fst_assoc]
    rw [← Category.assoc, ← Functor.map_comp, baseRelationFst_naturality,
      Functor.map_comp, Category.assoc, stageHom_fst]
  · simp only [Category.assoc, baseRelationSnd_snd, stageHom_snd]
    simp [baseRelationDiagram, atlasOverBase, Over.pullback, Category.assoc]

/-- The second projections form a natural transformation of actual scheme diagrams. -/
def baseRelationDiagramSnd : baseRelationDiagram D i0 P ⟶ atlasDiagram D i0 P where
  app := baseRelationSnd D i0 P
  naturality := fun _ _ f => baseRelationSnd_naturality D i0 P f

/-- The two actual relation constructions are canonically isomorphic by their
proved pullback universal properties; no arbitrary isomorphism is supplied. -/
def baseRelationIso (i : OrderDual (Tail i0)) :
    (baseRelationDiagram D i0 P).obj i ≅ relationScheme D i0 P i :=
  Yoneda.fullyFaithful.preimageIso
    ((baseRelation_isKernelPair D i0 P i).isoIsPullback _ _ (relation_isKernelPair D i0 P i))

@[reassoc (attr := simp)] theorem baseRelationIso_hom_fst (i : OrderDual (Tail i0)) :
    (baseRelationIso D i0 P i).hom ≫ relationFst D i0 P i =
      baseRelationFst D i0 P i := by
  apply yoneda.map_injective
  simpa [baseRelationIso] using
    (baseRelation_isKernelPair D i0 P i).isoIsPullback_hom_fst (relation_isKernelPair D i0 P i)

@[reassoc (attr := simp)] theorem baseRelationIso_hom_snd (i : OrderDual (Tail i0)) :
    (baseRelationIso D i0 P i).hom ≫ relationSnd D i0 P i =
      baseRelationSnd D i0 P i := by
  apply yoneda.map_injective
  simpa [baseRelationIso] using
    (baseRelation_isKernelPair D i0 P i).isoIsPullback_hom_snd (relation_isKernelPair D i0 P i)

/-- The canonical relation identifications commute with every transition. -/
def baseRelationDiagramIso : baseRelationDiagram D i0 P ≅ relationDiagram D i0 P :=
  NatIso.ofComponents (baseRelationIso D i0 P) (by
    intro i j f
    apply relation_hom_ext D i0 P
    · simp [Category.assoc, relationDiagram]
    · simp [Category.assoc, relationDiagram, baseRelationSnd_naturality])

/-- The scheme limit cone for the original represented kernel-pair diagram. -/
def relationCone : Cone (relationDiagram D i0 P) :=
  (Cone.postcompose (baseRelationDiagramIso D i0 P).hom).obj (baseRelationCone D i0 P)

/-- Its universal property comes from the actual finite-pullback limit. -/
def relationConeIsLimit : IsLimit (relationCone D i0 P) :=
  (IsLimit.postcomposeHomEquiv (baseRelationDiagramIso D i0 P)
    (baseRelationCone D i0 P)).symm (baseRelationConeIsLimit D i0 P)

/-- The first limiting relation projection is the actual finite-pullback projection. -/
def baseRelationLimitFst : (baseRelationCone D i0 P).pt ⟶ (atlasCone D i0 P).pt :=
  pullback.fst (atlasBaseProjection D i0 P) P.R.t

/-- The first limiting projection has the prescribed stage projections. -/
theorem baseRelationLimitFst_π (i : OrderDual (Tail i0)) :
    baseRelationLimitFst D i0 P ≫ (atlasCone D i0 P).π.app i =
      (baseRelationCone D i0 P).π.app i ≫ baseRelationFst D i0 P i := by
  change _ = pullback.lift _ _ _ ≫ pullback.fst _ _
  exact (pullback.lift_fst _ _ _).symm

/-- The second limiting projection is the lift of the actual compatible stage maps. -/
def baseRelationLimitSnd : (baseRelationCone D i0 P).pt ⟶ (atlasCone D i0 P).pt :=
  (atlasConeIsLimit D i0 P).lift
    ((Cone.postcompose (baseRelationDiagramSnd D i0 P)).obj (baseRelationCone D i0 P))

/-- The second limiting projection has the prescribed stage projections. -/
theorem baseRelationLimitSnd_π (i : OrderDual (Tail i0)) :
    baseRelationLimitSnd D i0 P ≫ (atlasCone D i0 P).π.app i =
      (baseRelationCone D i0 P).π.app i ≫ baseRelationSnd D i0 P i :=
  (atlasConeIsLimit D i0 P).fac _ i

/-- Relation transitions are base changes of affine atlas transitions. -/
theorem baseRelation_transition_affine {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    IsAffineHom (((baseRelationDiagram D i0 P).map f).left) := by
  have hsnd : (baseRelationDiagram D i0 P).map f ≫
      pullback.snd (stageSnd D i0 P j) P.R.t =
      pullback.snd (stageSnd D i0 P i) P.R.t := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    exact pullback.lift_snd _ _ _
  have ho : IsPullback
      ((baseRelationDiagram D i0 P).map f ≫ pullback.snd (stageSnd D i0 P j) P.R.t)
      (baseRelationFst D i0 P i) P.R.t
      (stageHom D i0 P f ≫ stageSnd D i0 P j) := by
    rw [hsnd, stageHom_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  have hsq := ho.of_right (baseRelationFst_naturality D i0 P f)
    (IsPullback.of_hasPullback (stageSnd D i0 P j) P.R.t).flip
  exact MorphismProperty.of_isPullback (hsq.flip.map (Over.forget S))
    (@isAffineHom_of_isAffine _ _ _ (stageScheme_isAffine D i0 P i)
      (stageScheme_isAffine D i0 P j))

/-- The actual relation limit cone gives a surjection on compatible point families. -/
theorem baseRelationConePoints_surjective :
    Function.Surjective (PointPresentation.schemeConePoints (baseRelationDiagram D i0 P)
      (baseRelationCone D i0 P)) := by
  letI {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
      IsAffineHom (((baseRelationDiagram D i0 P).map f).left) :=
    baseRelation_transition_affine D i0 P f
  exact (PointPresentation.bijective_schemeConePoints _ _
    (baseRelationConeIsLimit D i0 P)).surjective

/-- The two limiting relation projections agree over every supplied space limit cone. -/
theorem baseRelation_toLimit_eq (c : Cone D) (hc : IsLimit c) :
    ofOverMap (baseRelationLimitFst D i0 P) ≫ atlasToLimit D i0 P c hc =
      ofOverMap (baseRelationLimitSnd D i0 P) ≫ atlasToLimit D i0 P c hc := by
  have htail (i : Tail i0) :
      (yoneda.map (baseRelationLimitFst D i0 P) :
        ofOver (baseRelationCone D i0 P).pt ⟶ ofOver (atlasCone D i0 P).pt) ≫
          atlasConeToStage D i0 P (atlasCone D i0 P) i =
      yoneda.map (baseRelationLimitSnd D i0 P) ≫
        atlasConeToStage D i0 P (atlasCone D i0 P) i := by
    change (yoneda.map (baseRelationLimitFst D i0 P) ≫
        yoneda.map ((atlasCone D i0 P).π.app (OrderDual.toDual i))) ≫
          stageAtlas D i0 P (OrderDual.toDual i) =
      (yoneda.map (baseRelationLimitSnd D i0 P) ≫
        yoneda.map ((atlasCone D i0 P).π.app (OrderDual.toDual i))) ≫
          stageAtlas D i0 P (OrderDual.toDual i)
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      baseRelationLimitFst_π, baseRelationLimitSnd_π]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    exact congrArg (fun k => yoneda.map ((baseRelationCone D i0 P).π.app
      (OrderDual.toDual i)) ≫ k) (baseRelation_condition D i0 P (OrderDual.toDual i))
  apply hc.hom_ext (W := ofOver (baseRelationCone D i0 P).pt)
  intro j
  rw [Category.assoc, atlasToLimit_π, Category.assoc, atlasToLimit_π]
  unfold atlasConeToDComponent
  exact congrArg
    (fun k : ofOver (baseRelationCone D i0 P).pt ⟶
      D.obj (OrderDual.toDual (directedBound i0 (OrderDual.ofDual j))) =>
        k ≫ D.map (homOfLE (directedBound_le_right i0 (OrderDual.ofDual j)) :
          OrderDual.toDual (directedBound i0 (OrderDual.ofDual j)) ⟶ j))
    (htail ⟨directedBound i0 (OrderDual.ofDual j), directedBound_le_left _ _⟩)


/-- The transition maps of the represented relation diagram are affine. -/
theorem relation_transition_affine {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    IsAffineHom (((relationDiagram D i0 P).map f).left) := by
  let e := baseRelationDiagramIso D i0 P
  have h : (relationDiagram D i0 P).map f =
      (e.app i).inv ≫ (baseRelationDiagram D i0 P).map f ≫ (e.app j).hom := by
    apply (cancel_epi (e.app i).hom).1
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    change e.hom.app i ≫ (relationDiagram D i0 P).map f =
      (baseRelationDiagram D i0 P).map f ≫ e.hom.app j
    exact (e.hom.naturality f).symm
  rw [h]
  letI := baseRelation_transition_affine D i0 P f
  change IsAffineHom
    (((Over.forget S).mapIso (e.app i)).inv ≫
      ((baseRelationDiagram D i0 P).map f).left ≫ ((Over.forget S).mapIso (e.app j)).hom)
  infer_instance

/-- The actual represented relation cone supplies the required surjective point comparison. -/
theorem relationConePoints_surjective :
    Function.Surjective (PointPresentation.schemeConePoints (relationDiagram D i0 P)
      (relationCone D i0 P)) := by
  letI {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
      IsAffineHom (((relationDiagram D i0 P).map f).left) := relation_transition_affine D i0 P f
  exact (PointPresentation.bijective_schemeConePoints _ _ (relationConeIsLimit D i0 P)).surjective

/-- The scheme atlas limit, viewed as a sheaf, gives the limiting cone of the old sheaf diagram. -/
def atlasSheafCone : Cone (Atlas.atlasDiagram D i0 P) :=
  (Cone.postcompose (atlasSheafDiagramIso D i0 P).hom).obj
    ((ofOverFunctor S ⋙ toSheaf).mapCone (atlasCone D i0 P))

/-- Its universal property follows from Yoneda, universe raising, and the stage comparisons. -/
def atlasSheafConeIsLimit : IsLimit (atlasSheafCone D i0 P) :=
  (IsLimit.postcomposeHomEquiv (atlasSheafDiagramIso D i0 P) _).symm
    (isLimitOfPreserves (ofOverFunctor S ⋙ toSheaf) (atlasConeIsLimit D i0 P))

/-- The actual geometric atlas and the original sheaf atlas limit are canonically identified. -/
def atlasSheafLimitIso :
    toSheaf.obj (ofOver (atlasCone D i0 P).pt) ≅ limitAtlas D i0 P :=
  IsLimit.conePointUniqueUpToIso (atlasSheafConeIsLimit D i0 P) (limit.isLimit _)

/-- The atlas limit comparison has the original stage projections. -/
theorem atlasSheafLimitIso_π (i : OrderDual (Tail i0)) :
    (atlasSheafLimitIso D i0 P).hom ≫ limitAtlas_π D i0 P i.1 i.2 =
      toSheaf.map (ofOverMap ((atlasCone D i0 P).π.app i)) ≫ (stageToSheafIso D i0 P i).hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp (atlasSheafConeIsLimit D i0 P) (limit.isLimit _) i

/-- The scheme relation limit similarly supplies the limit cone of the old sheaf relation. -/
def relationSheafCone : Cone (Atlas.relationDiagram D i0 P) :=
  (Cone.postcompose (relationSheafDiagramIso D i0 P).hom).obj
    ((ofOverFunctor S ⋙ toSheaf).mapCone (relationCone D i0 P))

/-- The relation cone's sheaf universal property is inherited from the actual scheme limit. -/
def relationSheafConeIsLimit : IsLimit (relationSheafCone D i0 P) :=
  (IsLimit.postcomposeHomEquiv (relationSheafDiagramIso D i0 P) _).symm
    (isLimitOfPreserves (ofOverFunctor S ⋙ toSheaf) (relationConeIsLimit D i0 P))

/-- Compatibility of the actual relation limit with the original sheaf API. -/
def relationSheafLimitIso :
    toSheaf.obj (ofOver (relationCone D i0 P).pt) ≅ limitRelation D i0 P :=
  IsLimit.conePointUniqueUpToIso (relationSheafConeIsLimit D i0 P) (limit.isLimit _)


/-- The relation limit comparison has the original stage projections. -/
theorem relationSheafLimitIso_π (i : OrderDual (Tail i0)) :
    (relationSheafLimitIso D i0 P).hom ≫ limit.π (Atlas.relationDiagram D i0 P) i =
      toSheaf.map (ofOverMap ((relationCone D i0 P).π.app i)) ≫ (relationToSheafIso D i0 P i).hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp (relationSheafConeIsLimit D i0 P) (limit.isLimit _) i

/-- The geometric limit atlas is representable étale by its actual base-change square. -/
theorem atlasToLimit_etale (c : Cone D) (hc : IsLimit c) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (atlasToLimit D i0 P c hc) :=
  (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.over (@AlgebraicGeometry.Etale))).of_isPullback
      (atlasToLimit_isPullback D i0 P c hc).flip P.atlas_etale

/-- The geometric limit atlas is étale-locally surjective. Compatible lifts
are obtained by the proved pullback square, not selected from a new existence axiom. -/
theorem atlasToLimit_locallySurjective (c : Cone D) (hc : IsLimit c) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (atlasToLimit D i0 P c hc) := by
  constructor
  intro A t
  refine (Scheme.etaleTopology.over S).superset_covering ?_
    (P.atlas_locallySurjective.imageSieve_mem ((c.π.app (OrderDual.toDual i0)).app _ t))
  intro B f hf
  obtain ⟨u, hu⟩ := hf
  obtain ⟨z, hz, _⟩ := Types.exists_of_isPullback
    ((atlasToLimit_isPullback D i0 P c hc).map ((evaluation _ _).obj (Opposite.op B)))
    (c.pt.functorOfPoints.map f.op t) u (by
      change (c.π.app (OrderDual.toDual i0)).app _ (c.pt.functorOfPoints.map f.op t) = P.atlas.app _ u
      rw [hu]
      exact (c.π.app (OrderDual.toDual i0) : c.pt.functorOfPoints ⟶
        (D.obj (OrderDual.toDual i0)).functorOfPoints).naturality_apply f.op t)
  exact ⟨z, hz⟩

/-- A supplied algebraic-space limit cone has the actual scheme limit as its
atlas. The relation is obtained from the proved representable atlas kernel pair. -/
def limitPresentation (c : Cone D) (hc : IsLimit c) : Presentation c.pt :=
  Presentation.ofAtlas (atlasToLimit D i0 P c hc)
    (atlasToLimit_etale D i0 P c hc) (atlasToLimit_locallySurjective D i0 P c hc)

@[simp] theorem limitPresentation_U (c : Cone D) (hc : IsLimit c) :
    (limitPresentation D i0 P c hc).U = (atlasCone D i0 P).pt := rfl

@[simp] theorem limitPresentation_atlas (c : Cone D) (hc : IsLimit c) :
    (limitPresentation D i0 P c hc).atlas = atlasToLimit D i0 P c hc := rfl


/-- The second limiting relation projection has the specified base-atlas projection. -/
theorem baseRelationLimitSnd_base :
    baseRelationLimitSnd D i0 P ≫ atlasBaseProjection D i0 P =
      pullback.snd (atlasBaseProjection D i0 P) P.R.t ≫ P.R.s := by
  change baseRelationLimitSnd D i0 P ≫
      ((atlasCone D i0 P).π.app (baseIndex i0) ≫ stageSnd D i0 P (baseIndex i0)) = _
  rw [← Category.assoc, baseRelationLimitSnd_π, Category.assoc, baseRelationSnd_snd]
  have h : (baseRelationCone D i0 P).π.app (baseIndex i0) ≫
      pullback.snd (stageSnd D i0 P (baseIndex i0)) P.R.t =
      pullback.snd (atlasBaseProjection D i0 P) P.R.t := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    exact pullback.lift_snd _ _ _
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k => k ≫ P.R.s) h)

/-- The actual limiting relation is the kernel pair of the map to every supplied
space limit; this is the geometric identity `R = U ×_X U`. -/
theorem baseRelationLimit_isKernelPair (c : Cone D) (hc : IsLimit c) :
    IsKernelPair (C := (Over S)ᵒᵖ ⥤ Type u) (atlasToLimit D i0 P c hc)
      (yoneda.map (baseRelationLimitFst D i0 P)) (yoneda.map (baseRelationLimitSnd D i0 P)) := by
  have hpb := (IsPullback.of_hasPullback (atlasBaseProjection D i0 P) P.R.t).flip.map yoneda
  have ho := hpb.paste_horiz P.isKernelPair.flip
  have ho' : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u)
      (yoneda.map (baseRelationLimitSnd D i0 P) ≫ yoneda.map (atlasBaseProjection D i0 P))
      (yoneda.map (baseRelationLimitFst D i0 P)) P.atlas
      (atlasToLimit D i0 P c hc ≫ c.π.app (OrderDual.toDual i0)) := by
    rw [← yoneda.map_comp, baseRelationLimitSnd_base, yoneda.map_comp,
      (atlasToLimit_isPullback D i0 P c hc).w]
    exact ho
  have hw : (yoneda.map (baseRelationLimitSnd D i0 P) :
      yoneda.obj (baseRelationCone D i0 P).pt ⟶ yoneda.obj (atlasCone D i0 P).pt) ≫
        (atlasToLimit D i0 P c hc : yoneda.obj (atlasCone D i0 P).pt ⟶ c.pt.functorOfPoints) =
      yoneda.map (baseRelationLimitFst D i0 P) ≫ atlasToLimit D i0 P c hc :=
    (baseRelation_toLimit_eq D i0 P c hc).symm
  exact (ho'.of_right hw (atlasToLimit_isPullback D i0 P c hc).flip).flip

/-- The relation in the limit presentation is canonically the scheme limit of
the stage relations, via their proved common kernel-pair universal property. -/
def limitPresentationRelationIso (c : Cone D) (hc : IsLimit c) :
    (baseRelationCone D i0 P).pt ≅ (limitPresentation D i0 P c hc).R.left :=
  Yoneda.fullyFaithful.preimageIso
    ((baseRelationLimit_isKernelPair D i0 P c hc).isoIsPullback _ _
      (limitPresentation D i0 P c hc).isKernelPair)

end Atlas.AffineBase

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
