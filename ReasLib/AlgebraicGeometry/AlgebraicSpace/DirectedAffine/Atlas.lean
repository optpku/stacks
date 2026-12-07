module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor

/-!
# Stagewise sheaf atlases of a directed affine system

The stagewise atlas and its kernel-pair diagram are formed in the category of fppf sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- The cofinal tail `{ i | i0 ≤ i }` of a directed preorder. -/
abbrev Tail (i0 : I) : Type u := { i : I // i0 ≤ i }

variable {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
variable (i0 : I) (P : Presentation (D.obj (OrderDual.toDual i0)))

/-- The tail contains the base index. -/
instance instNonempty_tail : Nonempty (Tail i0) :=
  ⟨⟨i0, le_rfl⟩⟩

/-- The tail inherits directedness from the ambient preorder. -/
instance instIsDirected_tail : IsDirected (Tail i0) (· ≤ ·) where
  directed a b :=
    ⟨⟨Classical.choose (directed_of (· ≤ ·) a.1 b.1),
        le_trans a.2 (Classical.choose_spec (directed_of (· ≤ ·) a.1 b.1)).1⟩,
      (Classical.choose_spec (directed_of (· ≤ ·) a.1 b.1)).1,
      (Classical.choose_spec (directed_of (· ≤ ·) a.1 b.1)).2⟩

namespace Atlas

/-- The transition from `X_i` to the base stage, viewed as a sheaf morphism. -/
abbrev stageTransition (i : I) (hi : i0 ≤ i) :
    toSheaf.obj (D.obj (OrderDual.toDual i)) ⟶
      toSheaf.obj (D.obj (OrderDual.toDual i0)) :=
  toSheaf.map (D.map (homOfLE hi))

/-- The sheaf pullback `U_i = X_i ×_{X_i0} U_i0`. -/
def atlasStage (i : I) (hi : i0 ≤ i) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  pullback (stageTransition D i0 i hi) (atlasToSheaf P)

/-- The projection from `U_i` to the base atlas. -/
def atlasStage_snd (i : I) (hi : i0 ≤ i) :
    atlasStage D i0 P i hi ⟶
      (Scheme.fppfTopology.over S).uliftYoneda.{u + 1}.obj P.U :=
  pullback.snd (stageTransition D i0 i hi) (atlasToSheaf P)

/-- The projection from `U_i` to `X_i`. -/
def stageAtlas (i : I) (hi : i0 ≤ i) :
    atlasStage D i0 P i hi ⟶ toSheaf.obj (D.obj (OrderDual.toDual i)) :=
  pullback.fst (stageTransition D i0 i hi) (atlasToSheaf P)

set_option backward.isDefEq.respectTransparency false in
/-- The compatibility equation used to lift a stage transition. -/
theorem atlasStageHom_w {i j : I} (hi : i0 ≤ i) (hj : i0 ≤ j) (hij : j ≤ i) :
    stageAtlas D i0 P i hi ≫
        toSheaf.map (D.map (homOfLE hij)) ≫
        stageTransition D i0 j hj =
      atlasStage_snd D i0 P i hi ≫ atlasToSheaf P := by
  unfold stageTransition stageAtlas atlasStage_snd
  rw [← Functor.map_comp, ← Functor.map_comp, homOfLE_comp]
  exact pullback.condition

/-- The transition `U_i ⟶ U_j` induced by a later-to-earlier map `X_i ⟶ X_j`. -/
def atlasStageHom {i j : I} (hi : i0 ≤ i) (hj : i0 ≤ j) (hij : j ≤ i) :
    atlasStage D i0 P i hi ⟶ atlasStage D i0 P j hj :=
  pullback.lift
    (stageAtlas D i0 P i hi ≫
      toSheaf.map (D.map (homOfLE hij)))
    (atlasStage_snd D i0 P i hi)
    (atlasStageHom_w D i0 P hi hj hij)

/-- The first projection of a stage transition is the induced transition of atlases. -/
theorem atlasStageHom_fst {i j : I} (hi : i0 ≤ i) (hj : i0 ≤ j) (hij : j ≤ i) :
    atlasStageHom D i0 P hi hj hij ≫ stageAtlas D i0 P j hj =
      stageAtlas D i0 P i hi ≫
        toSheaf.map (D.map (homOfLE hij)) :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Identity maps in the stage atlas diagram are identities. -/
theorem atlasDiagram_map_id (i : OrderDual (Tail i0)) :
    atlasStageHom D i0 P i.2 i.2 le_rfl = 𝟙 (atlasStage D i0 P i.1 i.2) := by
  apply pullback.hom_ext <;>
    simp [atlasStageHom, stageAtlas, atlasStage_snd, atlasStage]

set_option backward.isDefEq.respectTransparency false in
/-- Composition in the stage atlas diagram agrees with categorical composition. -/
theorem atlasDiagram_map_comp {i j k : OrderDual (Tail i0)} (f : i ⟶ j) (g : j ⟶ k) :
    atlasStageHom D i0 P i.2 k.2 (leOfHom (f ≫ g : i ⟶ k)) =
      atlasStageHom D i0 P i.2 j.2 (leOfHom f) ≫
        atlasStageHom D i0 P j.2 k.2 (leOfHom g) := by
  apply pullback.hom_ext
  · simp only [atlasStageHom, stageAtlas, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, homOfLE_comp]
  · simp [atlasStageHom, atlasStage_snd, Category.assoc]

/-- The directed diagram of sheaf atlases on the cofinal tail. -/
def atlasDiagram : OrderDual (Tail i0) ⥤ Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) where
  obj i := atlasStage D i0 P i.1 i.2
  map {i j} f := atlasStageHom D i0 P i.2 j.2 (leOfHom f)
  map_id i := atlasDiagram_map_id D i0 P i
  map_comp f g := atlasDiagram_map_comp D i0 P f g

/-- The relation stage `R_i = U_i ×_{X_i} U_i`. -/
def relationStage (i : I) (hi : i0 ≤ i) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  pullback (stageAtlas D i0 P i hi) (stageAtlas D i0 P i hi)

/-- The first projection of the stagewise kernel pair. -/
def relationStageFst (i : I) (hi : i0 ≤ i) :
    relationStage D i0 P i hi ⟶ atlasStage D i0 P i hi :=
  pullback.fst _ _

/-- The second projection of the stagewise kernel pair. -/
def relationStageSnd (i : I) (hi : i0 ≤ i) :
    relationStage D i0 P i hi ⟶ atlasStage D i0 P i hi :=
  pullback.snd _ _

/-- The transition between stagewise kernel pairs. -/
def relationStageHom {i j : I} (hi : i0 ≤ i) (hj : i0 ≤ j) (hij : j ≤ i) :
    relationStage D i0 P i hi ⟶ relationStage D i0 P j hj :=
  pullback.map (stageAtlas D i0 P i hi) (stageAtlas D i0 P i hi)
    (stageAtlas D i0 P j hj) (stageAtlas D i0 P j hj)
    (atlasStageHom D i0 P hi hj hij) (atlasStageHom D i0 P hi hj hij)
    (toSheaf.map (D.map (homOfLE hij)))
    (atlasStageHom_fst D i0 P hi hj hij).symm
    (atlasStageHom_fst D i0 P hi hj hij).symm

set_option backward.isDefEq.respectTransparency false in
/-- Identity maps in the relation diagram are identities. -/
theorem relationDiagram_map_id (i : OrderDual (Tail i0)) :
    relationStageHom D i0 P i.2 i.2 le_rfl =
      𝟙 (relationStage D i0 P i.1 i.2) := by
  simp [relationStageHom, atlasDiagram_map_id D i0 P i, relationStage]

set_option backward.isDefEq.respectTransparency false in
/-- Composition in the relation diagram agrees with categorical composition. -/
theorem relationDiagram_map_comp {i j k : OrderDual (Tail i0)} (f : i ⟶ j) (g : j ⟶ k) :
    relationStageHom D i0 P i.2 k.2 (leOfHom (f ≫ g : i ⟶ k)) =
      relationStageHom D i0 P i.2 j.2 (leOfHom f) ≫
        relationStageHom D i0 P j.2 k.2 (leOfHom g) := by
  apply pullback.hom_ext <;>
    simp [relationStageHom, atlasDiagram_map_comp D i0 P f g, Category.assoc]

/-- The directed diagram of stagewise kernel pairs. -/
def relationDiagram : OrderDual (Tail i0) ⥤ Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) where
  obj i := relationStage D i0 P i.1 i.2
  map {i j} f := relationStageHom D i0 P i.2 j.2 (leOfHom f)
  map_id i := relationDiagram_map_id D i0 P i
  map_comp f g := relationDiagram_map_comp D i0 P f g

/-- The first kernel-pair projections commute with transitions of atlas stages. -/
theorem relationDiagramFst_naturality ⦃i j : OrderDual (Tail i0)⦄ (f : i ⟶ j) :
    (relationDiagram D i0 P).map f ≫ relationStageFst D i0 P j.1 j.2 =
      relationStageFst D i0 P i.1 i.2 ≫ (atlasDiagram D i0 P).map f :=
  pullback.lift_fst _ _ _

/-- The second kernel-pair projections commute with transitions of atlas stages. -/
theorem relationDiagramSnd_naturality ⦃i j : OrderDual (Tail i0)⦄ (f : i ⟶ j) :
    (relationDiagram D i0 P).map f ≫ relationStageSnd D i0 P j.1 j.2 =
      relationStageSnd D i0 P i.1 i.2 ≫ (atlasDiagram D i0 P).map f :=
  pullback.lift_snd _ _ _

/-- The first projection is a natural transformation of relation diagrams. -/
def relationDiagramFst : relationDiagram D i0 P ⟶ atlasDiagram D i0 P where
  app i := relationStageFst D i0 P i.1 i.2
  naturality := relationDiagramFst_naturality D i0 P

/-- The second projection is a natural transformation of relation diagrams. -/
def relationDiagramSnd : relationDiagram D i0 P ⟶ atlasDiagram D i0 P where
  app i := relationStageSnd D i0 P i.1 i.2
  naturality := relationDiagramSnd_naturality D i0 P

/-- The kernel pair of a scheme-valued atlas, represented using the actual
representable diagonal of the target. This construction does not use affine
representability or an existence theorem for affine schemes. -/
def representedRelation {X : AlgebraicSpace S} {U : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) : Over S :=
  (Functor.relativelyRepresentable.of_diag X.representableDiagonal a).pullback a

/-- First scheme projection from the represented kernel pair. -/
def representedRelationFst {X : AlgebraicSpace S} {U : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) : representedRelation a ⟶ U :=
  (Functor.relativelyRepresentable.of_diag X.representableDiagonal a).fst' a

/-- Second scheme projection from the represented kernel pair. -/
def representedRelationSnd {X : AlgebraicSpace S} {U : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) : representedRelation a ⟶ U :=
  (Functor.relativelyRepresentable.of_diag X.representableDiagonal a).snd a

/-- The two scheme projections represent precisely the kernel pair of `a`. -/
theorem representedRelation_isKernelPair {X : AlgebraicSpace S} {U : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) :
    IsKernelPair a (yoneda.map (representedRelationFst a))
      (yoneda.map (representedRelationSnd a)) :=
  (Functor.relativelyRepresentable.of_diag X.representableDiagonal a).isPullback' a

/-- An atlas square induces a commuting square on the represented relations. -/
theorem representedRelationHom_w {X Y : AlgebraicSpace S} {U V : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) (b : yoneda.obj V ⟶ Y.functorOfPoints)
    (f : X ⟶ Y) (g : U ⟶ V) (w : yoneda.map g ≫ b = a ≫ f) :
    yoneda.map (representedRelationFst a ≫ g) ≫ b =
      yoneda.map (representedRelationSnd a ≫ g) ≫ b := by
  simp only [Functor.map_comp, Category.assoc, w]
  simpa only [Category.assoc] using
    congrArg (fun (k : yoneda.obj (representedRelation a) ⟶ X.functorOfPoints) =>
      k ≫ (f : X.functorOfPoints ⟶ Y.functorOfPoints))
      (representedRelation_isKernelPair a).w

/-- The scheme transition on relations induced by an atlas square. -/
def representedRelationHom {X Y : AlgebraicSpace S} {U V : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) (b : yoneda.obj V ⟶ Y.functorOfPoints)
    (f : X ⟶ Y) (g : U ⟶ V) (w : yoneda.map g ≫ b = a ≫ f) :
    representedRelation a ⟶ representedRelation b :=
  (Functor.relativelyRepresentable.of_diag Y.representableDiagonal b).lift'
    (representedRelationFst a ≫ g) (representedRelationSnd a ≫ g)
    (representedRelationHom_w a b f g w)

/-- First projections commute with the induced scheme transition. -/
theorem representedRelationHom_fst {X Y : AlgebraicSpace S} {U V : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) (b : yoneda.obj V ⟶ Y.functorOfPoints)
    (f : X ⟶ Y) (g : U ⟶ V) (w : yoneda.map g ≫ b = a ≫ f) :
    representedRelationHom a b f g w ≫ representedRelationFst b =
      representedRelationFst a ≫ g :=
  Functor.relativelyRepresentable.lift'_fst _ _ _ _

/-- Second projections commute with the induced scheme transition. -/
theorem representedRelationHom_snd {X Y : AlgebraicSpace S} {U V : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) (b : yoneda.obj V ⟶ Y.functorOfPoints)
    (f : X ⟶ Y) (g : U ⟶ V) (w : yoneda.map g ≫ b = a ≫ f) :
    representedRelationHom a b f g w ≫ representedRelationSnd b =
      representedRelationSnd a ≫ g :=
  Functor.relativelyRepresentable.lift'_snd _ _ _ _


namespace AffineBase

set_option backward.isDefEq.respectTransparency false

variable [AlgebraicGeometry.IsAffine P.U.left]
variable [∀ {i j : OrderDual I} (f : i ⟶ j), Affine (D.map f)]

/-- The actual presheaf pullback at a stage of the tail. -/
abbrev stageFunctor (i : OrderDual (Tail i0)) : (Over S)ᵒᵖ ⥤ Type u :=
  pullback (D.map (homOfLE i.2) :
    (D.obj (OrderDual.toDual i.1)).functorOfPoints ⟶
      (D.obj (OrderDual.toDual i0)).functorOfPoints) P.atlas

/-- The algebraic-space pullback is formed from the actual presheaf pullback. -/
def stageSpace (i : OrderDual (Tail i0)) : AlgebraicSpace S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOver (F := D.obj (OrderDual.toDual i.1))
    (G := ofOver P.U) (D.map (homOfLE i.2)) P.atlas
    (D.obj (OrderDual.toDual i0)).isSheaf
    (D.obj (OrderDual.toDual i0)).representableDiagonal

/-- Affinity is taken directly from the defining field of the affine transition. -/
theorem stageSpace_isAffine (i : OrderDual (Tail i0)) :
    AlgebraicSpace.IsAffine (stageSpace D i0 P i) :=
  Affine.spec (f := D.map (homOfLE i.2))
    (AlgebraicGeometry.AlgebraicSpace.isPullback (G := ofOver P.U) (D.map (homOfLE i.2)) P.atlas).flip

/-- The actual pullback functor is represented using the fully proved affine
owner interface. No admitted representability or affine-locality lemma is used. -/
instance stageFunctor_isRepresentable (i : OrderDual (Tail i0)) :
    (stageFunctor D i0 P i).IsRepresentable := by
  letI := stageSpace_isAffine D i0 P i
  exact IsAffine.functorOfPoints_isRepresentable (stageSpace D i0 P i)

/-- The scheme representing `X_i ×_{X_i0} U_i0` for an affine base atlas. -/
def stageScheme (i : OrderDual (Tail i0)) : Over S :=
  (stageFunctor D i0 P i).reprX

/-- The specified representing isomorphism anchors all projections and transitions. -/
def stageIso (i : OrderDual (Tail i0)) :
    yoneda.obj (stageScheme D i0 P i) ≅ stageFunctor D i0 P i :=
  (stageFunctor D i0 P i).reprW

/-- The actual pullback representative is affine by the affine owner's
invariance under a specified representation of its full functor of points. -/
instance stageScheme_isAffine (i : OrderDual (Tail i0)) :
    AlgebraicGeometry.IsAffine (stageScheme D i0 P i).left := by
  letI := stageSpace_isAffine D i0 P i
  exact IsAffine.isAffine_of_representation (X := stageSpace D i0 P i)
    (stageIso D i0 P i)

/-- The atlas morphism to `X_i`. -/
def stageAtlas (i : OrderDual (Tail i0)) :
    yoneda.obj (stageScheme D i0 P i) ⟶
      (D.obj (OrderDual.toDual i.1)).functorOfPoints :=
  (stageIso D i0 P i).hom ≫ pullback.fst _ _

/-- The scheme projection to the base atlas. -/
def stageSnd (i : OrderDual (Tail i0)) : stageScheme D i0 P i ⟶ P.U :=
  Yoneda.fullyFaithful.preimage ((stageIso D i0 P i).hom ≫ pullback.snd _ _)

@[simp] theorem stageSnd_map (i : OrderDual (Tail i0)) :
    yoneda.map (stageSnd D i0 P i) =
      (stageIso D i0 P i).hom ≫ pullback.snd _ _ :=
  Yoneda.fullyFaithful.map_preimage _

/-- This is the actual pullback square, not just a chosen scheme with a map. -/
theorem stage_isPullback (i : OrderDual (Tail i0)) :
    IsPullback (stageAtlas D i0 P i) (yoneda.map (stageSnd D i0 P i))
      (D.map (homOfLE i.2)) P.atlas := by
  rw [stageSnd_map]
  exact (IsPullback.of_hasPullback _ _).of_iso
    (stageIso D i0 P i).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [stageAtlas]) (by simp) (by exact Category.comp_id _) (by exact Category.comp_id _)

/-- Compatibility needed to construct the transition by the pullback universal property. -/
theorem stageHom_w {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    (stageAtlas D i0 P i ≫ D.map (homOfLE (leOfHom f))) ≫
        D.map (homOfLE j.2) = yoneda.map (stageSnd D i0 P i) ≫ P.atlas := by
  have h : D.map (homOfLE (leOfHom f) :
      OrderDual.toDual i.1 ⟶ OrderDual.toDual j.1) ≫ D.map (homOfLE j.2) =
      D.map (homOfLE i.2) := by
    rw [← D.map_comp]
    rfl
  change (stageAtlas D i0 P i ≫ _) ≫ _ = _
  rw [Category.assoc]
  exact (congrArg (fun k : (D.obj (OrderDual.toDual i.1)).functorOfPoints ⟶
      (D.obj (OrderDual.toDual i0)).functorOfPoints => stageAtlas D i0 P i ≫ k) h).trans
    (stage_isPullback D i0 P i).w

/-- The actual scheme transition is recovered by Yoneda from the pullback lift. -/
def stageHom {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    stageScheme D i0 P i ⟶ stageScheme D i0 P j :=
  Yoneda.fullyFaithful.preimage
    (pullback.lift (stageAtlas D i0 P i ≫ D.map (homOfLE (leOfHom f)))
      (yoneda.map (stageSnd D i0 P i)) (stageHom_w D i0 P f) ≫
      (stageIso D i0 P j).inv)

@[reassoc (attr := simp)] theorem stageHom_fst {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    yoneda.map (stageHom D i0 P f) ≫ stageAtlas D i0 P j =
      stageAtlas D i0 P i ≫ D.map (homOfLE (leOfHom f)) := by
  simp [stageHom, stageAtlas, Category.assoc, Iso.inv_hom_id_assoc]

@[simp] theorem stageHom_snd {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    stageHom D i0 P f ≫ stageSnd D i0 P j = stageSnd D i0 P i := by
  apply yoneda.map_injective
  simp [stageHom, stageSnd_map, Category.assoc, Iso.inv_hom_id_assoc]

/-- Pullback projections determine morphisms into a stage scheme. -/
theorem stage_hom_ext {i : OrderDual (Tail i0)} {T : Over S}
    {a b : T ⟶ stageScheme D i0 P i}
    (h₁ : yoneda.map a ≫ stageAtlas D i0 P i = yoneda.map b ≫ stageAtlas D i0 P i)
    (h₂ : a ≫ stageSnd D i0 P i = b ≫ stageSnd D i0 P i) : a = b := by
  apply yoneda.map_injective
  apply (stage_isPullback D i0 P i).hom_ext h₁
  simpa only [← Functor.map_comp] using congrArg yoneda.map h₂

/-- Identity transitions are identities. -/
@[simp] theorem stageHom_id (i : OrderDual (Tail i0)) :
    stageHom D i0 P (𝟙 i) = 𝟙 (stageScheme D i0 P i) := by
  apply stage_hom_ext D i0 P
  · rw [stageHom_fst]
    have h : (D.map (𝟙 (OrderDual.toDual i.1)) :
        (D.obj (OrderDual.toDual i.1)).functorOfPoints ⟶
          (D.obj (OrderDual.toDual i.1)).functorOfPoints) = 𝟙 _ := D.map_id _
    change stageAtlas D i0 P i ≫ D.map (𝟙 (OrderDual.toDual i.1)) = _
    rw [h]
    change stageAtlas D i0 P i ≫ 𝟙 _ = yoneda.map (𝟙 _) ≫ stageAtlas D i0 P i
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  · simp

/-- Transitions compose independently of choices of representatives. -/
@[simp] theorem stageHom_comp {i j k : OrderDual (Tail i0)} (f : i ⟶ j) (g : j ⟶ k) :
    stageHom D i0 P (f ≫ g) = stageHom D i0 P f ≫ stageHom D i0 P g := by
  apply stage_hom_ext D i0 P
  · simp only [Functor.map_comp, Category.assoc, stageHom_fst]
    rw [← Category.assoc, stageHom_fst, Category.assoc]
    exact congrArg (fun k : (D.obj (OrderDual.toDual i.1)).functorOfPoints ⟶
      (D.obj (OrderDual.toDual k.1)).functorOfPoints => stageAtlas D i0 P i ≫ k)
      (D.map_comp (homOfLE (leOfHom f)) (homOfLE (leOfHom g)))
  · simp [Category.assoc]

/-- The actual scheme atlas diagram over the cofinal tail. -/
def atlasDiagram : OrderDual (Tail i0) ⥤ Over S where
  obj := stageScheme D i0 P
  map := stageHom D i0 P
  map_id := stageHom_id D i0 P
  map_comp := stageHom_comp D i0 P

/-- The actual kernel-pair scheme at a stage. -/
def relationScheme (i : OrderDual (Tail i0)) : Over S :=
  representedRelation (stageAtlas D i0 P i)

/-- The first scheme projection of the stage relation. -/
def relationFst (i : OrderDual (Tail i0)) :
    relationScheme D i0 P i ⟶ stageScheme D i0 P i :=
  representedRelationFst (stageAtlas D i0 P i)

/-- The second scheme projection of the stage relation. -/
def relationSnd (i : OrderDual (Tail i0)) :
    relationScheme D i0 P i ⟶ stageScheme D i0 P i :=
  representedRelationSnd (stageAtlas D i0 P i)

/-- Stage relations have the full represented kernel-pair universal property. -/
theorem relation_isKernelPair (i : OrderDual (Tail i0)) :
    IsKernelPair (stageAtlas D i0 P i) (yoneda.map (relationFst D i0 P i))
      (yoneda.map (relationSnd D i0 P i)) :=
  representedRelation_isKernelPair _

/-- The relation transition induced by the actual atlas square. -/
def relationHom {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    relationScheme D i0 P i ⟶ relationScheme D i0 P j :=
  representedRelationHom (stageAtlas D i0 P i) (stageAtlas D i0 P j)
    (D.map (homOfLE (leOfHom f))) (stageHom D i0 P f) (stageHom_fst D i0 P f)

@[reassoc (attr := simp)] theorem relationHom_fst {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    relationHom D i0 P f ≫ relationFst D i0 P j =
      relationFst D i0 P i ≫ stageHom D i0 P f :=
  representedRelationHom_fst _ _ _ _ _

@[reassoc (attr := simp)] theorem relationHom_snd {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    relationHom D i0 P f ≫ relationSnd D i0 P j =
      relationSnd D i0 P i ≫ stageHom D i0 P f :=
  representedRelationHom_snd _ _ _ _ _

/-- The projections determine a map to the relation scheme. -/
theorem relation_hom_ext {i : OrderDual (Tail i0)} {T : Over S}
    {a b : T ⟶ relationScheme D i0 P i}
    (h₁ : a ≫ relationFst D i0 P i = b ≫ relationFst D i0 P i)
    (h₂ : a ≫ relationSnd D i0 P i = b ≫ relationSnd D i0 P i) : a = b := by
  apply yoneda.map_injective
  apply (relation_isKernelPair D i0 P i).hom_ext
  · simpa only [← Functor.map_comp] using congrArg yoneda.map h₁
  · simpa only [← Functor.map_comp] using congrArg yoneda.map h₂

/-- The represented relations form an actual scheme diagram. -/
def relationDiagram : OrderDual (Tail i0) ⥤ Over S where
  obj := relationScheme D i0 P
  map := relationHom D i0 P
  map_id i := by
    apply relation_hom_ext D i0 P <;> simp
  map_comp f g := by
    apply relation_hom_ext D i0 P
    · simp only [Category.assoc, relationHom_fst, relationHom_fst_assoc, stageHom_comp]
    · simp only [Category.assoc, relationHom_snd, relationHom_snd_assoc, stageHom_comp]

/-- First projections form a natural transformation of scheme diagrams. -/
def relationDiagramFst : relationDiagram D i0 P ⟶ atlasDiagram D i0 P where
  app := relationFst D i0 P
  naturality := fun _ _ f => relationHom_fst D i0 P f

/-- Second projections form a natural transformation of scheme diagrams. -/
def relationDiagramSnd : relationDiagram D i0 P ⟶ atlasDiagram D i0 P where
  app := relationSnd D i0 P
  naturality := fun _ _ f => relationHom_snd D i0 P f


/-- The represented stage square is also a pullback of algebraic spaces. -/
theorem stage_isPullback_space (i : OrderDual (Tail i0)) :
    IsPullback (C := AlgebraicSpace S) (stageAtlas D i0 P i : ofOver (stageScheme D i0 P i) ⟶ D.obj (OrderDual.toDual i.1))
      (ofOverMap (stageSnd D i0 P i)) (D.map (homOfLE i.2))
      (P.atlas : ofOver P.U ⟶ D.obj (OrderDual.toDual i0)) := by
  apply IsPullback.of_map forgetToPresheaf
  · exact (stage_isPullback D i0 P i).w
  · exact stage_isPullback D i0 P i

/-- The sheaf of the actual scheme stage has the old sheaf-stage pullback property. -/
theorem stageSheaf_isPullback (i : OrderDual (Tail i0)) :
    IsPullback
      (toSheaf.map (stageAtlas D i0 P i : ofOver (stageScheme D i0 P i) ⟶ D.obj (OrderDual.toDual i.1)))
      (toSheaf.map (ofOverMap (stageSnd D i0 P i)) ≫ (ofOverSheafIso P.U).hom)
      (Atlas.stageTransition D i0 i.1 i.2) (atlasToSheaf P) := by
  exact ((stage_isPullback_space D i0 P i).map toSheaf).of_iso
    (Iso.refl _) (Iso.refl _) (ofOverSheafIso P.U) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simpa using (ofOverSheafIso_atlas P).symm)

/-- The actual scheme representative is canonically identified with the existing
sheaf stage by their proved pullback properties. -/
def stageToSheafIso (i : OrderDual (Tail i0)) :
    toSheaf.obj (ofOver (stageScheme D i0 P i)) ≅ Atlas.atlasStage D i0 P i.1 i.2 :=
  (stageSheaf_isPullback D i0 P i).isoPullback

@[reassoc (attr := simp)] theorem stageToSheafIso_fst (i : OrderDual (Tail i0)) :
    (stageToSheafIso D i0 P i).hom ≫ Atlas.stageAtlas D i0 P i.1 i.2 =
      toSheaf.map (stageAtlas D i0 P i : ofOver (stageScheme D i0 P i) ⟶ D.obj (OrderDual.toDual i.1)) :=
  (stageSheaf_isPullback D i0 P i).isoPullback_hom_fst

@[reassoc (attr := simp)] theorem stageToSheafIso_snd (i : OrderDual (Tail i0)) :
    (stageToSheafIso D i0 P i).hom ≫ Atlas.atlasStage_snd D i0 P i.1 i.2 =
      toSheaf.map (ofOverMap (stageSnd D i0 P i)) ≫ (ofOverSheafIso P.U).hom :=
  (stageSheaf_isPullback D i0 P i).isoPullback_hom_snd

/-- The stage identifications preserve the actual transition maps. -/
theorem stageToSheafIso_naturality {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    toSheaf.map (ofOverMap (stageHom D i0 P f)) ≫ (stageToSheafIso D i0 P j).hom =
      (stageToSheafIso D i0 P i).hom ≫ Atlas.atlasStageHom D i0 P i.2 j.2 (leOfHom f) := by
  apply pullback.hom_ext
  · change (toSheaf.map (ofOverMap (stageHom D i0 P f)) ≫ (stageToSheafIso D i0 P j).hom) ≫
        Atlas.stageAtlas D i0 P j.1 j.2 =
      ((stageToSheafIso D i0 P i).hom ≫ Atlas.atlasStageHom D i0 P i.2 j.2 (leOfHom f)) ≫
        Atlas.stageAtlas D i0 P j.1 j.2
    rw [Category.assoc, stageToSheafIso_fst D i0 P j, Category.assoc,
      Atlas.atlasStageHom_fst D i0 P i.2 j.2 (leOfHom f), ← Category.assoc,
      stageToSheafIso_fst D i0 P i]
    have h : ofOverMap (stageHom D i0 P f) ≫
        (stageAtlas D i0 P j : ofOver (stageScheme D i0 P j) ⟶ D.obj (OrderDual.toDual j.1)) =
        (stageAtlas D i0 P i : ofOver (stageScheme D i0 P i) ⟶ D.obj (OrderDual.toDual i.1)) ≫
          D.map (homOfLE (leOfHom f)) := stageHom_fst D i0 P f
    apply ObjectProperty.hom_ext
    ext V x
    exact congrArg
      (fun k : ofOver (stageScheme D i0 P i) ⟶ D.obj (OrderDual.toDual j.1) =>
        ULift.up (k.app V x.down)) h
  · change (toSheaf.map (ofOverMap (stageHom D i0 P f)) ≫ (stageToSheafIso D i0 P j).hom) ≫
        Atlas.atlasStage_snd D i0 P j.1 j.2 =
      ((stageToSheafIso D i0 P i).hom ≫ Atlas.atlasStageHom D i0 P i.2 j.2 (leOfHom f)) ≫
        Atlas.atlasStage_snd D i0 P j.1 j.2
    have hs : Atlas.atlasStageHom D i0 P i.2 j.2 (leOfHom f) ≫
        Atlas.atlasStage_snd D i0 P j.1 j.2 = Atlas.atlasStage_snd D i0 P i.1 i.2 :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, stageToSheafIso_snd D i0 P j, Category.assoc, hs,
      stageToSheafIso_snd D i0 P i]
    have h : ofOverMap (stageHom D i0 P f) ≫ ofOverMap (stageSnd D i0 P j) =
        ofOverMap (stageSnd D i0 P i) := by
      change yoneda.map _ ≫ yoneda.map _ = yoneda.map _
      rw [← yoneda.map_comp, stageHom_snd]
    simpa only [toSheaf.map_comp, Category.assoc] using congrArg
      (fun k : ofOver (stageScheme D i0 P i) ⟶ ofOver P.U =>
        toSheaf.map k ≫ (ofOverSheafIso P.U).hom) h

/-- Compatibility with the retained sheaf API is a natural isomorphism of diagrams. -/
def atlasSheafDiagramIso :
    (atlasDiagram D i0 P ⋙ ofOverFunctor S ⋙ toSheaf) ≅ Atlas.atlasDiagram D i0 P :=
  NatIso.ofComponents (stageToSheafIso D i0 P)
    (fun f => stageToSheafIso_naturality D i0 P f)


/-- The actual represented relation has the kernel-pair property in spaces. -/
theorem relation_isKernelPair_space (i : OrderDual (Tail i0)) :
    IsKernelPair (C := AlgebraicSpace S) (stageAtlas D i0 P i : ofOver (stageScheme D i0 P i) ⟶ D.obj (OrderDual.toDual i.1))
      (ofOverMap (relationFst D i0 P i)) (ofOverMap (relationSnd D i0 P i)) := by
  apply IsPullback.of_map forgetToPresheaf
  · exact (relation_isKernelPair D i0 P i).w
  · exact relation_isKernelPair D i0 P i

/-- The relation sheaf is the kernel pair of the existing sheaf-stage atlas. -/
theorem relationSheaf_isKernelPair (i : OrderDual (Tail i0)) :
    IsKernelPair (Atlas.stageAtlas D i0 P i.1 i.2)
      (toSheaf.map (ofOverMap (relationFst D i0 P i)) ≫ (stageToSheafIso D i0 P i).hom)
      (toSheaf.map (ofOverMap (relationSnd D i0 P i)) ≫ (stageToSheafIso D i0 P i).hom) := by
  exact ((relation_isKernelPair_space D i0 P i).map toSheaf).of_iso
    (Iso.refl _) (stageToSheafIso D i0 P i) (stageToSheafIso D i0 P i) (Iso.refl _)
    (by simp) (by simp) (by simpa using (stageToSheafIso_fst D i0 P i).symm)
    (by simpa using (stageToSheafIso_fst D i0 P i).symm)

/-- The actual relation scheme is canonically identified with the retained sheaf relation. -/
def relationToSheafIso (i : OrderDual (Tail i0)) :
    toSheaf.obj (ofOver (relationScheme D i0 P i)) ≅ Atlas.relationStage D i0 P i.1 i.2 :=
  (relationSheaf_isKernelPair D i0 P i).isoPullback

@[reassoc (attr := simp)] theorem relationToSheafIso_fst (i : OrderDual (Tail i0)) :
    (relationToSheafIso D i0 P i).hom ≫ Atlas.relationStageFst D i0 P i.1 i.2 =
      toSheaf.map (ofOverMap (relationFst D i0 P i)) ≫ (stageToSheafIso D i0 P i).hom :=
  (relationSheaf_isKernelPair D i0 P i).isoPullback_hom_fst

@[reassoc (attr := simp)] theorem relationToSheafIso_snd (i : OrderDual (Tail i0)) :
    (relationToSheafIso D i0 P i).hom ≫ Atlas.relationStageSnd D i0 P i.1 i.2 =
      toSheaf.map (ofOverMap (relationSnd D i0 P i)) ≫ (stageToSheafIso D i0 P i).hom :=
  (relationSheaf_isKernelPair D i0 P i).isoPullback_hom_snd

/-- The relation identifications preserve the specified scheme transitions. -/
theorem relationToSheafIso_naturality {i j : OrderDual (Tail i0)} (f : i ⟶ j) :
    toSheaf.map (ofOverMap (relationHom D i0 P f)) ≫ (relationToSheafIso D i0 P j).hom =
      (relationToSheafIso D i0 P i).hom ≫ Atlas.relationStageHom D i0 P i.2 j.2 (leOfHom f) := by
  apply pullback.hom_ext
  · change (toSheaf.map (ofOverMap (relationHom D i0 P f)) ≫ (relationToSheafIso D i0 P j).hom) ≫
        Atlas.relationStageFst D i0 P j.1 j.2 =
      ((relationToSheafIso D i0 P i).hom ≫ Atlas.relationStageHom D i0 P i.2 j.2 (leOfHom f)) ≫
        Atlas.relationStageFst D i0 P j.1 j.2
    have hs : Atlas.relationStageHom D i0 P i.2 j.2 (leOfHom f) ≫
        Atlas.relationStageFst D i0 P j.1 j.2 =
        Atlas.relationStageFst D i0 P i.1 i.2 ≫ Atlas.atlasStageHom D i0 P i.2 j.2 (leOfHom f) :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, relationToSheafIso_fst D i0 P j, Category.assoc, hs,
      relationToSheafIso_fst_assoc D i0 P i]
    have h : ofOverMap (relationHom D i0 P f) ≫ ofOverMap (relationFst D i0 P j) =
        ofOverMap (relationFst D i0 P i) ≫ ofOverMap (stageHom D i0 P f) := by
      change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
      rw [← yoneda.map_comp, ← yoneda.map_comp, relationHom_fst]
    have hm := congrArg
      (fun k : ofOver (relationScheme D i0 P i) ⟶ ofOver (stageScheme D i0 P j) =>
        toSheaf.map k ≫ (stageToSheafIso D i0 P j).hom) h
    simpa only [toSheaf.map_comp, Category.assoc, stageToSheafIso_naturality D i0 P f] using hm
  · change (toSheaf.map (ofOverMap (relationHom D i0 P f)) ≫ (relationToSheafIso D i0 P j).hom) ≫
        Atlas.relationStageSnd D i0 P j.1 j.2 =
      ((relationToSheafIso D i0 P i).hom ≫ Atlas.relationStageHom D i0 P i.2 j.2 (leOfHom f)) ≫
        Atlas.relationStageSnd D i0 P j.1 j.2
    have hs : Atlas.relationStageHom D i0 P i.2 j.2 (leOfHom f) ≫
        Atlas.relationStageSnd D i0 P j.1 j.2 =
        Atlas.relationStageSnd D i0 P i.1 i.2 ≫ Atlas.atlasStageHom D i0 P i.2 j.2 (leOfHom f) :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, relationToSheafIso_snd D i0 P j, Category.assoc, hs,
      relationToSheafIso_snd_assoc D i0 P i]
    have h : ofOverMap (relationHom D i0 P f) ≫ ofOverMap (relationSnd D i0 P j) =
        ofOverMap (relationSnd D i0 P i) ≫ ofOverMap (stageHom D i0 P f) := by
      change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
      rw [← yoneda.map_comp, ← yoneda.map_comp, relationHom_snd]
    have hm := congrArg
      (fun k : ofOver (relationScheme D i0 P i) ⟶ ofOver (stageScheme D i0 P j) =>
        toSheaf.map k ≫ (stageToSheafIso D i0 P j).hom) h
    simpa only [toSheaf.map_comp, Category.assoc, stageToSheafIso_naturality D i0 P f] using hm

/-- The two relation APIs are naturally isomorphic, compatibly with both projections. -/
def relationSheafDiagramIso :
    (relationDiagram D i0 P ⋙ ofOverFunctor S ⋙ toSheaf) ≅ Atlas.relationDiagram D i0 P :=
  NatIso.ofComponents (relationToSheafIso D i0 P)
    (fun f => relationToSheafIso_naturality D i0 P f)

end AffineBase

end Atlas

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
