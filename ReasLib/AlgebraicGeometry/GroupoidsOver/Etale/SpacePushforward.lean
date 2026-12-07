module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SpaceComparisonGeometry
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage

/-!
# Big-versus-small étale pushforward comparison

For a morphism `f : F ⟶ G` of algebraic spaces, the restriction of the CFG
pushforward `f_* ℱ` to `G_étale` is canonically identified with the small étale
pushforward of the restriction of `ℱ` to `F_étale`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Opposite FiberedCategoryOver.Groupoids
open CategoryTheory.CategoryOfElements
open Limits.Types

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- The CFG étale pushforward of a sheaf with successor-universe coefficients.
Each actual comma diagram already has coefficients and indices in this universe. -/
abbrev etalePushforward {F G : AlgebraicSpace S} (f : F ⟶ G) :
    Sheaf F.toGroupoids.etaleTopology (Type (u + 1)) ⥤
      Sheaf G.toGroupoids.etaleTopology (Type (u + 1)) :=
  (toFunctor (toGroupoids.map f)).sheafPushforwardOfSmallSections.{u + 1, u, u + 1, u, u + 1}
    F.toGroupoids.etaleTopology G.toGroupoids.etaleTopology

section Generic
variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
variable {L : C ⥤ D} {P Q : C ⥤ A} {E E' : D ⥤ A}
variable {X Y : D} {α : L ⋙ E ⟶ P} {β : L ⋙ E' ⟶ Q}
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pointwise Kan-limit projections in the coefficient functor. -/
private theorem compareRightKan_map_π
    (h : (RightExtension.mk E α).IsPointwiseRightKanExtensionAt X)
    (h' : (RightExtension.mk E' β).IsPointwiseRightKanExtensionAt X)
    [HasLimit (StructuredArrow.proj X L ⋙ P)]
    [HasLimit (StructuredArrow.proj X L ⋙ Q)]
    (η : E ⟶ E') (τ : P ⟶ Q)
    (w : whiskerLeft L η ≫ β = α ≫ τ) (j : StructuredArrow X L) :
    η.app X ≫ h'.isoLimit.hom ≫ limit.π _ j =
      h.isoLimit.hom ≫ limit.π _ j ≫ τ.app j.right := by
  calc
    _ = η.app X ≫ E'.map j.hom ≫ β.app j.right :=
      congrArg (fun z => η.app X ≫ z) (h'.isoLimit_hom_π j)
    _ = E.map j.hom ≫ η.app (L.obj j.right) ≫ β.app j.right :=
      (η.naturality_assoc j.hom (β.app j.right)).symm
    _ = E.map j.hom ≫ α.app j.right ≫ τ.app j.right :=
      congrArg (fun z => E.map j.hom ≫ z) (congr_app w j.right)
    _ = (E.map j.hom ≫ α.app j.right) ≫ τ.app j.right :=
      (Category.assoc _ _ _).symm
    _ = (h.isoLimit.hom ≫ limit.π _ j) ≫ τ.app j.right :=
      congrArg (fun z => z ≫ τ.app j.right) (h.isoLimit_hom_π j).symm
    _ = _ := Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pointwise Kan-limit projections in the target object. -/
private theorem compareRightKan_obj_π
    (h : (RightExtension.mk E α).IsPointwiseRightKanExtensionAt X)
    (h' : (RightExtension.mk E α).IsPointwiseRightKanExtensionAt Y)
    [HasLimit (StructuredArrow.proj X L ⋙ P)]
    [HasLimit (StructuredArrow.proj Y L ⋙ P)]
    (a : X ⟶ Y) (j : StructuredArrow Y L) :
    E.map a ≫ h'.isoLimit.hom ≫ limit.π _ j =
      h.isoLimit.hom ≫ limit.π _ ((StructuredArrow.map a).obj j) := by
  calc
    _ = E.map a ≫ E.map j.hom ≫ α.app j.right :=
      congrArg (fun z => E.map a ≫ z) (h'.isoLimit_hom_π j)
    _ = (E.map a ≫ E.map j.hom) ≫ α.app j.right :=
      (Category.assoc _ _ _).symm
    _ = E.map (a ≫ j.hom) ≫ α.app j.right :=
      congrArg (fun z => z ≫ α.app j.right)
        (CategoryTheory.Functor.map_comp E a j.hom).symm
    _ = _ := (h.isoLimit_hom_π ((StructuredArrow.map a).obj j)).symm

end Generic

section CompareTypeSucc

variable {F G : AlgebraicSpace S} (f : F ⟶ G)
variable (ℱ : Sheaf F.toGroupoids.etaleTopology (Type (u + 1)))

/-- Restriction of compatible families from the CFG Kan comma category to the
small-étale Kan comma category. -/
def compareLimitHom (V : smallEtaleSite G) :
    limit (compareBigDiag f ℱ V) ⟶ limit (compareSmallDiag f ℱ V) :=
  limit.pre (compareBigDiag f ℱ V) (compareIndexMap f V) ≫
    (HasLimit.isoOfNatIso (compareDiagIso f ℱ V)).hom

/-- Restriction of a small-étale compatible family to the atlas cover `U₀`. -/
def compareCoverSection (V : smallEtaleSite G) :
    limit (compareSmallDiag f ℱ V) ⟶
      ℱ.obj.obj (op ((GroupoidsOver.smallEtaleToGroupoids F).obj (coverSite f V))) :=
  (HasLimit.isoOfNatIso (compareDiagIso f ℱ V)).inv ≫
    limit.π (compareIndexMap f V ⋙ compareBigDiag f ℱ V) (coverIndex f V)

/-- The family of sections of `ℱ` on `T ×_{F ×_G V} U₀` obtained by restricting the atlas
cover section. -/
def compareFibreSection (V : smallEtaleSite G) (j : compareBigIndex f V) :
    limit (compareSmallDiag f ℱ V) ⟶ ℱ.obj.obj (op (compareFibreObj f j)) :=
  compareCoverSection f ℱ V ≫ ℱ.obj.map (compareFibreToCover f j).op

set_option backward.isDefEq.respectTransparency false in
/-- Both projections of the fibre chart induce the same arrow to the target chart. -/
theorem compareFibre_index_condition (V : smallEtaleSite G) (j : compareBigIndex f V) :
    j.hom ≫ (toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.op.map
        (compareFibreToBig f j).op =
      ((compareIndexMap f V).obj (coverIndex f V)).hom ≫
        (toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.op.map
          (compareFibreToCover f j).op := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext
  apply Quiver.Hom.unop_inj
  change yonedaEquiv (compareFibreToDomain f j) ≫ compareBigToTarget f j =
    compareFibreToCoverScheme f j ≫ compareOverHom f (coverIndex f V)
  let t := compareFibreToDomain f j
  let p := yoneda.map (compareFibreToCoverScheme f j)
  let q : yoneda.obj (compareBigDomain f j) ⟶ etaleBaseChangeFunctorOfPoints f V :=
    compareBigToBaseChange f j
  let r : yoneda.obj (coverScheme f V) ⟶ etaleBaseChangeFunctorOfPoints f V :=
    coverToBaseChange f V
  let π := pullback.snd (homFunctor f) (homFunctor V.hom)
  have hp : t ≫ q = p ≫ r :=
    (pullbackOverAtlas_isPullback (compareBigToBaseChange f j)
      (coverToBaseChange f V) (etaleBaseChangeSpace f V).representableDiagonal
      (𝟙 _) (𝟙 _)).w
  have ht : q ≫ π = yoneda.map (compareBigToTarget f j) := pullback.lift_snd _ _ _
  have h : t ≫ yoneda.map (compareBigToTarget f j) = p ≫ r ≫ π := by
    rw [← ht, ← Category.assoc, hp, Category.assoc]
  calc
    yonedaEquiv (compareFibreToDomain f j) ≫ compareBigToTarget f j =
        yonedaEquiv (compareFibreToDomain f j ≫ yoneda.map (compareBigToTarget f j)) := rfl
    _ = yonedaEquiv (yoneda.map (compareFibreToCoverScheme f j) ≫
        (coverToBaseChange f V ≫ etaleBaseChangeSnd f V)) := congrArg yonedaEquiv h
    _ = compareFibreToCoverScheme f j ≫
        yonedaEquiv (coverToBaseChange f V ≫ etaleBaseChangeSnd f V) :=
      (yonedaEquiv_naturality _ _).symm
    _ = compareFibreToCoverScheme f j ≫ compareOverHom f (coverIndex f V) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a big compatible family recovers its section on each fibre chart. -/
theorem compareLimitHom_fibreSection (V : smallEtaleSite G) (j : compareBigIndex f V) :
    compareLimitHom f ℱ V ≫ compareFibreSection f ℱ V j =
      limit.π (compareBigDiag f ℱ V) j ≫ ℱ.obj.map (compareFibreToBig f j).op := by
  have hc := compareFibre_index_condition f V j
  let k : compareBigIndex f V := StructuredArrow.mk
    (j.hom ≫ (toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.op.map
      (compareFibreToBig f j).op)
  let a : j ⟶ k := StructuredArrow.homMk (compareFibreToBig f j).op
  let b : (compareIndexMap f V).obj (coverIndex f V) ⟶ k :=
    StructuredArrow.homMk (compareFibreToCover f j).op hc.symm
  have ha := limit.w (compareBigDiag f ℱ V) a
  have hb := limit.w (compareBigDiag f ℱ V) b
  change limit.π (compareBigDiag f ℱ V) j ≫
    ℱ.obj.map (compareFibreToBig f j).op = limit.π (compareBigDiag f ℱ V) k at ha
  change limit.π (compareBigDiag f ℱ V) ((compareIndexMap f V).obj (coverIndex f V)) ≫
    ℱ.obj.map (compareFibreToCover f j).op = limit.π (compareBigDiag f ℱ V) k at hb
  simpa only [compareLimitHom, compareFibreSection, compareCoverSection,
    Category.assoc, Iso.hom_inv_id_assoc, limit.pre_π_assoc] using hb.trans ha.symm

/-- Compatibility of the one-arrow covering family on `T ×_{F ×_G V} U₀`. -/
private theorem compareFibreSection_compatible (V : smallEtaleSite G)
    (j : compareBigIndex f V) :
    ∀ ⦃W : F.toGroupoids.total⦄ ⦃i k : Unit⦄
      (a : W ⟶ compareFibreObj f j) (b : W ⟶ compareFibreObj f j),
      a ≫ compareFibreToBig f j = b ≫ compareFibreToBig f j →
        compareFibreSection f ℱ V j ≫ ℱ.obj.map a.op =
          compareFibreSection f ℱ V j ≫ ℱ.obj.map b.op :=
  sorry

/-- Component of the reverse comparison cone at a CFG comma object. -/
def compareInvπ (V : smallEtaleSite G) (j : compareBigIndex f V) :
    limit (compareSmallDiag f ℱ V) ⟶ (compareBigDiag f ℱ V).obj j :=
  ℱ.property.amalgamateOfArrows
    (fun _ : Unit => compareFibreToBig f j)
    (compareFibre_cover_mem f j)
    (fun _ => compareFibreSection f ℱ V j)
    (by exact compareFibreSection_compatible f ℱ V j)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the descended section to its defining cover. -/
theorem compareInvπ_map (V : smallEtaleSite G) (j : compareBigIndex f V) :
    compareInvπ f ℱ V j ≫ ℱ.obj.map (compareFibreToBig f j).op =
      compareFibreSection f ℱ V j :=
  ℱ.property.amalgamateOfArrows_map
    (fun _ : Unit => compareFibreToBig f j) (compareFibre_cover_mem f j)
    (fun _ => compareFibreSection f ℱ V j) (compareFibreSection_compatible f ℱ V j) ()

/-- Extension of a small-étale compatible family to a CFG compatible family, by
amalgamating along the étale cover `T ×_{F ×_G V} U₀ ⟶ T`. -/
def compareLimitInv (V : smallEtaleSite G) :
    limit (compareSmallDiag f ℱ V) ⟶ limit (compareBigDiag f ℱ V) :=
  limit.lift (compareBigDiag f ℱ V)
    { pt := limit (compareSmallDiag f ℱ V)
      π :=
        { app := compareInvπ f ℱ V
          naturality := sorry } }

set_option backward.isDefEq.respectTransparency false in
/-- Descending the restriction of a big compatible family returns that family. -/
theorem compareLimitHom_inv_id (V : smallEtaleSite G) :
    compareLimitHom f ℱ V ≫ compareLimitInv f ℱ V = 𝟙 _ := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, compareLimitInv, limit.lift_π, Category.id_comp]
  apply ℱ.property.hom_ext_ofArrows (fun _ : Unit => compareFibreToBig f j)
    (compareFibre_cover_mem f j)
  intro i
  rw [Category.assoc, compareInvπ_map]
  exact compareLimitHom_fibreSection f ℱ V j

/-- Canonical identification of the two Kan-extension limits at `V`. -/
def compareLimitIso (V : smallEtaleSite G) :
    limit (compareBigDiag f ℱ V) ≅ limit (compareSmallDiag f ℱ V) where
  hom := compareLimitHom f ℱ V
  inv := compareLimitInv f ℱ V
  hom_inv_id := compareLimitHom_inv_id f ℱ V
  inv_hom_id := sorry

/-- The spaces-étale extension of `ℱ |_{F_étale}` used by `f_small,*`. -/
abbrev compareSmallExtended :
    Sheaf (spacesEtaleTopology F) (Type (u + 1)) :=
  ((AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces F).sheafPushforwardCocontinuous (Type (u + 1))
      (smallEtaleTopology F) (spacesEtaleTopology F)).obj
    ((restrictEtale F).obj ℱ)

/-- Sectionwise identification of `(f_* ℱ)(u_G(V))` with
`f_small,* (ℱ |_{F_étale})(V)`. -/
def compareBigSmall_app (V : smallEtaleSite G) :
    ((restrictEtale G).obj ((etalePushforward f).obj ℱ)).obj.obj (op V) ≅
      ((sheafPushforwardType f).obj ((restrictEtale F).obj ℱ)).obj.obj (op V) :=
  (sheafPushforwardContinuousObjObjIso (GroupoidsOver.smallEtaleToGroupoids G) (Type (u + 1))
      ((etalePushforward f).obj ℱ) V) ≪≫
    (pointwiseRightKanExtensionIsPointwiseRightKanExtension
      (toFunctor (toGroupoids.map f)).op ℱ.obj
      (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))).isoLimit ≪≫
      compareLimitIso f ℱ V ≪≫
        ((AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces F).op.ranObjObjIsoLimit
            ((restrictEtale F).obj ℱ).obj
            (op ((etaleBaseChange f).obj V))).symm ≪≫
          (sheafPushforwardContinuousObjObjIso (etaleBaseChange f) (Type (u + 1))
              (compareSmallExtended ℱ) V).symm

set_option backward.isDefEq.respectTransparency false in
/-- The forward limit map restricts a family to each small comma object. -/
@[reassoc]
theorem compareLimitHom_π (V : smallEtaleSite G) (k : compareSmallIndex f V) :
    compareLimitHom f ℱ V ≫ limit.π (compareSmallDiag f ℱ V) k =
      limit.π (compareBigDiag f ℱ V) ((compareIndexMap f V).obj k) := by
  rw [compareLimitHom, Category.assoc, HasLimit.isoOfNatIso_hom_π]
  change limit.pre (compareBigDiag f ℱ V) (compareIndexMap f V) ≫
    (limit.π (compareIndexMap f V ⋙ compareBigDiag f ℱ V) k ≫ 𝟙 _) = _
  rw [Category.comp_id, limit.pre_π]

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison is restriction on each small comma-chart component. -/
@[reassoc]
theorem compareBigSmall_app_hom_π (V : smallEtaleSite G) (k : compareSmallIndex f V) :
    (compareBigSmall_app f ℱ V).hom ≫
        ((AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces F).op.ranObjObjIsoLimit
          ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj V))).hom ≫
        limit.π (compareSmallDiag f ℱ V) k =
      (pointwiseRightKanExtensionIsPointwiseRightKanExtension
        (toFunctor (toGroupoids.map f)).op ℱ.obj
        (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))).isoLimit.hom ≫
        limit.π (compareBigDiag f ℱ V) ((compareIndexMap f V).obj k) := by
  let b := (pointwiseRightKanExtensionIsPointwiseRightKanExtension
    (toFunctor (toGroupoids.map f)).op ℱ.obj
    (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))).isoLimit
  let r := (AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces F).op.ranObjObjIsoLimit
    ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj V))
  change (𝟙 _ ≫ b.hom ≫ compareLimitHom f ℱ V ≫ r.inv ≫ 𝟙 _) ≫
    r.hom ≫ limit.π (compareSmallDiag f ℱ V) k =
      b.hom ≫ limit.π (compareBigDiag f ℱ V) ((compareIndexMap f V).obj k)
  simp only [Category.assoc, Category.id_comp, Category.comp_id,
    Iso.inv_hom_id_assoc]
  exact congrArg (fun z => b.hom ≫ z) (compareLimitHom_π f ℱ V k)


set_option backward.isDefEq.respectTransparency false in
/-- The comparison of comma objects commutes with restriction of the target chart. -/
theorem compareIndexMap_reindex {V W : smallEtaleSite G} (α : V ⟶ W) (k : compareSmallIndex f V) :
    (compareIndexMap f W).obj
        ((StructuredArrow.map ((etaleBaseChange f).map α).op).obj k) =
      (StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj
        ((compareIndexMap f V).obj k) := by
  apply StructuredArrow.obj_ext
    ((compareIndexMap f W).obj
      ((StructuredArrow.map ((etaleBaseChange f).map α).op).obj k))
    ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj
      ((compareIndexMap f V).obj k)) rfl
  simp only [eqToHom_refl]
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext
  apply Quiver.Hom.unop_inj
  change compareOverHom f ((StructuredArrow.map ((etaleBaseChange f).map α).op).obj k) =
    compareOverHom f k ≫ α.left
  have hp : etaleBaseChangeMapNat f α ≫ etaleBaseChangeSndNat f W =
      etaleBaseChangeSndNat f V ≫ yoneda.map α.left := pullback.lift_snd _ _ _
  change yonedaEquiv ((compareSmallToBaseChange f k ≫ etaleBaseChangeMapNat f α) ≫
    etaleBaseChangeSndNat f W) = _
  rw [Category.assoc, hp, ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise comparison commutes with restriction to a smaller target chart. -/
theorem compareBigSmall_app_naturality {V W : smallEtaleSite G} (α : V ⟶ W) :
    ((restrictEtale G).obj ((etalePushforward f).obj ℱ)).obj.map α.op ≫
        (compareBigSmall_app f ℱ V).hom =
      (compareBigSmall_app f ℱ W).hom ≫
        ((sheafPushforwardType f).obj ((restrictEtale F).obj ℱ)).obj.map α.op := by
  have hs (k : compareSmallIndex f V) :
      ((sheafPushforwardType f).obj ((restrictEtale F).obj ℱ)).obj.map α.op ≫
        ((smallEtaleToSpaces F).op.ranObjObjIsoLimit
          ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj V))).hom ≫
        limit.π (compareSmallDiag f ℱ V) k =
      ((smallEtaleToSpaces F).op.ranObjObjIsoLimit
          ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj W))).hom ≫
        limit.π (compareSmallDiag f ℱ W)
          ((StructuredArrow.map ((etaleBaseChange f).map α).op).obj k) := by
    exact compareRightKan_obj_π
      ((smallEtaleToSpaces F).op.isPointwiseRightKanExtensionRanCounit
        ((restrictEtale F).obj ℱ).obj _)
      ((smallEtaleToSpaces F).op.isPointwiseRightKanExtensionRanCounit
        ((restrictEtale F).obj ℱ).obj _)
      ((etaleBaseChange f).map α).op k
  have hb (j : compareBigIndex f V) :
      ((etalePushforward f).obj ℱ).obj.map
          ((GroupoidsOver.smallEtaleToGroupoids G).map α).op ≫
        (pointwiseRightKanExtensionIsPointwiseRightKanExtension
          (toFunctor (toGroupoids.map f)).op ℱ.obj
          (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))).isoLimit.hom ≫
        limit.π (compareBigDiag f ℱ V) j =
      (pointwiseRightKanExtensionIsPointwiseRightKanExtension
          (toFunctor (toGroupoids.map f)).op ℱ.obj
          (op ((GroupoidsOver.smallEtaleToGroupoids G).obj W))).isoLimit.hom ≫
        limit.π (compareBigDiag f ℱ W)
          ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj j) := by
    exact compareRightKan_obj_π
      (pointwiseRightKanExtensionIsPointwiseRightKanExtension
        (toFunctor (toGroupoids.map f)).op ℱ.obj _)
      (pointwiseRightKanExtensionIsPointwiseRightKanExtension
        (toFunctor (toGroupoids.map f)).op ℱ.obj _)
      ((GroupoidsOver.smallEtaleToGroupoids G).map α).op j
  apply (cancel_mono (((smallEtaleToSpaces F).op.ranObjObjIsoLimit
    ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj V))).hom)).mp
  apply limit.hom_ext
  intro k
  let k' := (StructuredArrow.map ((etaleBaseChange f).map α).op).obj k
  let j := (compareIndexMap f V).obj k
  let bV := (pointwiseRightKanExtensionIsPointwiseRightKanExtension
    (toFunctor (toGroupoids.map f)).op ℱ.obj
    (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))).isoLimit
  let bW := (pointwiseRightKanExtensionIsPointwiseRightKanExtension
    (toFunctor (toGroupoids.map f)).op ℱ.obj
    (op ((GroupoidsOver.smallEtaleToGroupoids G).obj W))).isoLimit
  let e := (compareIndexMap_reindex f α k).symm
  have he : (eqToHom e).right = 𝟙 _ := by
    rw [StructuredArrow.eqToHom_right]
    rfl
  have hw := limit.w (compareBigDiag f ℱ W) (eqToHom e)
  change limit.π (compareBigDiag f ℱ W)
      ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj j) ≫
      ℱ.obj.map (eqToHom e).right =
        limit.π (compareBigDiag f ℱ W) ((compareIndexMap f W).obj k') at hw
  rw [he] at hw
  have hw' : limit.π (compareBigDiag f ℱ W)
      ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj j) =
        limit.π (compareBigDiag f ℱ W) ((compareIndexMap f W).obj k') := by
    calc
      _ = limit.π (compareBigDiag f ℱ W)
          ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj j) ≫
          𝟙 _ := (Category.comp_id _).symm
      _ = limit.π (compareBigDiag f ℱ W)
          ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj j) ≫
          ℱ.obj.map (𝟙 _) :=
        congrArg (fun z => limit.π (compareBigDiag f ℱ W)
          ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj j) ≫ z)
          (ℱ.obj.map_id _).symm
      _ = _ := hw
  calc
    _ = ((restrictEtale G).obj ((etalePushforward f).obj ℱ)).obj.map α.op ≫
        bV.hom ≫ limit.π (compareBigDiag f ℱ V) j :=
      congrArg (fun z =>
        ((restrictEtale G).obj ((etalePushforward f).obj ℱ)).obj.map α.op ≫ z)
        (compareBigSmall_app_hom_π f ℱ V k)
    _ = bW.hom ≫ limit.π (compareBigDiag f ℱ W)
        ((StructuredArrow.map ((GroupoidsOver.smallEtaleToGroupoids G).map α).op).obj j) :=
      hb j
    _ = bW.hom ≫ limit.π (compareBigDiag f ℱ W) ((compareIndexMap f W).obj k') :=
      congrArg (fun z => bW.hom ≫ z) hw'
    _ = (compareBigSmall_app f ℱ W).hom ≫
        ((smallEtaleToSpaces F).op.ranObjObjIsoLimit
          ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj W))).hom ≫
        limit.π (compareSmallDiag f ℱ W) k' :=
      (compareBigSmall_app_hom_π f ℱ W k').symm
    _ = _ := congrArg (fun z => (compareBigSmall_app f ℱ W).hom ≫ z) (hs k).symm

/-- Underlying presheaf identification of the two composites. -/
def compareBigSmallPresheaf :
    ((restrictEtale G).obj ((etalePushforward f).obj ℱ)).obj ≅
      ((sheafPushforwardType f).obj ((restrictEtale F).obj ℱ)).obj :=
  NatIso.ofComponents (fun V => compareBigSmall_app f ℱ V.unop) (by
    intro V W α
    exact compareBigSmall_app_naturality f ℱ α.unop)

/-- The canonical identification
`(f_* ℱ)|_{G_étale} = f_small,* (ℱ |_{F_étale})` of sheaves on `G_étale`. -/
def compareBigSmall :
    (restrictEtale G).obj ((etalePushforward f).obj ℱ) ≅
      (sheafPushforwardType f).obj ((restrictEtale F).obj ℱ) where
  hom := CategoryTheory.ObjectProperty.homMk (compareBigSmallPresheaf f ℱ).hom
  inv := CategoryTheory.ObjectProperty.homMk (compareBigSmallPresheaf f ℱ).inv
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    ext V
    simp [compareBigSmallPresheaf]
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    ext V
    simp [compareBigSmallPresheaf]

/-- `compareBigSmall` is the sectionwise identification `compareBigSmall_app`. -/
theorem compareBigSmall_app_eq (V : smallEtaleSite G) :
    ((sheafToPresheaf (smallEtaleTopology G) (Type (u + 1))).mapIso
          (compareBigSmall f ℱ)).app (op V) =
      compareBigSmall_app f ℱ V :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identification is natural in the étale sheaf `ℱ`. -/
theorem compareBigSmall_natural
    {ℱ 𝒢 : Sheaf F.toGroupoids.etaleTopology (Type (u + 1))} (τ : ℱ ⟶ 𝒢) :
    (restrictEtale G).map ((etalePushforward f).map τ) ≫ (compareBigSmall f 𝒢).hom =
      (compareBigSmall f ℱ).hom ≫
        (sheafPushforwardType f).map ((restrictEtale F).map τ) := by
  have hs (V : smallEtaleSite G) (k : compareSmallIndex f V) :
        ((smallEtaleToSpaces F).op.ran.map
          ((restrictEtale F).map τ).hom).app (op ((etaleBaseChange f).obj V)) ≫
        ((smallEtaleToSpaces F).op.ranObjObjIsoLimit
          ((restrictEtale F).obj 𝒢).obj (op ((etaleBaseChange f).obj V))).hom ≫
        limit.π (compareSmallDiag f 𝒢 V) k =
        ((smallEtaleToSpaces F).op.ranObjObjIsoLimit
          ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj V))).hom ≫
        limit.π (compareSmallDiag f ℱ V) k ≫ τ.hom.app
          (op ((GroupoidsOver.smallEtaleToGroupoids F).obj k.right.unop)) := by
    exact compareRightKan_map_π
      ((smallEtaleToSpaces F).op.isPointwiseRightKanExtensionRanCounit
        ((restrictEtale F).obj ℱ).obj _)
      ((smallEtaleToSpaces F).op.isPointwiseRightKanExtensionRanCounit
        ((restrictEtale F).obj 𝒢).obj _)
      _ _ ((smallEtaleToSpaces F).op.ranCounit.naturality ((restrictEtale F).map τ).hom) k
  have hb (V : smallEtaleSite G) (j : compareBigIndex f V) :
      ((etalePushforward f).map τ).hom.app
          (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V)) ≫
        (pointwiseRightKanExtensionIsPointwiseRightKanExtension
          (toFunctor (toGroupoids.map f)).op 𝒢.obj
          (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))).isoLimit.hom ≫
        limit.π (compareBigDiag f 𝒢 V) j =
        (pointwiseRightKanExtensionIsPointwiseRightKanExtension
          (toFunctor (toGroupoids.map f)).op ℱ.obj
          (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))).isoLimit.hom ≫
        limit.π (compareBigDiag f ℱ V) j ≫ τ.hom.app j.right := by
    exact compareRightKan_map_π
      (pointwiseRightKanExtensionIsPointwiseRightKanExtension
        (toFunctor (toGroupoids.map f)).op ℱ.obj _)
      (pointwiseRightKanExtensionIsPointwiseRightKanExtension
        (toFunctor (toGroupoids.map f)).op 𝒢.obj _)
      _ τ.hom (liftOfIsRightKanExtension_fac _ _ _ _) j
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply (cancel_mono (((smallEtaleToSpaces F).op.ranObjObjIsoLimit
    ((restrictEtale F).obj 𝒢).obj (op ((etaleBaseChange f).obj V.unop))).hom)).mp
  apply limit.hom_ext
  intro k
  let j := (compareIndexMap f V.unop).obj k
  let bℱ := (pointwiseRightKanExtensionIsPointwiseRightKanExtension
    (toFunctor (toGroupoids.map f)).op ℱ.obj
    (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V.unop))).isoLimit
  let b𝒢 := (pointwiseRightKanExtensionIsPointwiseRightKanExtension
    (toFunctor (toGroupoids.map f)).op 𝒢.obj
    (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V.unop))).isoLimit
  calc
    _ = ((etalePushforward f).map τ).hom.app
        (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V.unop)) ≫
        b𝒢.hom ≫ limit.π (compareBigDiag f 𝒢 V.unop) j :=
      congrArg (fun z => ((etalePushforward f).map τ).hom.app
        (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V.unop)) ≫ z)
        (compareBigSmall_app_hom_π f 𝒢 V.unop k)
    _ = bℱ.hom ≫ limit.π (compareBigDiag f ℱ V.unop) j ≫ τ.hom.app j.right :=
      hb V.unop j
    _ = ((compareBigSmall_app f ℱ V.unop).hom ≫
        ((smallEtaleToSpaces F).op.ranObjObjIsoLimit
          ((restrictEtale F).obj ℱ).obj (op ((etaleBaseChange f).obj V.unop))).hom ≫
        limit.π (compareSmallDiag f ℱ V.unop) k) ≫ τ.hom.app j.right :=
      congrArg (fun z => z ≫ τ.hom.app j.right)
        (compareBigSmall_app_hom_π f ℱ V.unop k).symm
    _ = _ := congrArg (fun z => (compareBigSmall_app f ℱ V.unop).hom ≫ z)
      (hs V.unop k).symm


end CompareTypeSucc

end AlgebraicGeometry.AlgebraicSpace
