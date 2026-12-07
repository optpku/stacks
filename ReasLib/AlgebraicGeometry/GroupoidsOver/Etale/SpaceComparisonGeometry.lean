module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SpaceRestriction

/-!
# Geometry of the represented big-versus-small étale comparison

The comma arrows, atlas, and its pullbacks give geometric charts independent
of direct-image coefficient universes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Opposite FiberedCategoryOver.Groupoids
open CategoryTheory.CategoryOfElements CategoryTheory.Sheaf.InternalModule
open Limits.Types
open scoped Bicategory

noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

/-- The comma category computing `f_* ℱ` at the tautological object `u_G(V)`. -/
abbrev compareBigIndex {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :=
  StructuredArrow (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))
    (toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.op

/-- The comma category computing `f_small,* (ℱ |_{F_étale})` at `V ×_G F`. -/
abbrev compareSmallIndex {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :=
  StructuredArrow (op ((etaleBaseChange f).obj V)) (AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces F).op

/-- The Kan-extension diagram for the CFG pushforward at `u_G(V)`. -/
abbrev compareBigDiag {F G : AlgebraicSpace S} (f : F ⟶ G)
    (ℱ : Sheaf F.toGroupoids.etaleTopology (Type (u + 1))) (V : smallEtaleSite G) :
    compareBigIndex f V ⥤ Type (u + 1) :=
  StructuredArrow.proj (op ((GroupoidsOver.smallEtaleToGroupoids G).obj V))
      (toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.op ⋙
    ℱ.obj

/-- The Kan-extension diagram for the small étale pushforward at `V ×_G F`. -/
abbrev compareSmallDiag {F G : AlgebraicSpace S} (f : F ⟶ G)
    (ℱ : Sheaf F.toGroupoids.etaleTopology (Type (u + 1))) (V : smallEtaleSite G) :
    compareSmallIndex f V ⥤ Type (u + 1) :=
  StructuredArrow.proj (op ((etaleBaseChange f).obj V)) (AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces F).op ⋙
    ((restrictEtale F).obj ℱ).obj

/-- The underlying scheme over `S` of a comma object computing `f_* ℱ` at `u_G(V)`. -/
def compareBigScheme {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (k : compareSmallIndex f V) : Over S :=
  k.right.unop.left

/-- The morphism `ofOver U ⟶ V ×_G F` underlying a comma object of the small
étale pushforward diagram. -/
def compareSmallToBaseChange {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (k : compareSmallIndex f V) :
    ofOver (compareBigScheme f k) ⟶ etaleBaseChangeSpace f V :=
  k.hom.unop.left

/-- The morphism in `Over S` from the domain of a small-étale comma object to `V`,
obtained by Yoneda from the projection `U ⟶ V ×_G F ⟶ V`. -/
def compareOverHom {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (k : compareSmallIndex f V) : compareBigScheme f k ⟶ V.left :=
  yonedaEquiv (compareSmallToBaseChange f k ≫ etaleBaseChangeSnd f V)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism `f(u_F(U)) ⟶ u_G(V)` in `G.toGroupoids` induced by a scheme
étale over `F` lying over `V ×_G F`. -/
def compareIndexHom {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (k : compareSmallIndex f V) :
    (toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.obj
        ((GroupoidsOver.smallEtaleToGroupoids F).obj k.right.unop) ⟶
      (GroupoidsOver.smallEtaleToGroupoids G).obj V :=
  (homMk
      (unop ((GroupoidsOver.smallEtaleToGroupoids G).obj V))
      (unop ((toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.obj
          ((GroupoidsOver.smallEtaleToGroupoids F).obj k.right.unop)))
      (compareOverHom f k).op (by
        change G.functorOfPoints.map (compareOverHom f k).op (yonedaEquiv V.hom) =
          f.app _ (yonedaEquiv k.right.unop.hom)
        rw [yonedaEquiv_naturality, ← yonedaEquiv_comp]
        apply congrArg yonedaEquiv
        have hy : yoneda.map (compareOverHom f k) =
            compareSmallToBaseChange f k ≫ etaleBaseChangeSnd f V := by
          apply yonedaEquiv.injective
          exact (yonedaEquiv_yoneda_map _).trans rfl
        change yoneda.map (compareOverHom f k) ≫ homFunctor V.hom =
          homFunctor k.right.unop.hom ≫ homFunctor f
        rw [hy]
        change (homFunctor (compareSmallToBaseChange f k) ≫
            pullback.snd (homFunctor f) (homFunctor V.hom)) ≫ homFunctor V.hom = _
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        have hw := k.hom.unop.w
        change homFunctor (compareSmallToBaseChange f k) ≫
          pullback.fst (homFunctor f) (homFunctor V.hom) = homFunctor k.right.unop.hom at hw
        rw [hw])).op

/-- The morphism in `G.totalᵒᵖ` presenting a small-étale comma object as a
comma object for the CFG pushforward. -/
def compareIndexArrow {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (k : compareSmallIndex f V) :
    op ((GroupoidsOver.smallEtaleToGroupoids G).obj V) ⟶
      (toCartesianBasedFunctor (toGroupoids.map f)).toFunctor.op.obj
        (op ((GroupoidsOver.smallEtaleToGroupoids F).obj k.right.unop)) :=
  (compareIndexHom f k).op

/-- The functor from the small-étale Kan comma category to the CFG Kan comma
category, sending `U → V ×_G F` to the tautological object `u_F(U)`. -/
def compareIndexMap {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    compareSmallIndex f V ⥤ compareBigIndex f V where
  obj k := StructuredArrow.mk (compareIndexArrow f k)
  map {k k'} α :=
    StructuredArrow.homMk ((GroupoidsOver.smallEtaleToGroupoids F).map α.right.unop).op (by
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      apply CategoryOfElements.ext
      apply Quiver.Hom.unop_inj
      change α.right.unop.left ≫ compareOverHom f k = compareOverHom f k'
      have hw := congrArg (fun q => q.unop.left) α.w
      change yoneda.map α.right.unop.left ≫ compareSmallToBaseChange f k =
        compareSmallToBaseChange f k' at hw
      change (yoneda.obj V.left).map α.right.unop.left.op
          (yonedaEquiv (compareSmallToBaseChange f k ≫ etaleBaseChangeSnd f V)) =
        yonedaEquiv (compareSmallToBaseChange f k' ≫ etaleBaseChangeSnd f V)
      rw [yonedaEquiv_naturality, ← Category.assoc, hw]
      rfl)
  map_id _ := by aesop_cat
  map_comp _ _ := by aesop_cat

/-- The Kan-extension diagrams are identified after restriction along `compareIndexMap`,
because sections of `ℱ |_{F_étale}` at `U` are sections of `ℱ` at `u_F(U)`. -/
def compareDiagIso {F G : AlgebraicSpace S} (f : F ⟶ G)
    (ℱ : Sheaf F.toGroupoids.etaleTopology (Type (u + 1))) (V : smallEtaleSite G) :
    compareIndexMap f V ⋙ compareBigDiag f ℱ V ≅ compareSmallDiag f ℱ V :=
  NatIso.ofComponents (fun k => Iso.refl _) (by aesop_cat)

/-- The scheme `U₀ = atlas_F ×_G V` covering `V ×_G F`. -/
def coverScheme {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) : Over S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlas (homFunctor f) V.hom G.representableDiagonal
    (AtlasInput.map F) (𝟙 _)

/-- The structure morphism `U₀ ⟶ F`. -/
def coverHom {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    ofOver (coverScheme f V) ⟶ F :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlasFst (homFunctor f) V.hom G.representableDiagonal
      (AtlasInput.map F) (𝟙 _) ≫
    AtlasInput.map F

set_option backward.isDefEq.respectTransparency false in
/-- The covering morphism `U₀ ⟶ F` is étale, as the composite of a pullback of
the chosen étale atlas `AtlasInput.map F` with that atlas morphism. -/
instance coverHom_isEtale {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    Etale (coverHom f V) := by
  letI := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda) (MorphismProperty.over (X := S)
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}))
  have hv : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf V.hom := by
    simpa only [Category.id_comp] using
      V.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.left)
  have hp := MorphismProperty.of_isPullback
    (pullbackOverAtlas_isPullback (homFunctor f) V.hom G.representableDiagonal
      (AtlasInput.map F) (𝟙 _)).flip hv
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition :=
    ⟨fun a b ha hb => (inferInstance : MorphismProperty.IsMultiplicative
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u})).comp_mem
        a.left b.left ha hb⟩
  letI := MorphismProperty.relative_isStableUnderComposition
    (F := yoneda) (MorphismProperty.over (X := S)
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}))
  have hc : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (coverHom f V) :=
    MorphismProperty.comp_mem _ _ _ hp (AtlasInput.representableEtale F)
  exact ⟨fun φ hφ => MorphismProperty.comp_mem _ _ _ hφ hc⟩

/-- The object of `F_étale` classified by the covering morphism `U₀ ⟶ F`. -/
def coverSite {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    smallEtaleSite F :=
  smallEtaleSite.mk (coverHom f V)

/-- The morphism `U₀ ⟶ V ×_G F` of algebraic spaces. -/
def coverToBaseChange {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    ofOver (coverScheme f V) ⟶ etaleBaseChangeSpace f V :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlasHom (homFunctor f) V.hom G.representableDiagonal
    (AtlasInput.map F) (𝟙 _)

/-- The covering object as a morphism of the spaces étale site of `F`. -/
def coverOverHom {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    (AlgebraicGeometry.AlgebraicSpace.smallEtaleToSpaces F).obj (coverSite f V) ⟶ (etaleBaseChange f).obj V :=
  MorphismProperty.Over.homMk (coverToBaseChange f V) (by
    change pullbackOverAtlasHom (homFunctor f) V.hom G.representableDiagonal
        (AtlasInput.map F) (𝟙 _) ≫ pullback.fst (homFunctor f) (homFunctor V.hom) = _
    exact pullback.lift_fst _ _ _)

/-- The covering object as a comma object of the small étale pushforward diagram. -/
def coverIndex {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    compareSmallIndex f V :=
  StructuredArrow.mk (op (coverOverHom f V))

/-- The underlying scheme of a CFG comma object computing `f_* ℱ` at `u_G(V)`. -/
def compareBigDomain {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) : Over S :=
  (unop (j.right.unop)).1.unop

/-- The Yoneda section of a CFG comma object. -/
def compareBigSection {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    F.functorOfPoints.obj (op (compareBigDomain f j)) :=
  (unop (j.right.unop)).2

/-- The morphism `T ⟶ F` classified by a CFG comma object. -/
def compareBigToF {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    ofOver (compareBigDomain f j) ⟶ F :=
  yonedaEquiv.symm (compareBigSection f j)

/-- The actual map from a CFG comma chart to the specified target scheme. -/
def compareBigToTarget {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) : compareBigDomain f j ⟶ V.left :=
  j.hom.unop.unop.val.unop

/-- The comma chart maps to `F ×_G V` using both its source section and its
specified arrow to `V`. -/
def compareBigToBaseChange {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    ofOver (compareBigDomain f j) ⟶ etaleBaseChangeSpace f V :=
  pullback.lift (homFunctor (compareBigToF f j))
    (homFunctor (ofOverMap (compareBigToTarget f j))) (by
      apply yonedaEquiv.injective
      change f.app _ (yonedaEquiv (yonedaEquiv.symm (compareBigSection f j))) =
        yonedaEquiv (yoneda.map (compareBigToTarget f j) ≫ V.hom)
      rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality]
      exact j.hom.unop.unop.property.symm)

/-- Pull the atlas of `F ×_G V` back along the actual comma-chart map into that fibre. -/
def compareFibreScheme {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) : Over S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlas (compareBigToBaseChange f j) (coverToBaseChange f V)
    (etaleBaseChangeSpace f V).representableDiagonal (𝟙 _) (𝟙 _)

/-- The projection `T ×_{F ×_G V} U₀ ⟶ T`. -/
def compareFibreToDomain {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    yoneda.obj (compareFibreScheme f j) ⟶ yoneda.obj (compareBigDomain f j) :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlasFst (compareBigToBaseChange f j) (coverToBaseChange f V)
    (etaleBaseChangeSpace f V).representableDiagonal (𝟙 _) (𝟙 _)

/-- The projection `T ×_{F ×_G V} U₀ ⟶ U₀`. -/
def compareFibreToCoverScheme {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    compareFibreScheme f j ⟶ coverScheme f V :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlasSnd (compareBigToBaseChange f j) (coverToBaseChange f V)
    (etaleBaseChangeSpace f V).representableDiagonal (𝟙 _) (𝟙 _)

/-- The morphism `T ×_{F ×_G V} U₀ ⟶ F`. -/
def compareFibreHom {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    ofOver (compareFibreScheme f j) ⟶ F :=
  yoneda.map (compareFibreToCoverScheme f j) ≫ coverHom f V

/-- The object of `S_F` classified by `T ×_{F ×_G V} U₀ ⟶ F`. -/
def compareFibreObj {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) : F.toGroupoids.total :=
  op ⟨op (compareFibreScheme f j),
    yonedaEquiv (compareFibreHom f j)⟩

/-- The morphism `T ×_{F ×_G V} U₀ ⟶ U₀` in `S_F`. -/
def compareFibreToCover {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    compareFibreObj f j ⟶ (GroupoidsOver.smallEtaleToGroupoids F).obj (coverSite f V) :=
  (homMk
      (unop ((GroupoidsOver.smallEtaleToGroupoids F).obj (coverSite f V)))
      (unop (compareFibreObj f j))
      (compareFibreToCoverScheme f j).op (by
        change F.functorOfPoints.map (compareFibreToCoverScheme f j).op
          (yonedaEquiv (coverHom f V)) = yonedaEquiv (compareFibreHom f j)
        exact yonedaEquiv_naturality (coverHom f V) (compareFibreToCoverScheme f j))).op

set_option backward.isDefEq.respectTransparency false in
/-- The morphism `T ×_{F ×_G V} U₀ ⟶ T` in `S_F`. -/
def compareFibreToBig {F G : AlgebraicSpace S} (f : F ⟶ G) {V : smallEtaleSite G}
    (j : compareBigIndex f V) :
    compareFibreObj f j ⟶ j.right.unop :=
  (homMk
      (unop (j.right.unop))
      (unop (compareFibreObj f j))
      (yonedaEquiv (compareFibreToDomain f j)).op (by
        let a : yoneda.obj (compareBigDomain f j) ⟶ F.functorOfPoints :=
          yonedaEquiv.symm (compareBigSection f j)
        let b : yoneda.obj (coverScheme f V) ⟶ F.functorOfPoints := coverHom f V
        let t := compareFibreToDomain f j
        let p := yoneda.map (compareFibreToCoverScheme f j)
        let q : yoneda.obj (compareBigDomain f j) ⟶ etaleBaseChangeFunctorOfPoints f V :=
          compareBigToBaseChange f j
        let r : yoneda.obj (coverScheme f V) ⟶ etaleBaseChangeFunctorOfPoints f V :=
          coverToBaseChange f V
        let π := pullback.fst (homFunctor f) (homFunctor V.hom)
        have hp : t ≫ q = p ≫ r :=
          (pullbackOverAtlas_isPullback (compareBigToBaseChange f j)
            (coverToBaseChange f V) (etaleBaseChangeSpace f V).representableDiagonal
            (𝟙 _) (𝟙 _)).w
        have hq : q ≫ π = a := pullback.lift_fst _ _ _
        have hr : r ≫ π = b := pullback.lift_fst _ _ _
        have hc : t ≫ a = p ≫ b :=
          (congrArg (fun z => t ≫ z) hq.symm).trans
            ((Category.assoc t q π).symm.trans
              ((congrArg (fun z => z ≫ π) hp).trans
                ((Category.assoc p r π).trans (congrArg (fun z => p ≫ z) hr))))
        have hy : yoneda.map (yonedaEquiv t) = t := by
          apply yonedaEquiv.injective
          exact yonedaEquiv_yoneda_map _
        change F.functorOfPoints.map (yonedaEquiv t).op
          (compareBigSection f j) = yonedaEquiv (compareFibreHom f j)
        have hs : yonedaEquiv a = compareBigSection f j := Equiv.apply_symm_apply _ _
        rw [← hs, yonedaEquiv_naturality, hy]
        exact congrArg yonedaEquiv hc)).op

set_option backward.isDefEq.respectTransparency false in
/-- The covering family `{T ×_{F ×_G V} U₀ ⟶ T}` is an étale covering in `S_F`. -/
theorem compareFibre_cover_mem {F G : AlgebraicSpace S} (f : F ⟶ G)
    {V : smallEtaleSite G} (j : compareBigIndex f V) :
    Sieve.ofArrows (fun _ : Unit => compareFibreObj f j)
        (fun _ => compareFibreToBig f j) ∈
      F.toGroupoids.etaleTopology (j.right.unop) := by
  let J := Scheme.etaleTopology.over S
  have hcover : Presheaf.IsLocallySurjective J (coverToBaseChange f V) :=
    pullbackOverAtlasHom_locallySurjective (homFunctor f) V.hom G.representableDiagonal
      (AtlasInput.map F) (𝟙 _) (AtlasInput.locallySurjective F) (inferInstance)
  have sq := pullbackOverAtlas_isPullback (compareBigToBaseChange f j)
    (coverToBaseChange f V) (etaleBaseChangeSpace f V).representableDiagonal (𝟙 _) (𝟙 _)
  have hdomain : Presheaf.IsLocallySurjective J (compareFibreToDomain f j) := by
    constructor
    intro T x
    refine J.superset_covering ?_
      (hcover.imageSieve_mem ((compareBigToBaseChange f j).app (op T) x))
    intro W g hg
    obtain ⟨a, ha⟩ := hg
    obtain ⟨z, hz, _⟩ := Types.exists_of_isPullback
      (sq.map ((evaluation _ _).obj (op W)))
      ((yoneda.obj (compareBigDomain f j)).map g.op x) a (by
        change (compareBigToBaseChange f j).app _
            ((yoneda.obj (compareBigDomain f j)).map g.op x) =
          (coverToBaseChange f V).app _ a
        rw [ha]
        exact (compareBigToBaseChange f j).naturality_apply g.op x)
    exact ⟨z, hz⟩
  apply (GroupoidsOver.ofArrows_mem_associatedTopology_iff F.toGroupoids
    StandardTopology.etale (fun _ : Unit => compareFibreObj f j)
    (fun _ => compareFibreToBig f j)).mpr
  change Sieve.ofArrows (fun _ : Unit => compareFibreScheme f j)
    (fun _ => yonedaEquiv (compareFibreToDomain f j)) ∈ J (compareBigDomain f j)
  refine J.superset_covering ?_ (hdomain.imageSieve_mem (𝟙 (compareBigDomain f j)))
  intro W g hg
  obtain ⟨a, ha⟩ := hg
  change (compareFibreToDomain f j).app (op W) a = g ≫ 𝟙 _ at ha
  rw [Category.comp_id] at ha
  have hfac : a ≫ yonedaEquiv (compareFibreToDomain f j) = g :=
    (map_yonedaEquiv (compareFibreToDomain f j) a).trans ha
  exact (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨(), a, hfac.symm⟩

end AlgebraicGeometry.AlgebraicSpace
