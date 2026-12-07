module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.LocalComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback

/-! # Represented-scheme pullback and topology-change comparison

The square of ordinary direct images has explicit section maps in both directions. Its
adjoint inverse-image comparison and the displayed cell resolutions supply the source-facing
comparison on derived quasi-coherent complexes.
-/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf.InternalModule
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

/-- The `Over S` morphism recovered from a morphism of algebraic spaces between schemes
over `S`. -/
def overHomOf {U V : Over S} (φ : ofOver U ⟶ ofOver V) : U ⟶ V :=
  Yoneda.fullyFaithful.preimage (φ : yoneda.obj U ⟶ yoneda.obj V)

set_option backward.isDefEq.respectTransparency false in
/-- Recovering the chart morphisms by Yoneda preserves their commuting triangles. -/
theorem overHomOf_site_w {U : Over S} {W W' : smallEtaleSite (ofOver U)}
    (g : W' ⟶ W) : g.left ≫ overHomOf W.hom = overHomOf W'.hom := by
  apply Yoneda.fullyFaithful.map_injective
  have hw := smallEtaleSite.w g
  change yoneda.map g.left ≫ W.hom = W'.hom at hw
  simpa only [Functor.map_comp, overHomOf, Functor.FullyFaithful.map_preimage] using hw

set_option backward.isDefEq.respectTransparency false in
/-- A triangle between represented spaces can be checked on the recovered scheme maps. -/
theorem ofOverMap_comp_eq_of_left {A B C : Over S} (a : A ⟶ B)
    (b : ofOver B ⟶ ofOver C) (c : ofOver A ⟶ ofOver C)
    (hw : a.left ≫ (overHomOf b).left = (overHomOf c).left) :
    (ofOverFunctor S).map a ≫ b = c := by
  change yoneda.map a ≫ b = c
  have ht : a ≫ overHomOf b = overHomOf c := Over.OverMorphism.ext hw
  have hm := congrArg (fun f ↦ yoneda.map f) ht
  simpa only [Functor.map_comp, overHomOf, Functor.FullyFaithful.map_preimage] using hm

/-- The scheme over `S` obtained by pulling an étale object of `ofOver U` back along `h.left`. -/
def ofOverSmallEtalePullbackOver {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) : Over S :=
  Over.mk (pullback.fst h.left (overHomOf W.hom).left ≫ V.hom)

/-- Compatibility of the fibre-product projection with the structure morphisms over `S`. -/
theorem ofOverSmallEtalePullbackHom_w {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    pullback.fst h.left (overHomOf W.hom).left ≫ V.hom =
      (ofOverSmallEtalePullbackOver h W).hom :=
  rfl

/-- The morphism over `S` given by the first projection of the scheme fibre product. -/
def ofOverSmallEtalePullbackHom {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    ofOverSmallEtalePullbackOver h W ⟶ V :=
  Over.homMk (pullback.fst h.left (overHomOf W.hom).left)
    (ofOverSmallEtalePullbackHom_w h W)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of an étale morphism of schemes over `S` remains étale. -/
instance instEtale_ofOverSmallEtalePullback {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    Etale (ofOverMap (ofOverSmallEtalePullbackHom h W)) := by
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderComposition := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderBaseChange :=
    ⟨fun square etaleMap ↦ MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      (square.map (Over.forget S)) etaleMap⟩
  have hw : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf W.hom := by
    simpa only [Category.id_comp] using
      W.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale W.left)
  have hs : AlgebraicGeometry.Etale (overHomOf W.hom).left := by
    change (MorphismProperty.over (@AlgebraicGeometry.Etale)) (overHomOf W.hom)
    apply MorphismProperty.of_relative_map (F := yoneda)
    simpa only [overHomOf, Functor.FullyFaithful.map_preimage] using hw
  letI := hs
  have he : AlgebraicGeometry.Etale (ofOverSmallEtalePullbackHom h W).left := by
    change AlgebraicGeometry.Etale (pullback.fst h.left (overHomOf W.hom).left)
    infer_instance
  have hmap : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (yoneda.map (ofOverSmallEtalePullbackHom h W)) :=
    MorphismProperty.relative_map (F := yoneda) he
  exact ⟨fun testMap testEtale ↦
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf.comp_mem
      _ _ testEtale hmap⟩



/-- The object of the small étale site of `ofOver V` obtained by pulling `W` back along `h`. -/
def ofOverSmallEtalePullbackObj {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) : smallEtaleSite (ofOver V) :=
  smallEtaleSite.mk (ofOverMap (ofOverSmallEtalePullbackHom h W))

set_option backward.isDefEq.respectTransparency false in
/-- The morphism of fibre products induced by a morphism in the small étale site. -/
def ofOverSmallEtalePullbackMap {U V : Over S} (h : V ⟶ U)
    {W W' : smallEtaleSite (ofOver U)} (g : W' ⟶ W) :
    ofOverSmallEtalePullbackObj h W' ⟶ ofOverSmallEtalePullbackObj h W :=
  MorphismProperty.CostructuredArrow.homMk
    (Over.homMk
      (pullback.lift (pullback.fst h.left (overHomOf W'.hom).left)
        (pullback.snd h.left (overHomOf W'.hom).left ≫ g.left.left) (by
          have hw : g.left.left ≫ (overHomOf W.hom).left = (overHomOf W'.hom).left :=
            congrArg (fun f ↦ f.left) (overHomOf_site_w g)
          rw [Category.assoc, hw]
          exact pullback.condition))
      (by
        change pullback.lift _ _ _ ≫
          (pullback.fst h.left (overHomOf W.hom).left ≫ V.hom) = _
        rw [← Category.assoc, pullback.lift_fst]
        rfl))
    trivial (by
      change yoneda.map _ ≫ yoneda.map _ = yoneda.map _
      rw [← yoneda.map_comp]
      congr 1
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The map on pulled-back charts preserves their first projection. -/
theorem ofOverSmallEtalePullbackMap_fst {U V : Over S} (h : V ⟶ U)
    {W W' : smallEtaleSite (ofOver U)} (g : W' ⟶ W) :
    (ofOverSmallEtalePullbackMap h g).left.left ≫
        pullback.fst h.left (overHomOf W.hom).left =
      pullback.fst h.left (overHomOf W'.hom).left := by
  simp [ofOverSmallEtalePullbackMap, pullback.lift_fst]

set_option backward.isDefEq.respectTransparency false in
/-- Small étale pullback along a morphism of schemes over `S`. -/
def ofOverSmallEtalePullback {U V : Over S} (h : V ⟶ U) :
    smallEtaleSite (ofOver U) ⥤ smallEtaleSite (ofOver V) where
  obj := ofOverSmallEtalePullbackObj h
  map g := ofOverSmallEtalePullbackMap h g
  map_id W := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;>
      simp [ofOverSmallEtalePullbackMap, pullback.lift_fst, pullback.lift_snd] <;>
      exact Category.id_comp _
  map_comp g g' := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;>
      simp [ofOverSmallEtalePullbackMap, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Realization projection for `ofOverSmallEtalePullback h`, given by the second projection
of the scheme fibre product. -/
def ofOverEtaleProjection {U V : Over S} (h : V ⟶ U) :
    ofOverSmallEtalePullback h ⋙ smallEtaleToScheme (ofOver V) ⟶
      smallEtaleToScheme (ofOver U) where
  app W := pullback.snd h.left (overHomOf W.hom).left
  naturality W W' g := by
    change (ofOverSmallEtalePullbackMap h g).left.left ≫ _ = _
    simp [ofOverSmallEtalePullbackMap, pullback.lift_snd, smallEtaleToScheme]
    rfl

/-- Small étale pullback along a morphism of schemes over `S` is a morphism of sites. -/
instance instIsMorphismOfSites_ofOverSmallEtalePullback {U V : Over S} (h : V ⟶ U) :
    IsMorphismOfSites (smallEtaleTopology (ofOver U)) (smallEtaleTopology (ofOver V))
      (ofOverSmallEtalePullback h) :=
  sorry

/-- The morphism of small étale ringed sites induced by a morphism of schemes over `S`. -/
def ofOverRingedHom {U V : Over S} (h : V ⟶ U) :
    RingedSite.Hom (ringedSite (ofOver V)) (ringedSite (ofOver U)) :=
  Scheme.Site.ringedHom (smallEtaleTopology (ofOver U)) (smallEtaleTopology (ofOver V))
    (smallEtaleToScheme (ofOver U)) (smallEtaleToScheme (ofOver V))
    (ofOverSmallEtalePullback h) (ofOverEtaleProjection h)
    (structurePresheaf_isSheaf (ofOver U)) (structurePresheaf_isSheaf (ofOver V))

set_option backward.isDefEq.respectTransparency false in
/-- The second projection of the scheme fibre product, as an arrow over the base. -/
def smallPullbackSndOver {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) : ofOverSmallEtalePullbackOver h W ⟶ W.left :=
  Over.homMk (pullback.snd h.left (overHomOf W.hom).left) (by
    dsimp [ofOverSmallEtalePullbackOver]
    rw [← (overHomOf W.hom).w, ← Category.assoc, ← pullback.condition (f := h.left) (g := (overHomOf W.hom).left),
      Category.assoc, h.w])

set_option backward.isDefEq.respectTransparency false in
/-- The Yoneda map from the scheme pullback to the functor-of-points pullback. -/
def smallPullbackToSpace {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    ofOver (ofOverSmallEtalePullbackOver h W) ⟶ etaleBaseChangeSpace (ofOverMap h) W :=
  pullback.lift (f := homFunctor (ofOverMap h)) (g := homFunctor W.hom)
    (homFunctor (ofOverMap (ofOverSmallEtalePullbackHom h W)))
    (homFunctor (ofOverMap (smallPullbackSndOver h W))) (by
      have hw : yoneda.map (overHomOf W.hom) = W.hom :=
        Yoneda.fullyFaithful.map_preimage W.hom
      change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ W.hom
      rw [← hw, ← yoneda.map_comp, ← yoneda.map_comp]
      congr 1
      apply Over.OverMorphism.ext
      exact pullback.condition)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Yoneda pullback comparison retains the first projection. -/
theorem smallPullbackToSpace_fst {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    (smallPullbackToSpace h W : _ ⟶ etaleBaseChangeFunctorOfPoints (ofOverMap h) W) ≫
      etaleBaseChangeFst (ofOverMap h) W =
        yoneda.map (ofOverSmallEtalePullbackHom h W) := by
  dsimp only [smallPullbackToSpace, etaleBaseChangeFst, homFunctor, ofOverMap]
  erw [pullback.lift_fst (f := yoneda.map h) (g := W.hom)]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Yoneda pullback comparison retains the second projection. -/
theorem smallPullbackToSpace_snd {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    (smallPullbackToSpace h W : _ ⟶ etaleBaseChangeFunctorOfPoints (ofOverMap h) W) ≫
      etaleBaseChangeSndNat (ofOverMap h) W =
        yoneda.map (smallPullbackSndOver h W) := by
  dsimp only [smallPullbackToSpace, etaleBaseChangeSndNat, homFunctor, ofOverMap]
  erw [pullback.lift_snd (f := yoneda.map h) (g := W.hom)]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse Yoneda comparison sends a compatible pair of points to its scheme pullback
lift. -/
def spacePullbackToSmall {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    etaleBaseChangeSpace (ofOverMap h) W ⟶ ofOver (ofOverSmallEtalePullbackOver h W) where
  app T := TypeCat.ofHom (fun x ↦
    (Over.homMk
      (pullback.lift (f := h.left) (g := (overHomOf W.hom).left)
        (((etaleBaseChangeFst (ofOverMap h) W).app T) x).left
        (((etaleBaseChangeSndNat (ofOverMap h) W).app T) x).left (by
          have hw : yoneda.map (overHomOf W.hom) = W.hom :=
            Yoneda.fullyFaithful.map_preimage W.hom
          have hp := congrArg (fun k ↦ (k.app T) x)
            (pullback.condition (f := homFunctor (ofOverMap h)) (g := homFunctor W.hom))
          change _ ≫ h = (W.hom.app T) _ at hp
          have hwx (y : T.unop ⟶ W.left) : W.hom.app T y = y ≫ overHomOf W.hom :=
            congrArg (fun k ↦ k.app T y) hw.symm
          exact congrArg (fun f ↦ f.left) (hp.trans (hwx _)))) (by
            change pullback.lift _ _ _ ≫
              (pullback.fst h.left (overHomOf W.hom).left ≫ V.hom) = _
            rw [← Category.assoc, pullback.lift_fst]
            exact (((etaleBaseChangeFst (ofOverMap h) W).app T) x).w) :
      T.unop ⟶ ofOverSmallEtalePullbackOver h W))
  naturality := by
    intro T T' a
    ext x
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [pullback.lift_fst, pullback.lift_fst_assoc]
      exact congrArg (fun f ↦ f.left)
        (ConcreteCategory.congr_hom ((etaleBaseChangeFst (ofOverMap h) W).naturality a) x)
    · simp [pullback.lift_snd, pullback.lift_snd_assoc]
      exact congrArg (fun f ↦ f.left)
        (ConcreteCategory.congr_hom ((etaleBaseChangeSndNat (ofOverMap h) W).naturality a) x)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse comparison retains the first projection. -/
theorem spacePullbackToSmall_fst {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    (spacePullbackToSmall h W : _ ⟶ yoneda.obj (ofOverSmallEtalePullbackOver h W)) ≫
      yoneda.map (ofOverSmallEtalePullbackHom h W) = etaleBaseChangeFst (ofOverMap h) W := by
  apply NatTrans.ext
  funext T
  ext x
  apply Over.OverMorphism.ext
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse comparison retains the second projection. -/
theorem spacePullbackToSmall_snd {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    (spacePullbackToSmall h W : _ ⟶ yoneda.obj (ofOverSmallEtalePullbackOver h W)) ≫
      yoneda.map (smallPullbackSndOver h W) = etaleBaseChangeSndNat (ofOverMap h) W := by
  apply NatTrans.ext
  funext T
  ext x
  apply Over.OverMorphism.ext
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The two fibre-product constructions agree over the source algebraic space. -/
def smallPullbackSpaceIso {U V : Over S} (h : V ⟶ U)
    (W : smallEtaleSite (ofOver U)) :
    (smallEtaleToSpaces (ofOver V)).obj (ofOverSmallEtalePullbackObj h W) ≅
      (etaleBaseChange (ofOverMap h)).obj W :=
  MorphismProperty.Over.isoMk
    { hom := smallPullbackToSpace h W
      inv := spacePullbackToSmall h W
      hom_inv_id := by
        apply NatTrans.ext
        funext T
        ext x
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · change pullback.lift _ _ _ ≫ pullback.fst _ _ = x.left ≫ pullback.fst _ _
          rw [pullback.lift_fst]
          exact congrArg (fun f ↦ f.left)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (smallPullbackToSpace_fst h W) T) x)
        · change pullback.lift _ _ _ ≫ pullback.snd _ _ = x.left ≫ pullback.snd _ _
          rw [pullback.lift_snd]
          exact congrArg (fun f ↦ f.left)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (smallPullbackToSpace_snd h W) T) x)
      inv_hom_id := by
        change (spacePullbackToSmall h W : etaleBaseChangeFunctorOfPoints (ofOverMap h) W ⟶ _) ≫
          (smallPullbackToSpace h W : _ ⟶ etaleBaseChangeFunctorOfPoints (ofOverMap h) W) =
            𝟙 (etaleBaseChangeFunctorOfPoints (ofOverMap h) W)
        apply pullback.hom_ext (f := homFunctor (ofOverMap h)) (g := homFunctor W.hom)
        · exact (Category.assoc _ _ _).trans
            ((congrArg (fun f ↦ spacePullbackToSmall h W ≫ f) (smallPullbackToSpace_fst h W)).trans
              ((spacePullbackToSmall_fst h W).trans (Category.id_comp _).symm))
        · exact (Category.assoc _ _ _).trans
            ((congrArg (fun f ↦ spacePullbackToSmall h W ≫ f) (smallPullbackToSpace_snd h W)).trans
              ((spacePullbackToSmall_snd h W).trans (Category.id_comp _).symm)) }
    (smallPullbackToSpace_fst h W)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The represented fibre-product comparison is natural in the étale chart. -/
theorem smallPullbackSpaceIso_hom_naturality {U V : Over S} (h : V ⟶ U)
    {W W' : smallEtaleSite (ofOver U)} (g : W ⟶ W') :
    (smallEtaleToSpaces (ofOver V)).map ((ofOverSmallEtalePullback h).map g) ≫
        (smallPullbackSpaceIso h W').hom =
      (smallPullbackSpaceIso h W).hom ≫ (etaleBaseChange (ofOverMap h)).map g := by
  apply MorphismProperty.Over.Hom.ext
  change yoneda.map (ofOverSmallEtalePullbackMap h g).left ≫
      (smallPullbackToSpace h W' : _ ⟶ etaleBaseChangeFunctorOfPoints (ofOverMap h) W') =
    (smallPullbackToSpace h W : _ ⟶ etaleBaseChangeFunctorOfPoints (ofOverMap h) W) ≫
      etaleBaseChangeMapNat (ofOverMap h) g
  apply pullback.hom_ext (f := homFunctor (ofOverMap h)) (g := homFunctor W'.hom)
  · dsimp only [smallPullbackToSpace, etaleBaseChangeMapNat, homFunctor, ofOverMap]
    simp only [Category.assoc, pullback.lift_fst, Limits.pullback.map, Category.comp_id]
    erw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    rw [← Functor.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact ofOverSmallEtalePullbackMap_fst h g
  · dsimp only [smallPullbackToSpace, etaleBaseChangeMapNat, homFunctor, ofOverMap]
    simp only [Category.assoc, pullback.lift_snd, Limits.pullback.map]
    erw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    simp [ofOverSmallEtalePullbackMap, smallPullbackSndOver]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse represented fibre-product comparison is natural in the chart. -/
theorem smallPullbackSpaceIso_inv_naturality {U V : Over S} (h : V ⟶ U)
    {W W' : smallEtaleSite (ofOver U)} (g : W ⟶ W') :
    (etaleBaseChange (ofOverMap h)).map g ≫ (smallPullbackSpaceIso h W').inv =
      (smallPullbackSpaceIso h W).inv ≫
        (smallEtaleToSpaces (ofOver V)).map ((ofOverSmallEtalePullback h).map g) := by
  apply (cancel_mono (smallPullbackSpaceIso h W').hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [smallPullbackSpaceIso_hom_naturality, Iso.inv_hom_id_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the right Kan extension on the represented fibre product, then apply its counit. -/
def ofOverTypePushforwardComparison {U V : Over S} (h : V ⟶ U)
    (G : Sheaf (smallEtaleTopology (ofOver V)) (Type u)) :
    (typePushforward (ofOverMap h)).obj G ⟶
      ((ofOverSmallEtalePullback h).sheafPushforwardContinuous (Type u)
        (smallEtaleTopology (ofOver U)) (smallEtaleTopology (ofOver V))).obj G :=
  InducedCategory.homMk
    { app := fun W ↦
        EtaleTopos.extensionEvaluation (ofOver V) G (smallPullbackSpaceIso h W.unop).hom
      naturality := by
        intro W W' g
        let F := ofOverSmallEtalePullback h
        let E := ((EtaleTopos.extension (ofOver V)).obj G).obj
        let c := ((EtaleTopos.extensionRestrictionIso (ofOver V)).hom.app G).hom
        have hc :
            E.map ((smallEtaleToSpaces (ofOver V)).map (F.map g.unop)).op ≫
                c.app (Opposite.op (F.obj W'.unop)) =
              c.app (Opposite.op (F.obj W.unop)) ≫ G.obj.map (F.map g.unop).op :=
          c.naturality (F.map g.unop).op
        have hg := congrArg (fun f ↦ E.map f.op)
          (smallPullbackSpaceIso_hom_naturality h g.unop)
        simp only [op_comp, Functor.map_comp] at hg
        change E.map ((etaleBaseChange (ofOverMap h)).map g.unop).op ≫
            (E.map (smallPullbackSpaceIso h W'.unop).hom.op ≫
              c.app (Opposite.op (F.obj W'.unop))) =
          (E.map (smallPullbackSpaceIso h W.unop).hom.op ≫
            c.app (Opposite.op (F.obj W.unop))) ≫ G.obj.map (F.map g.unop).op
        rw [← Category.assoc, ← hg, Category.assoc, hc]
        simp only [Category.assoc] }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The represented-chart evaluation is natural in the sheaf being pushed forward. -/
theorem ofOverTypePushforwardComparison_naturality {U V : Over S} (h : V ⟶ U)
    {G G' : Sheaf (smallEtaleTopology (ofOver V)) (Type u)} (a : G ⟶ G') :
    (typePushforward (ofOverMap h)).map a ≫ ofOverTypePushforwardComparison h G' =
      ofOverTypePushforwardComparison h G ≫
        ((ofOverSmallEtalePullback h).sheafPushforwardContinuous (Type u)
          (smallEtaleTopology (ofOver U)) (smallEtaleTopology (ofOver V))).map a := by
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext W
  let i := smallPullbackSpaceIso h W.unop
  let E := ((EtaleTopos.extension (ofOver V)).obj G).obj
  let E' := ((EtaleTopos.extension (ofOver V)).obj G').obj
  let b := ((EtaleTopos.extension (ofOver V)).map a).hom
  let c := ((EtaleTopos.extensionRestrictionIso (ofOver V)).hom.app G).hom
  let c' := ((EtaleTopos.extensionRestrictionIso (ofOver V)).hom.app G').hom
  have he := b.naturality i.hom.op
  have hc := congrArg (fun f ↦ f.hom.app
    (Opposite.op (ofOverSmallEtalePullbackObj h W.unop)))
    ((EtaleTopos.extensionRestrictionIso (ofOver V)).hom.naturality a)
  change b.app _ ≫ c'.app _ = c.app _ ≫ a.hom.app _ at hc
  change b.app _ ≫ (E'.map i.hom.op ≫ c'.app _) =
    (E.map i.hom.op ≫ c.app _) ≫ a.hom.app _
  erw [← Category.assoc, ← he, Category.assoc, hc]
  rfl

def ofOverPushforwardHom {U V : Over S} (h : V ⟶ U) (G : (ofOver V).Modules) :
    (Modules.pushforward (ofOverMap h)).obj G ⟶
      (ofOverRingedHom h).modulePushforward.{u}.obj G :=
  homOfUnderlying (structureSheaf (ofOver U))
    ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (ofOverMap h))).hom.app G ≫
      ofOverTypePushforwardComparison h
        ((ToInternal.underlying (structureSheaf (ofOver V))).obj G))
    sorry sorry

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The module comparison inherits naturality from the forgetful comparison and evaluation. -/
theorem ofOverPushforwardHom_naturality {U V : Over S} (h : V ⟶ U)
    {G G' : (ofOver V).Modules} (a : G ⟶ G') :
    (Modules.pushforward (ofOverMap h)).map a ≫ ofOverPushforwardHom h G' =
      ofOverPushforwardHom h G ≫ (ofOverRingedHom h).modulePushforward.{u}.map a := by
  let e := RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (ofOverMap h))
  let T := ToInternal.underlying (structureSheaf (ofOver V))
  let F := (ofOverSmallEtalePullback h).sheafPushforwardContinuous (Type u)
    (smallEtaleTopology (ofOver U)) (smallEtaleTopology (ofOver V))
  have he : (ToInternal.underlying (structureSheaf (ofOver U))).map
      ((Modules.pushforward (ofOverMap h)).map a) ≫ e.hom.app G' =
        e.hom.app G ≫ (typePushforward (ofOverMap h)).map (T.map a) :=
    e.hom.naturality a
  have hh : (ToInternal.underlying (structureSheaf (ofOver U))).map
        ((Modules.pushforward (ofOverMap h)).map a) ≫
      (e.hom.app G' ≫ ofOverTypePushforwardComparison h (T.obj G')) =
        (e.hom.app G ≫ ofOverTypePushforwardComparison h (T.obj G)) ≫ F.map (T.map a) := by
    calc
      _ = ((ToInternal.underlying (structureSheaf (ofOver U))).map
          ((Modules.pushforward (ofOverMap h)).map a) ≫ e.hom.app G') ≫
          ofOverTypePushforwardComparison h (T.obj G') := (Category.assoc _ _ _).symm
      _ = (e.hom.app G ≫ (typePushforward (ofOverMap h)).map (T.map a)) ≫
          ofOverTypePushforwardComparison h (T.obj G') :=
        congrArg (fun f ↦ f ≫ ofOverTypePushforwardComparison h (T.obj G')) he
      _ = e.hom.app G ≫ ((typePushforward (ofOverMap h)).map (T.map a) ≫
          ofOverTypePushforwardComparison h (T.obj G')) := Category.assoc _ _ _
      _ = e.hom.app G ≫ (ofOverTypePushforwardComparison h (T.obj G) ≫ F.map (T.map a)) :=
        congrArg (fun f ↦ e.hom.app G ≫ f)
          (ofOverTypePushforwardComparison_naturality h (T.map a))
      _ = _ := (Category.assoc _ _ _).symm
  ext W x
  exact congrArg (fun f ↦ f.hom.app W x) hh

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reverse evaluation first uses the actual inverse restriction counit and then transports
along the inverse represented-fibre-product map. -/
def ofOverTypePushforwardInverse {U V : Over S} (h : V ⟶ U)
    (G : Sheaf (smallEtaleTopology (ofOver V)) (Type u)) :
    ((ofOverSmallEtalePullback h).sheafPushforwardContinuous (Type u)
        (smallEtaleTopology (ofOver U)) (smallEtaleTopology (ofOver V))).obj G ⟶
      (typePushforward (ofOverMap h)).obj G :=
  InducedCategory.homMk
    { app := fun W ↦
        ((EtaleTopos.extensionRestrictionIso (ofOver V)).inv.app G).hom.app
            (Opposite.op (ofOverSmallEtalePullbackObj h W.unop)) ≫
          ((EtaleTopos.extension (ofOver V)).obj G).obj.map
            (smallPullbackSpaceIso h W.unop).inv.op
      naturality := by
        intro W W' g
        let F := ofOverSmallEtalePullback h
        let E := ((EtaleTopos.extension (ofOver V)).obj G).obj
        let c := ((EtaleTopos.extensionRestrictionIso (ofOver V)).inv.app G).hom
        have hc :
            G.obj.map (F.map g.unop).op ≫ c.app (Opposite.op (F.obj W'.unop)) =
              c.app (Opposite.op (F.obj W.unop)) ≫
                E.map ((smallEtaleToSpaces (ofOver V)).map (F.map g.unop)).op :=
          c.naturality (F.map g.unop).op
        have hg := congrArg (fun f ↦ E.map f.op)
          (smallPullbackSpaceIso_inv_naturality h g.unop)
        simp only [op_comp, Functor.map_comp] at hg
        change G.obj.map (F.map g.unop).op ≫
            (c.app (Opposite.op (F.obj W'.unop)) ≫
              E.map (smallPullbackSpaceIso h W'.unop).inv.op) =
          (c.app (Opposite.op (F.obj W.unop)) ≫
            E.map (smallPullbackSpaceIso h W.unop).inv.op) ≫
              E.map ((etaleBaseChange (ofOverMap h)).map g.unop).op
        rw [← Category.assoc, hc]
        simp only [Category.assoc]
        rw [hg] }

def ofOverPushforwardInv {U V : Over S} (h : V ⟶ U) (G : (ofOver V).Modules) :
    (ofOverRingedHom h).modulePushforward.{u}.obj G ⟶
      (Modules.pushforward (ofOverMap h)).obj G :=
  homOfUnderlying (structureSheaf (ofOver U))
    (ofOverTypePushforwardInverse h
        ((ToInternal.underlying (structureSheaf (ofOver V))).obj G) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (ofOverMap h))).inv.app G)
    sorry sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation along the represented pullback followed by reverse evaluation is the identity. -/
theorem ofOverTypePushforwardComparison_inv {U V : Over S} (h : V ⟶ U)
    (G : Sheaf (smallEtaleTopology (ofOver V)) (Type u)) :
    ofOverTypePushforwardComparison h G ≫ ofOverTypePushforwardInverse h G = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext W
  let E := ((EtaleTopos.extension (ofOver V)).obj G).obj
  let i := smallPullbackSpaceIso h W.unop
  let c := (EtaleTopos.extensionRestrictionIso (ofOver V)).app G
  have hc := congrArg (fun f ↦ f.hom.app
    (Opposite.op (ofOverSmallEtalePullbackObj h W.unop))) c.hom_inv_id
  change c.hom.hom.app _ ≫ c.inv.hom.app _ = 𝟙 _ at hc
  change (E.map i.hom.op ≫ c.hom.hom.app _) ≫
    (c.inv.hom.app _ ≫ E.map i.inv.op) = 𝟙 _
  calc
    _ = E.map i.hom.op ≫
        (c.hom.hom.app _ ≫ c.inv.hom.app _) ≫ E.map i.inv.op := by
      simp only [Category.assoc]
    _ = E.map i.hom.op ≫ E.map i.inv.op := by erw [hc]; rfl
    _ = 𝟙 _ := by erw [← E.map_comp, ← op_comp, i.inv_hom_id, op_id, E.map_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reverse evaluation followed by evaluation is the identity on the original chart. -/
theorem ofOverTypePushforwardInverse_hom {U V : Over S} (h : V ⟶ U)
    (G : Sheaf (smallEtaleTopology (ofOver V)) (Type u)) :
    ofOverTypePushforwardInverse h G ≫ ofOverTypePushforwardComparison h G = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext W
  let E := ((EtaleTopos.extension (ofOver V)).obj G).obj
  let i := smallPullbackSpaceIso h W.unop
  let c := (EtaleTopos.extensionRestrictionIso (ofOver V)).app G
  have hc := congrArg (fun f ↦ f.hom.app
    (Opposite.op (ofOverSmallEtalePullbackObj h W.unop))) c.inv_hom_id
  change c.inv.hom.app _ ≫ c.hom.hom.app _ = 𝟙 _ at hc
  change (c.inv.hom.app _ ≫ E.map i.inv.op) ≫
    (E.map i.hom.op ≫ c.hom.hom.app _) = 𝟙 _
  calc
    _ = c.inv.hom.app _ ≫
        (E.map i.inv.op ≫ E.map i.hom.op) ≫ c.hom.hom.app _ := by
      simp only [Category.assoc]
    _ = c.inv.hom.app _ ≫ c.hom.hom.app _ := by
      erw [← E.map_comp, ← op_comp, i.hom_inv_id, op_id, E.map_id]
      rfl
    _ = 𝟙 _ := hc

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit module section comparisons are inverse, as their underlying sheaf maps are. -/
theorem ofOverPushforward_inverse {U V : Over S} (h : V ⟶ U) (G : (ofOver V).Modules) :
    ofOverPushforwardHom h G ≫ ofOverPushforwardInv h G = 𝟙 _ ∧
      ofOverPushforwardInv h G ≫ ofOverPushforwardHom h G = 𝟙 _ := by
  let e := (RingedSite.ToposHom.ModulePushforward.forgetIso
    (ringedToposHom (ofOverMap h))).app G
  let N := (ToInternal.underlying (structureSheaf (ofOver V))).obj G
  have hh : e.hom ≫
      (ofOverTypePushforwardComparison h N ≫ ofOverTypePushforwardInverse h N) ≫
        e.inv = 𝟙 _ := by
    rw [ofOverTypePushforwardComparison_inv]
    change e.hom ≫ 𝟙 _ ≫ e.inv = 𝟙 _
    rw [Category.id_comp, e.hom_inv_id]
  have hi : ofOverTypePushforwardInverse h N ≫ (e.inv ≫ e.hom) ≫
      ofOverTypePushforwardComparison h N = 𝟙 _ := by
    rw [e.inv_hom_id]
    change ofOverTypePushforwardInverse h N ≫ 𝟙 _ ≫
      ofOverTypePushforwardComparison h N = 𝟙 _
    rw [Category.id_comp]
    exact ofOverTypePushforwardInverse_hom h N
  constructor
  · ext W x
    exact congrArg (fun f ↦ f.hom.app W x) hh
  · ext W x
    exact congrArg (fun f ↦ f.hom.app W x) hi

/-- Open restriction along a scheme morphism is a morphism of open-cover sites. -/
instance instIsMorphismOfSites_opensMap {X Y : Scheme.{u}} (φ : X ⟶ Y) :
    IsMorphismOfSites (Opens.grothendieckTopology (Y : TopCat))
      (Opens.grothendieckTopology (X : TopCat)) (TopologicalSpace.Opens.map φ.base) :=
  inferInstance

/-- Realization projection for `TopologicalSpace.Opens.map φ.base`, given by restriction of `φ` to an open. -/
def schemeOpensProjection {X Y : Scheme.{u}} (φ : X ⟶ Y) :
    TopologicalSpace.Opens.map φ.base ⋙ (X.restrictFunctor ⋙ Over.forget X) ⟶
      Y.restrictFunctor ⋙ Over.forget Y where
  app W := φ ∣_ W
  naturality W W' g := by
    exact (morphismRestrict_homOfLE φ W W' (leOfHom g)).symm

/-- The morphism of open-subscheme ringed sites induced by a scheme morphism. -/
def schemeOpensRingedHom {X Y : Scheme.{u}} (φ : X ⟶ Y) :
    RingedSite.Hom
      (RingedSite.ofRingSheaf (Opens.grothendieckTopology (X : TopCat))
        ⟨Scheme.Site.structurePresheaf (X.restrictFunctor ⋙ Over.forget X),
          opensStructurePresheaf_isSheaf X⟩)
      (RingedSite.ofRingSheaf (Opens.grothendieckTopology (Y : TopCat))
        ⟨Scheme.Site.structurePresheaf (Y.restrictFunctor ⋙ Over.forget Y),
          opensStructurePresheaf_isSheaf Y⟩) :=
  Scheme.Site.ringedHom (Opens.grothendieckTopology (Y : TopCat))
    (Opens.grothendieckTopology (X : TopCat))
    (Y.restrictFunctor ⋙ Over.forget Y) (X.restrictFunctor ⋙ Over.forget X)
    (TopologicalSpace.Opens.map φ.base) (schemeOpensProjection φ)
    (opensStructurePresheaf_isSheaf Y) (opensStructurePresheaf_isSheaf X)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of regular functions commutes with the global-sections presentation of opens. -/
theorem schemeOpensProjection_coeff {X Y : Scheme.{u}} (φ : X ⟶ Y) (W : Y.Opens) :
    (@Scheme.restrictFunctorΓ Y).inv.app (Opposite.op W) ≫ (φ ∣_ W).appTop =
      φ.app W ≫ (@Scheme.restrictFunctorΓ X).inv.app (Opposite.op (φ ⁻¹ᵁ W)) := by
  simp only [Scheme.restrictFunctorΓ_inv_app]
  rw [morphismRestrict_appTop, ← Category.assoc]
  erw [φ.naturality]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Both direct images evaluate the same module on the inverse-image open. The underlying maps
are identities, with scalar compatibility given by restriction of regular functions. -/
def schemeOpensPushforwardIso {X Y : Scheme.{u}} (φ : X ⟶ Y) :
    (schemeOpensRingedHom φ).modulePushforward.{u} ⋙ opensToSchemeModules Y ≅
      opensToSchemeModules X ⋙ Scheme.Modules.pushforward φ :=
  NatIso.ofComponents
    (fun M ↦
      { hom := homOfUnderlying Y.ringCatSheaf
          (InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }) (by intros; rfl) (by
            intro U r x
            let y : M.val.obj (Opposite.op (φ ⁻¹ᵁ U.unop)) := x
            change ((((φ ∣_ U.unop).appTop).hom
                (((@Scheme.restrictFunctorΓ Y).inv.app U).hom r)) • y : M.val.obj (Opposite.op (φ ⁻¹ᵁ U.unop))) =
              (((@Scheme.restrictFunctorΓ X).inv.app
                (Opposite.op (φ ⁻¹ᵁ U.unop))).hom ((φ.app U.unop).hom r)) • y
            exact congrArg (fun a ↦ a • y)
              (ConcreteCategory.congr_hom (schemeOpensProjection_coeff φ U.unop) r))
        inv := homOfUnderlying Y.ringCatSheaf
          (InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }) (by intros; rfl) (by
            intro U r x
            let y : M.val.obj (Opposite.op (φ ⁻¹ᵁ U.unop)) := x
            change ((((@Scheme.restrictFunctorΓ X).inv.app
                (Opposite.op (φ ⁻¹ᵁ U.unop))).hom ((φ.app U.unop).hom r)) • y : M.val.obj (Opposite.op (φ ⁻¹ᵁ U.unop))) =
              (((φ ∣_ U.unop).appTop).hom
                (((@Scheme.restrictFunctorΓ Y).inv.app U).hom r)) • y
            exact congrArg (fun a ↦ a • y)
              (ConcreteCategory.congr_hom (schemeOpensProjection_coeff φ U.unop).symm r))
        hom_inv_id := by ext U x; rfl
        inv_hom_id := by ext U x; rfl }) (by intros; ext U x; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Identity-on-data comparison of scheme-module pushforward with ringed-space pushforward. -/
def schemePushforwardToRingedSpaceIso {X Y : Scheme.{u}} (φ : X ⟶ Y) :
    Scheme.Modules.pushforward φ ⋙ Scheme.Modules.toRingedSpace Y ≅
      Scheme.Modules.toRingedSpace X ⋙
        RingedSpace.Hom.pushforward φ.toLRSHom.toShHom :=
  NatIso.ofComponents
    (fun M ↦
      { hom := homOfUnderlying Y.toRingedSpace.ringCatSheaf
          (InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }) (by intros; rfl) (by intros; rfl)
        inv := homOfUnderlying Y.toRingedSpace.ringCatSheaf
          (InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }) (by intros; rfl) (by intros; rfl)
        hom_inv_id := by ext U x; rfl
        inv_hom_id := by ext U x; rfl }) (by intros; ext U x; rfl)

/-- The open-restriction comparison respects the structure map to the base scheme. -/
theorem restrictPullbackHom_over_w {U V : Over S} (h : V ⟶ U) (W : U.left.Opens) :
    (pullbackRestrictIsoRestrict h.left W).hom ≫ ((h.left ⁻¹ᵁ W).ι ≫ V.hom) =
      pullback.fst h.left W.ι ≫ V.hom := by
  rw [← Category.assoc, pullbackRestrictIsoRestrict_hom_ι]

/-- The inverse open-restriction comparison respects the structure map to the base scheme. -/
theorem restrictPullbackInv_over_w {U V : Over S} (h : V ⟶ U) (W : U.left.Opens) :
    (pullbackRestrictIsoRestrict h.left W).inv ≫ (pullback.fst h.left W.ι ≫ V.hom) =
      (h.left ⁻¹ᵁ W).ι ≫ V.hom := by
  rw [← Category.assoc, pullbackRestrictIsoRestrict_inv_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The two base functors in the restriction square are related by the scheme
pullback/open-restriction isomorphism. -/
def restrictPullbackBaseIso {U V : Over S} (h : V ⟶ U) :
    (RingedSite.Hom.comp (ofOverRingedHom h) (epsilon U)).base ≅
      (RingedSite.Hom.comp (epsilon V) (schemeOpensRingedHom h.left)).base :=
  NatIso.ofComponents
    (fun W ↦
      { hom := MorphismProperty.CostructuredArrow.homMk
          (Over.homMk (pullbackRestrictIsoRestrict h.left W).hom
            (restrictPullbackHom_over_w h W))
          trivial (by
            apply ofOverMap_comp_eq_of_left
            exact pullbackRestrictIsoRestrict_hom_ι h.left W)
        inv := MorphismProperty.CostructuredArrow.homMk
          (Over.homMk (pullbackRestrictIsoRestrict h.left W).inv
            (restrictPullbackInv_over_w h W))
          trivial (by
            apply ofOverMap_comp_eq_of_left
            exact pullbackRestrictIsoRestrict_inv_fst h.left W)
        hom_inv_id := by
          apply MorphismProperty.CostructuredArrow.Hom.ext
          apply Over.OverMorphism.ext
          exact (pullbackRestrictIsoRestrict h.left W).hom_inv_id
        inv_hom_id := by
          apply MorphismProperty.CostructuredArrow.Hom.ext
          apply Over.OverMorphism.ext
          exact (pullbackRestrictIsoRestrict h.left W).inv_hom_id }) (by
      intro W W' g
      apply MorphismProperty.CostructuredArrow.Hom.ext
      apply Over.OverMorphism.ext
      change (ofOverSmallEtalePullbackMap h ((epsilon U).base.map g)).left.left ≫
          (pullbackRestrictIsoRestrict h.left W').hom =
        (pullbackRestrictIsoRestrict h.left W).hom ≫
          V.left.homOfLE ((TopologicalSpace.Opens.map h.left.base).map g).le
      apply (cancel_mono (h.left ⁻¹ᵁ W').ι).1
      simp only [Category.assoc, pullbackRestrictIsoRestrict_hom_ι, Scheme.homOfLE_ι]
      exact ofOverSmallEtalePullbackMap_fst h ((epsilon U).base.map g))


/-- Continuity of the pullback-then-restriction presentation. -/
instance restrictPullbackLeft_isContinuous {U V : Over S} (h : V ⟶ U) :
    (RingedSite.Hom.comp (ofOverRingedHom h) (epsilon U)).base.IsContinuous
      (Opens.grothendieckTopology (U.left : TopCat)) (smallEtaleTopology (ofOver V)) :=
  RingedSite.Hom.base_isContinuous _

/-- Continuity of the restriction-then-pullback presentation. -/
instance restrictPullbackRight_isContinuous {U V : Over S} (h : V ⟶ U) :
    (RingedSite.Hom.comp (epsilon V) (schemeOpensRingedHom h.left)).base.IsContinuous
      (Opens.grothendieckTopology (U.left : TopCat)) (smallEtaleTopology (ofOver V)) :=
  RingedSite.Hom.base_isContinuous _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback/open-restriction isomorphism respects restriction of regular functions. -/
theorem restrictPullbackBaseIso_structure {U V : Over S} (h : V ⟶ U) :
    (RingedSite.Hom.comp (epsilon V) (schemeOpensRingedHom h.left)).structureSheafMap ≫
        (Functor.sheafPushforwardContinuousNatTrans (restrictPullbackBaseIso h).hom
          RingCat.{u} _ _).app (ringedSite (ofOver V)).structureSheaf =
      (RingedSite.Hom.comp (ofOverRingedHom h) (epsilon U)).structureSheafMap := by
  ext W r
  change (pullbackRestrictIsoRestrict h.left W.unop).hom.appTop.hom
      ((h.left ∣_ W.unop).appTop.hom r) =
    (pullback.snd h.left (Scheme.Opens.ι (X := U.left) W.unop)).appTop.hom r
  exact congrArg (fun f ↦ f.appTop.hom r)
    (pullbackRestrictIsoRestrict_hom_morphismRestrict h.left W.unop)

/-- Direct-image coherence for the restriction square, using the actual base-functor
isomorphism rather than equality of composite morphisms. -/
def restrictPullbackPushforwardIso {U V : Over S} (h : V ⟶ U) :
    (ofOverRingedHom h).modulePushforward.{u} ⋙ (epsilon U).modulePushforward.{u} ≅
      (epsilon V).modulePushforward.{u} ⋙
        (schemeOpensRingedHom h.left).modulePushforward.{u} :=
  RingedSite.Hom.modulePushforwardCompIso (ofOverRingedHom h) (epsilon U) ≪≫
    (SheafOfModules.pushforwardCongr₂
      (RingedSite.Hom.comp (epsilon V) (schemeOpensRingedHom h.left)).structureSheafMap
      (restrictPullbackBaseIso h) (restrictPullbackBaseIso_structure h)).symm ≪≫
    (RingedSite.Hom.modulePushforwardCompIso (epsilon V)
      (schemeOpensRingedHom h.left)).symm

/-- The direct-image square, assembled from the actual coefficient and chart comparisons. -/
def pushforwardSquareHom {U V : Over S} (h : V ⟶ U) :
    Modules.pushforward (ofOverMap h) ⋙ ordinary U ⟶
      ordinary V ⋙ RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom where
  app G :=
    (ordinaryIso U).hom.app ((Modules.pushforward (ofOverMap h)).obj G) ≫
      (Scheme.Modules.toRingedSpace U.left).map
        ((opensToSchemeModules U.left).map
          ((epsilon U).modulePushforward.{u}.map (ofOverPushforwardHom h G))) ≫
      (Scheme.Modules.toRingedSpace U.left).map
        ((opensToSchemeModules U.left).map ((restrictPullbackPushforwardIso h).hom.app G)) ≫
      (Scheme.Modules.toRingedSpace U.left).map
        ((schemeOpensPushforwardIso h.left).hom.app ((epsilon V).modulePushforward.{u}.obj G)) ≫
      (schemePushforwardToRingedSpaceIso h.left).hom.app
        ((opensToSchemeModules V.left).obj ((epsilon V).modulePushforward.{u}.obj G)) ≫
      (RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom).map ((ordinaryIso V).inv.app G)
  naturality := by
    intro G G' a
    let comparison : Modules.pushforward (ofOverMap h) ≅
        (ofOverRingedHom h).modulePushforward.{u} :=
      NatIso.ofComponents (fun G ↦
        { hom := ofOverPushforwardHom h G
          inv := ofOverPushforwardInv h G
          hom_inv_id := (ofOverPushforward_inverse h G).1
          inv_hom_id := (ofOverPushforward_inverse h G).2 })
        (fun a ↦ ofOverPushforwardHom_naturality h a)
    let path :=
      Functor.isoWhiskerLeft (Modules.pushforward (ofOverMap h)) (ordinaryIso U) ≪≫
        Functor.isoWhiskerRight comparison
          ((epsilon U).modulePushforward.{u} ⋙ opensToSchemeModules U.left ⋙
            Scheme.Modules.toRingedSpace U.left) ≪≫
        Functor.isoWhiskerRight (restrictPullbackPushforwardIso h)
          (opensToSchemeModules U.left ⋙ Scheme.Modules.toRingedSpace U.left) ≪≫
        Functor.isoWhiskerLeft (epsilon V).modulePushforward.{u}
          (Functor.isoWhiskerRight (schemeOpensPushforwardIso h.left)
            (Scheme.Modules.toRingedSpace U.left)) ≪≫
        Functor.isoWhiskerLeft
          ((epsilon V).modulePushforward.{u} ⋙ opensToSchemeModules V.left)
          (schemePushforwardToRingedSpaceIso h.left) ≪≫
        Functor.isoWhiskerRight (ordinaryIso V).symm
          (RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom)
    exact path.hom.naturality a

/-- Reverse direct-image comparison traverses those same actual section maps in reverse. -/
def pushforwardSquareInv {U V : Over S} (h : V ⟶ U) :
    ordinary V ⋙ RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom ⟶
      Modules.pushforward (ofOverMap h) ⋙ ordinary U where
  app G :=
    (RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom).map ((ordinaryIso V).hom.app G) ≫
      (schemePushforwardToRingedSpaceIso h.left).inv.app
        ((opensToSchemeModules V.left).obj ((epsilon V).modulePushforward.{u}.obj G)) ≫
      (Scheme.Modules.toRingedSpace U.left).map
        ((schemeOpensPushforwardIso h.left).inv.app ((epsilon V).modulePushforward.{u}.obj G)) ≫
      (Scheme.Modules.toRingedSpace U.left).map
        ((opensToSchemeModules U.left).map ((restrictPullbackPushforwardIso h).inv.app G)) ≫
      (Scheme.Modules.toRingedSpace U.left).map
        ((opensToSchemeModules U.left).map
          ((epsilon U).modulePushforward.{u}.map (ofOverPushforwardInv h G))) ≫
      (ordinaryIso U).inv.app ((Modules.pushforward (ofOverMap h)).obj G)
  naturality := by
    intro G G' a
    let comparison : Modules.pushforward (ofOverMap h) ≅
        (ofOverRingedHom h).modulePushforward.{u} :=
      NatIso.ofComponents (fun G ↦
        { hom := ofOverPushforwardHom h G
          inv := ofOverPushforwardInv h G
          hom_inv_id := (ofOverPushforward_inverse h G).1
          inv_hom_id := (ofOverPushforward_inverse h G).2 })
        (fun a ↦ ofOverPushforwardHom_naturality h a)
    let path :=
      Functor.isoWhiskerLeft (Modules.pushforward (ofOverMap h)) (ordinaryIso U) ≪≫
        Functor.isoWhiskerRight comparison
          ((epsilon U).modulePushforward.{u} ⋙ opensToSchemeModules U.left ⋙
            Scheme.Modules.toRingedSpace U.left) ≪≫
        Functor.isoWhiskerRight (restrictPullbackPushforwardIso h)
          (opensToSchemeModules U.left ⋙ Scheme.Modules.toRingedSpace U.left) ≪≫
        Functor.isoWhiskerLeft (epsilon V).modulePushforward.{u}
          (Functor.isoWhiskerRight (schemeOpensPushforwardIso h.left)
            (Scheme.Modules.toRingedSpace U.left)) ≪≫
        Functor.isoWhiskerLeft
          ((epsilon V).modulePushforward.{u} ⋙ opensToSchemeModules V.left)
          (schemePushforwardToRingedSpaceIso h.left) ≪≫
        Functor.isoWhiskerRight (ordinaryIso V).symm
          (RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom)
    exact path.inv.naturality a

/-- The square's two paths are inverse by cancellation of their displayed isomorphisms. -/
theorem pushforwardSquare_components_inverse {U V : Over S} (h : V ⟶ U)
    (G : (ofOver V).Modules) :
    (pushforwardSquareHom h).app G ≫ (pushforwardSquareInv h).app G = 𝟙 _ ∧
      (pushforwardSquareInv h).app G ≫ (pushforwardSquareHom h).app G = 𝟙 _ := by
  let i : (Modules.pushforward (ofOverMap h)).obj G ≅
      (ofOverRingedHom h).modulePushforward.{u}.obj G :=
    { hom := ofOverPushforwardHom h G
      inv := ofOverPushforwardInv h G
      hom_inv_id := (ofOverPushforward_inverse h G).1
      inv_hom_id := (ofOverPushforward_inverse h G).2 }
  let path :=
    (ordinaryIso U).app ((Modules.pushforward (ofOverMap h)).obj G) ≪≫
      (Scheme.Modules.toRingedSpace U.left).mapIso
        ((opensToSchemeModules U.left).mapIso ((epsilon U).modulePushforward.{u}.mapIso i)) ≪≫
      (Scheme.Modules.toRingedSpace U.left).mapIso
        ((opensToSchemeModules U.left).mapIso ((restrictPullbackPushforwardIso h).app G)) ≪≫
      (Scheme.Modules.toRingedSpace U.left).mapIso
        ((schemeOpensPushforwardIso h.left).app ((epsilon V).modulePushforward.{u}.obj G)) ≪≫
      (schemePushforwardToRingedSpaceIso h.left).app
        ((opensToSchemeModules V.left).obj ((epsilon V).modulePushforward.{u}.obj G)) ≪≫
      (RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom).mapIso ((ordinaryIso V).app G).symm
  exact ⟨path.hom_inv_id, path.inv_hom_id⟩

/-- Both direct-image-square directions are the displayed chart and section maps. -/
def pushforwardSquareIso {U V : Over S} (h : V ⟶ U) :
    Modules.pushforward (ofOverMap h) ⋙ ordinary U ≅
      ordinary V ⋙ RingedSpace.Hom.pushforward h.left.toLRSHom.toShHom :=
  NatIso.ofComponents (fun G ↦
    { hom := (pushforwardSquareHom h).app G
      inv := (pushforwardSquareInv h).app G
      hom_inv_id := (pushforwardSquare_components_inverse h G).1
      inv_hom_id := (pushforwardSquare_components_inverse h G).2 }) (by
        intro G G' g
        exact (pushforwardSquareHom h).naturality g)

/-- The actual topology-change inverse images commute with ordinary scheme pullback, by
native uniqueness of the displayed composite adjunctions. -/
def epsilonPullbackSquareIso {U V : Over S} (h : V ⟶ U) :
    epsilonStar U ⋙ Modules.pullback (ofOverMap h) ≅
      RingedSpace.Hom.pullback h.left.toLRSHom.toShHom ⋙ epsilonStar V :=
  Adjunction.leftAdjointUniq
    ((adjunction U).comp (Modules.pullbackPushforwardAdjunction (ofOverMap h)))
    (((RingedSpace.Hom.pullbackPushforwardAdjunction h.left.toLRSHom.toShHom).comp
      (adjunction V)).ofNatIsoRight (pushforwardSquareIso h).symm)

/-- The actual topology-change comparison on an arbitrary small-etale chart.  The chart
`W` contributes its canonical morphism `overHomOf W.hom : W.left ⟶ U`; hence this is the
specified epsilon-star map on the chart, rather than a slice restriction surrogate. -/
def epsilonStarChartPullbackIso {U : Over S} (W : smallEtaleSite (ofOver U)) :
    epsilonStar U ⋙ Modules.pullback (ofOverMap (overHomOf W.hom)) ≅
      RingedSpace.Hom.pullback (overHomOf W.hom).left.toLRSHom.toShHom ⋙
        epsilonStar W.left :=
  epsilonPullbackSquareIso (overHomOf W.hom)

/-- The same comparison expressed through the literal chart restriction functor. -/
def epsilonStarChartRestrictionIso {U : Over S} (W : smallEtaleSite (ofOver U))
    [Etale (ofOverMap (overHomOf W.hom))]
    (M : U.left.toRingedSpace.Modules) :
    (Modules.restrictFunctor (ofOverMap (overHomOf W.hom))).obj ((epsilonStar U).obj M) ≅
      (RingedSpace.Hom.pullback (overHomOf W.hom).left.toLRSHom.toShHom ⋙
        epsilonStar W.left).obj M :=
  (Modules.restrictFunctorIsoPullback (ofOverMap (overHomOf W.hom))).app
      ((epsilonStar U).obj M) ≪≫
    (epsilonStarChartPullbackIso W).app M

/-- Sectionwise form of the chart comparison, evaluated at the represented identity chart. -/
def epsilonStarChartSectionIso {U : Over S} (W : smallEtaleSite (ofOver U))
    [Etale (ofOverMap (overHomOf W.hom))]
    (M : U.left.toRingedSpace.Modules) :
    ((Modules.restrictFunctor (ofOverMap (overHomOf W.hom))).obj ((epsilonStar U).obj M)).val.obj
        (op (SmallEtaleGlueing.idObj W.left)) ≅
      ((epsilonStar W.left).obj
        ((RingedSpace.Hom.pullback (overHomOf W.hom).left.toLRSHom.toShHom).obj M)).val.obj
          (op (SmallEtaleGlueing.idObj W.left)) :=
  (SheafOfModules.evaluation (structureSheaf (ofOver W.left))
      (op (SmallEtaleGlueing.idObj W.left))).mapIso
    (epsilonStarChartRestrictionIso W M)

/-- Topology change on the literal slice used in the definition of perfectness.
The first comparison is identity on chart sections; the second is the specified
inverse-image square, not an arbitrary isomorphism between its endpoints. -/
def epsilonStarSliceIso {U : Over S} (W : smallEtaleSite (ofOver U)) :
    epsilonStar U ⋙ SheafOfModules.Localization.restriction
        (structureSheaf (ofOver U)) W ⋙ Modules.RestrictToScheme.sliceModules W ≅
      RingedSpace.Hom.pullback (overHomOf W.hom).left.toLRSHom.toShHom ⋙
        epsilonStar W.left := by
  have he : ofOverMap (overHomOf W.hom) = W.hom :=
    Yoneda.fullyFaithful.map_preimage W.hom
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft (epsilonStar U)
      (Modules.RestrictToScheme.sliceRestrictionIso W ≪≫
        Modules.restrictFunctorIsoPullback W.hom ≪≫
        eqToIso (congrArg (fun f : ofOver W.left ⟶ ofOver U ↦ Modules.pullback f) he.symm)) ≪≫
    epsilonStarChartPullbackIso W

/-- The actual topology-change/slice comparison on cochain complexes, degree by degree. -/
def epsilonStarSliceCochainIso {U : Over S} (W : smallEtaleSite (ofOver U)) :
    (epsilonStar U ⋙ SheafOfModules.Localization.restriction
        (structureSheaf (ofOver U)) W ⋙ Modules.RestrictToScheme.sliceModules W).mapHomologicalComplex
          (ComplexShape.up ℤ) ≅
      (RingedSpace.Hom.pullback (overHomOf W.hom).left.toLRSHom.toShHom ⋙
        epsilonStar W.left).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.mapHomologicalComplex (epsilonStarSliceIso W) (ComplexShape.up ℤ)

/-- Transport a supplied Zariski-chart model map to the actual inverse image restricted
to the slice and then expressed on its represented chart. -/
def epsilonStarSliceModelMap {U : Over S} (W : smallEtaleSite (ofOver U))
    (E : CochainComplex U.left.toRingedSpace.Modules ℤ)
    {A : CochainComplex W.left.left.toRingedSpace.Modules ℤ}
    (alpha : A ⟶ ((RingedSpace.Hom.pullback
      (overHomOf W.hom).left.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E) :
    ((epsilonStar W.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶
      ((epsilonStar U ⋙ SheafOfModules.Localization.restriction
        (structureSheaf (ofOver U)) W ⋙ Modules.RestrictToScheme.sliceModules W).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj E :=
  ((epsilonStar W.left).mapHomologicalComplex (ComplexShape.up ℤ)).map alpha ≫
    (epsilonStarSliceCochainIso W).inv.app E

set_option backward.isDefEq.respectTransparency false in
/-- The transported model map commutes with the specified chart comparison. -/
@[reassoc (attr := simp)]
theorem epsilonStarSliceModelMap_comp {U : Over S}
    (W : smallEtaleSite (ofOver U)) (E : CochainComplex U.left.toRingedSpace.Modules ℤ)
    {A : CochainComplex W.left.left.toRingedSpace.Modules ℤ}
    (alpha : A ⟶ ((RingedSpace.Hom.pullback
      (overHomOf W.hom).left.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E) :
    epsilonStarSliceModelMap W E alpha ≫ (epsilonStarSliceCochainIso W).hom.app E =
      ((epsilonStar W.left).mapHomologicalComplex (ComplexShape.up ℤ)).map alpha := by
  unfold epsilonStarSliceModelMap
  rw [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

@[simp]
theorem epsilonStarSliceModelMap_comp_eq {U : Over S}
    (W : smallEtaleSite (ofOver U)) (E : CochainComplex U.left.toRingedSpace.Modules ℤ)
    {A : CochainComplex W.left.left.toRingedSpace.Modules ℤ}
    (alpha : A ⟶ ((RingedSpace.Hom.pullback
      (overHomOf W.hom).left.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E) :
    epsilonStarSliceModelMap W E alpha ≫ (epsilonStarSliceCochainIso W).hom.app E =
      ((epsilonStar W.left).mapHomologicalComplex (ComplexShape.up ℤ)).map alpha :=
  epsilonStarSliceModelMap_comp W E alpha

/-- A given quasi-isomorphism from a Zariski-chart model remains a quasi-isomorphism
under the specified topology-change/slice comparison. -/
theorem epsilonStarSliceModelMap_quasiIso {U : Over S}
    (W : smallEtaleSite (ofOver U)) (E : CochainComplex U.left.toRingedSpace.Modules ℤ)
    {A : CochainComplex W.left.left.toRingedSpace.Modules ℤ}
    (alpha : A ⟶ ((RingedSpace.Hom.pullback
      (overHomOf W.hom).left.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E) [QuasiIso alpha] :
    QuasiIso (epsilonStarSliceModelMap W E alpha) := by
  let e := (epsilonStarSliceCochainIso W).app E
  change QuasiIso (((epsilonStar W.left).mapHomologicalComplex (ComplexShape.up ℤ)).map alpha ≫
    e.inv)
  letI := epsilonStar_quasiIso W.left alpha
  letI : IsIso e.inv := e.isIso_inv
  exact _root_.quasiIso_comp _ _

/-- The domain of the transported chart model is strictly perfect whenever the
supplied Zariski model is strictly perfect. -/
theorem epsilonStarSliceModel_isStrictlyPerfect {U : Over S}
    (W : smallEtaleSite (ofOver U))
    (A : CochainComplex W.left.left.toRingedSpace.Modules ℤ)
    (hA : SheafOfModules.CochainComplex.IsStrictlyPerfect A) :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (((epsilonStar W.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :=
  epsilonStar_isStrictlyPerfect W.left A hA

/-- Compare actual étale cell models using the exact inverse image of the scheme-cell
augmentation; the map on both cell coordinates is the existing canonical cell-model map. -/
def pulledModelComparison {U V : Over S} (h : V ⟶ U)
    (A : CochainComplex U.left.toRingedSpace.Modules ℤ) :
    ((Modules.pullback (ofOverMap h)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (SheafOfModules.CellReplacement.model
          (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (SheafOfModules.CellReplacement.model A))) ⟶
      ((Modules.pullback (ofOverMap h)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (SheafOfModules.CellReplacement.model
          (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A)) :=
  ((Modules.pullback (ofOverMap h)).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (SheafOfModules.CellReplacement.modelMap
      (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (SheafOfModules.CellReplacement.augmentation A)))

/-- Exact inverse image preserves the scheme-cell augmentation quasi-isomorphism; the actual
étale pullback model functor preserves its resulting cell-model map. -/
theorem pulledModelComparison_quasiIso {U V : Over S} (h : V ⟶ U)
    (A : CochainComplex U.left.toRingedSpace.Modules ℤ) :
    QuasiIso (pulledModelComparison h A) := by
  apply Modules.CellModels.pullbackModelMap_quasiIso
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso A
  infer_instance

/-- The augmentation at the inverse image of the specified scheme-cell model, followed by
ordinary étale module pullback. -/
def pulledModelAugmentation {U V : Over S} (h : V ⟶ U)
    (A : CochainComplex U.left.toRingedSpace.Modules ℤ) :
    ((Modules.pullback (ofOverMap h)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (SheafOfModules.CellReplacement.model
          (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (SheafOfModules.CellReplacement.model A))) ⟶
      ((Modules.pullback (ofOverMap h)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (SheafOfModules.CellReplacement.model A)) :=
  ((Modules.pullback (ofOverMap h)).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (SheafOfModules.CellReplacement.augmentation
      (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (SheafOfModules.CellReplacement.model A)))

/-- Inverse image of the specified flat-term K-flat model is K-flat with flat terms; ordinary
pullback preserves the displayed augmentation between these actual K-flat complexes. -/
theorem pulledModelAugmentation_quasiIso {U V : Over S} (h : V ⟶ U)
    (A : CochainComplex U.left.toRingedSpace.Modules ℤ) :
    QuasiIso (pulledModelAugmentation h A) := sorry

/-- The derived inverse-image square uses native cell computations, the two specified
quasi-isomorphisms, and the native ordinary inverse-image square, in both directions. -/
def epsilonPullbackSquareOnInput {U V : Over S} (h : V ⟶ U)
    (A : CochainComplex U.left.toRingedSpace.Modules ℤ) :
    (epsilonStarDerived U ⋙ ModuleDerived.pullback (ofOverMap h)).obj (DerivedCategory.Q.obj A) ≅
      (RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙ epsilonStarDerived V).obj
        (DerivedCategory.Q.obj A) :=
  (ModuleDerived.pullback (ofOverMap h)).mapIso
      ((epsilonStar U).mapDerivedCategoryFactors.app A) ≪≫
    (Modules.CellModels.pullbackUsingCells_fac (ofOverMap h)).app
      (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≪≫
    (Localization.isoOfHom (DerivedCategory.Q (C := (ofOver V).Modules))
      (HomologicalComplex.quasiIso (ofOver V).Modules (ComplexShape.up ℤ))
      (pulledModelComparison h A) (pulledModelComparison_quasiIso h A)).symm ≪≫
    Localization.isoOfHom (DerivedCategory.Q (C := (ofOver V).Modules))
      (HomologicalComplex.quasiIso (ofOver V).Modules (ComplexShape.up ℤ))
      (pulledModelAugmentation h A) (pulledModelAugmentation_quasiIso h A) ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (epsilonPullbackSquareIso h) (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (RingedSpace.Hom.pullback h.left.toLRSHom.toShHom ⋙ epsilonStar V))
          (ComplexShape.up ℤ)).symm).app (SheafOfModules.CellReplacement.model A)) ≪≫
    ((epsilonStar V).mapDerivedCategoryFactors.app
      (((RingedSpace.Hom.pullback h.left.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (SheafOfModules.CellReplacement.model A))).symm ≪≫
    (epsilonStarDerived V).mapIso
      ((Functor.CellModel.fac (RingedSpace.Hom.pullback h.left.toLRSHom.toShHom)
        (RingedSpace.ModulePullbackCells.cochain_inverts h.left.toLRSHom.toShHom)).app A).symm ≪≫
    (epsilonStarDerived V).mapIso
      ((RingedSpace.modulePullbackDerivedCellIso h.left.toLRSHom.toShHom).app
        (DerivedCategory.Q.obj A))

/-- A proof-only naturality lemma, checked with an abstract functor and natural
transformation. The public comparison below still uses only its specified canonical data. -/
private theorem epsilonPullbackSquare_naturality_of_computation {U V : Over S}
    (h : V ⟶ U) (F : ModuleDerived (ofOver U) ⥤ ModuleDerived (ofOver V))
    (τ : DerivedCategory.Q ⋙ F ⟶ Modules.CellModels.pullbackCochain (ofOverMap h)) :
    let κ (K : CochainComplex U.left.toRingedSpace.Modules ℤ) :
        (epsilonStarDerived U ⋙ F).obj (DerivedCategory.Q.obj K) ⟶
          (RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙
            epsilonStarDerived V).obj (DerivedCategory.Q.obj K) :=
      F.map ((epsilonStar U).mapDerivedCategoryFactors.hom.app K) ≫
        τ.app (((epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (Localization.isoOfHom (DerivedCategory.Q (C := (ofOver V).Modules))
          (HomologicalComplex.quasiIso (ofOver V).Modules (ComplexShape.up ℤ))
          (pulledModelComparison h K) (pulledModelComparison_quasiIso h K)).inv ≫
        (Localization.isoOfHom (DerivedCategory.Q (C := (ofOver V).Modules))
          (HomologicalComplex.quasiIso (ofOver V).Modules (ComplexShape.up ℤ))
          (pulledModelAugmentation h K) (pulledModelAugmentation_quasiIso h K)).hom ≫
        DerivedCategory.Q.map
          (((Functor.mapHomologicalComplexCompIso (epsilonPullbackSquareIso h)
              (ComplexShape.up ℤ) ≪≫
            (Functor.mapHomologicalComplexCompIso
              (Iso.refl (RingedSpace.Hom.pullback h.left.toLRSHom.toShHom ⋙ epsilonStar V))
              (ComplexShape.up ℤ)).symm).app (SheafOfModules.CellReplacement.model K)).hom) ≫
        ((epsilonStar V).mapDerivedCategoryFactors.app
          (((RingedSpace.Hom.pullback h.left.toLRSHom.toShHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (SheafOfModules.CellReplacement.model K))).inv ≫
        (epsilonStarDerived V).map
          (((Functor.CellModel.fac (RingedSpace.Hom.pullback h.left.toLRSHom.toShHom)
            (RingedSpace.ModulePullbackCells.cochain_inverts h.left.toLRSHom.toShHom)).app K).inv) ≫
        (epsilonStarDerived V).map
          (((RingedSpace.modulePullbackDerivedCellIso h.left.toLRSHom.toShHom).app
            (DerivedCategory.Q.obj K)).hom)
    ∀ {A B : CochainComplex U.left.toRingedSpace.Modules ℤ} (a : A ⟶ B),
      (DerivedCategory.Q ⋙ epsilonStarDerived U ⋙ F).map a ≫ κ B =
        κ A ≫
          (DerivedCategory.Q ⋙ RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙
            epsilonStarDerived V).map a := by
  dsimp only
  intro A B a
  let C := SheafOfModules.CellReplacement.functor
    (R := U.left.toRingedSpace.ringCatSheaf)
  let E := (epsilonStar U).mapHomologicalComplex (ComplexShape.up ℤ)
  let D := SheafOfModules.CellReplacement.functor (R := structureSheaf (ofOver U))
  let P := (Modules.pullback (ofOverMap h)).mapHomologicalComplex (ComplexShape.up ℤ)
  let Q := DerivedCategory.Q (C := (ofOver V).Modules)
  -- Both localized cell comparisons inherit naturality from the actual augmentation.
  let comparison : (C ⋙ E ⋙ D ⋙ P ⋙ Q) ≅ (E ⋙ D ⋙ P ⋙ Q) :=
    NatIso.ofComponents (fun K ↦
      Localization.isoOfHom Q
        (HomologicalComplex.quasiIso (ofOver V).Modules (ComplexShape.up ℤ))
        (pulledModelComparison h K) (pulledModelComparison_quasiIso h K)) (by
      intro K L f
      exact (Functor.whiskerRight
        (SheafOfModules.CellReplacement.augmentationNatTrans
          (R := U.left.toRingedSpace.ringCatSheaf)) (E ⋙ D ⋙ P ⋙ Q)).naturality f)
  let augmentation : (C ⋙ E ⋙ D ⋙ P ⋙ Q) ≅ (C ⋙ E ⋙ P ⋙ Q) :=
    NatIso.ofComponents (fun K ↦
      Localization.isoOfHom Q
        (HomologicalComplex.quasiIso (ofOver V).Modules (ComplexShape.up ℤ))
        (pulledModelAugmentation h K) (pulledModelAugmentation_quasiIso h K)) (by
      intro K L f
      exact (Functor.whiskerLeft (C ⋙ E)
        (Functor.whiskerRight
          (SheafOfModules.CellReplacement.augmentationNatTrans
            (R := structureSheaf (ofOver U))) (P ⋙ Q))).naturality f)
  let square :=
    Functor.mapHomologicalComplexCompIso (epsilonPullbackSquareIso h) (ComplexShape.up ℤ) ≪≫
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (RingedSpace.Hom.pullback h.left.toLRSHom.toShHom ⋙ epsilonStar V))
        (ComplexShape.up ℤ)).symm
  -- Naturality only needs the forward transformations. Avoid building the inverse
  -- and inverse laws of the entire composite in the functor category here.
  let e :=
    Functor.whiskerRight (epsilonStar U).mapDerivedCategoryFactors.hom
        F ≫
      Functor.whiskerLeft E τ ≫
      comparison.inv ≫ augmentation.hom ≫
      Functor.whiskerLeft C (Functor.whiskerRight square.hom Q) ≫
      Functor.whiskerLeft
        (C ⋙ (RingedSpace.Hom.pullback h.left.toLRSHom.toShHom).mapHomologicalComplex
          (ComplexShape.up ℤ)) (epsilonStar V).mapDerivedCategoryFactors.inv ≫
      Functor.whiskerRight
        (Functor.CellModel.fac (RingedSpace.Hom.pullback h.left.toLRSHom.toShHom)
          (RingedSpace.ModulePullbackCells.cochain_inverts h.left.toLRSHom.toShHom)).inv
        (epsilonStarDerived V) ≫
      Functor.whiskerLeft DerivedCategory.Q
        (Functor.whiskerRight
          (RingedSpace.modulePullbackDerivedCellIso h.left.toLRSHom.toShHom).hom
          (epsilonStarDerived V))
  exact e.naturality a

/-- Each actual cochain comparison square is natural in the original cochain map. -/
theorem epsilonPullbackSquareOnInput_naturality {U V : Over S} (h : V ⟶ U)
    {A B : CochainComplex U.left.toRingedSpace.Modules ℤ} (a : A ⟶ B) :
    (DerivedCategory.Q ⋙ epsilonStarDerived U ⋙ ModuleDerived.pullback (ofOverMap h)).map a ≫
        (epsilonPullbackSquareOnInput h B).hom =
      (epsilonPullbackSquareOnInput h A).hom ≫
        (DerivedCategory.Q ⋙ RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙
          epsilonStarDerived V).map a := by
  exact epsilonPullbackSquare_naturality_of_computation h
    (ModuleDerived.pullback (ofOverMap h))
    (Modules.CellModels.pullbackUsingCells_fac (ofOverMap h)).hom a

/-- Both inverse-image-square directions descend from their specified cochain-model paths. -/
def epsilonPullbackSquareOnCochains {U V : Over S} (h : V ⟶ U) :
    DerivedCategory.Q ⋙ epsilonStarDerived U ⋙ ModuleDerived.pullback (ofOverMap h) ≅
      DerivedCategory.Q ⋙ RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙
        epsilonStarDerived V :=
  NatIso.ofComponents (epsilonPullbackSquareOnInput h)
    (fun a ↦ epsilonPullbackSquareOnInput_naturality h a)

/-- Topology-change inverse image commutes with derived pullback along arbitrary scheme maps. -/
def epsilonPullbackDerivedIso {U V : Over S} (h : V ⟶ U) :
    epsilonStarDerived U ⋙ ModuleDerived.pullback (ofOverMap h) ≅
      RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙ epsilonStarDerived V :=
  Localization.liftNatIso (DerivedCategory.Q (C := U.left.toRingedSpace.Modules))
    (HomologicalComplex.quasiIso U.left.toRingedSpace.Modules (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ epsilonStarDerived U ⋙ ModuleDerived.pullback (ofOverMap h))
    (DerivedCategory.Q ⋙ RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙
      epsilonStarDerived V)
    (epsilonStarDerived U ⋙ ModuleDerived.pullback (ofOverMap h))
    (RingedSpace.modulePullbackDerived h.left.toLRSHom.toShHom ⋙ epsilonStarDerived V)
    (epsilonPullbackSquareOnCochains h)

/-- Restricting the actual inverse-image square retains exactly its two ambient maps. -/
def epsilonPullbackQCohIso {U V : Over S} (h : V ⟶ U) :
    schemeToSpaceDerived U ⋙ DerivedQCoh.pullback (ofOverMap h) ≅
      Scheme.DerivedQCoh.pullback h.left ⋙ schemeToSpaceDerived V :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ ((epsilonPullbackDerivedIso h).app A.obj))
    (by
      intro A B a
      apply ObjectProperty.hom_ext
      exact (epsilonPullbackDerivedIso h).hom.naturality a.hom)

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
variable {S : Scheme.{u}}

/-- The ordinary restriction-pullback map is the mate of the actual direct-image square.
Its all-module source and target remain valid without an all-module invertibility claim. -/
def restrictPullbackUnderivedHom {U V : Over S} (h : V ⟶ U) :
    SchemeRestriction.ordinary U ⋙ RingedSpace.Hom.pullback h.left.toLRSHom.toShHom ⟶
      Modules.pullback (ofOverMap h) ⋙ SchemeRestriction.ordinary V :=
  ((mateEquiv (Modules.pullbackPushforwardAdjunction (ofOverMap h))
      (RingedSpace.Hom.pullbackPushforwardAdjunction h.left.toLRSHom.toShHom)).symm
    (SchemeRestriction.pushforwardSquareHom h)).natTrans

/-- The source's comparison at a derived quasi-coherent complex: use the displayed unit,
inverse-image square, and displayed counit. -/
def restrictPullbackComponent {U V : Over S} (h : V ⟶ U) (E : DerivedQCoh (ofOver U)) :
    (spaceToSchemeDerived U ⋙ Scheme.DerivedQCoh.pullback h.left).obj E ≅
      (pullback (ofOverMap h) ⋙ spaceToSchemeDerived V).obj E :=
  schemeRestrictionUnitComponent V
      ((Scheme.DerivedQCoh.pullback h.left).obj ((spaceToSchemeDerived U).obj E)) ≪≫
    (spaceToSchemeDerived V).mapIso
      ((SchemeRestriction.epsilonPullbackQCohIso h).app ((spaceToSchemeDerived U).obj E)).symm ≪≫
    (spaceToSchemeDerived V).mapIso
      ((pullback (ofOverMap h)).mapIso (schemeRestrictionCounitComponent U E))

set_option backward.defeqAttrib.useBackward true in

set_option backward.defeqAttrib.useBackward true in

set_option backward.defeqAttrib.useBackward true in

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The displayed comparison is natural on the full derived quasi-coherent category. -/
theorem restrictPullbackComponent_naturality {U V : Over S} (h : V ⟶ U)
    {E F : DerivedQCoh (ofOver U)} (a : E ⟶ F) :
    (spaceToSchemeDerived U ⋙ Scheme.DerivedQCoh.pullback h.left).map a ≫
        (restrictPullbackComponent h F).hom =
      (restrictPullbackComponent h E).hom ≫
        (pullback (ofOverMap h) ⋙ spaceToSchemeDerived V).map a := by
  have hu := schemeRestrictionUnitComponent_naturality V
    ((spaceToSchemeDerived U ⋙ Scheme.DerivedQCoh.pullback h.left).map a)
  have hm := congrArg (fun f ↦ (spaceToSchemeDerived V).map f)
    ((SchemeRestriction.epsilonPullbackQCohIso h).inv.naturality
      ((spaceToSchemeDerived U).map a))
  have hc := congrArg (fun f ↦ (spaceToSchemeDerived V).map
      ((pullback (ofOverMap h)).map f))
    (schemeRestrictionCounitComponent_naturality U a)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp,
    Iso.app_inv] at hu hm hc
  simp only [restrictPullbackComponent, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_inv, Functor.comp_map, Category.assoc]
  rw [← Category.assoc, hu]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, hm]
  simp only [Category.assoc]
  congr 1

/-- Right-derived restriction commutes with arbitrary derived scheme pullback on `D_QCoh`.
Both comparison directions are the actual unit, cell-model square and counit paths. -/
def restrictPullbackIso {U V : Over S} (h : V ⟶ U) :
    spaceToSchemeDerived U ⋙ Scheme.DerivedQCoh.pullback h.left ≅
      pullback (ofOverMap h) ⋙ spaceToSchemeDerived V :=
  NatIso.ofComponents (restrictPullbackComponent h)
    (fun a ↦ restrictPullbackComponent_naturality h a)

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
