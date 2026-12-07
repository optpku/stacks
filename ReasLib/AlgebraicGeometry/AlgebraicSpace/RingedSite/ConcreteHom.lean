module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.LeftExact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleRingedTopos
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The morphism of topoi retains the actual constructed adjunction. -/
def topos (f : X ⟶ Y) :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, u}
      (smallEtaleTopology Y) (smallEtaleTopology X) where
  inverseImageFunctor := LeftExactFunctor.of (AlgebraicGeometry.AlgebraicSpace.EtaleTopos.inverseImage f)
  pushforward := AlgebraicGeometry.AlgebraicSpace.EtaleTopos.directImage f
  adjunction := AlgebraicGeometry.AlgebraicSpace.EtaleTopos.adjunction f

/-- The structure sheaf with its actual underlying section types. -/
def structureTypes (X : AlgebraicSpace S) : Sheaf (smallEtaleTopology X) (Type u) :=
  (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj (structureSheaf X)

/-- A small-chart arrow into a fiber product induces its actual scheme map to the target chart. -/
def schemeMap (f : X ⟶ Y) (b : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj b))
      (AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts.inclusion X).op) :
    (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.object X a.right.unop).left ⟶ b.left :=
  yonedaEquiv (a.hom.unop.left ≫ etaleBaseChangeSnd f b)

/-- The map from a chart is unchanged by composing its actual scheme restriction. -/
theorem schemeMap_comp (f : X ⟶ Y) (b : smallEtaleSite Y)
    {a a' : StructuredArrow (op ((etaleBaseChange f).obj b))
      (SpacesEtale.AtlasCharts.inclusion X).op} (g : a ⟶ a') :
    schemeMap f b a' =
      ((SmallEtale.AtlasCharts.inclusion X).map g.right.unop).left ≫ schemeMap f b a := by
  have hw : ofOverMap ((SmallEtale.AtlasCharts.inclusion X).map g.right.unop).left ≫
      a.hom.unop.left = a'.hom.unop.left :=
    congrArg (fun k ↦ k.left) (congrArg Quiver.Hom.unop (StructuredArrow.w g))
  change yonedaEquiv (a'.hom.unop.left ≫ etaleBaseChangeSnd f b) = _
  erw [← hw, Category.assoc]
  exact (yonedaEquiv_naturality _ _).symm

/-- The chart map commutes with the specified second projection of base change. -/
theorem schemeMap_baseChange (f : X ⟶ Y) {b b' : smallEtaleSite Y} (h : b ⟶ b')
    (a : StructuredArrow (op ((etaleBaseChange f).obj b))
      (SpacesEtale.AtlasCharts.inclusion X).op) :
    schemeMap f b' (StructuredArrow.mk (((etaleBaseChange f).map h).op ≫ a.hom)) =
      schemeMap f b a ≫ h.left := by
  have hs : ((etaleBaseChange f).map h).left ≫ etaleBaseChangeSnd f b' =
      etaleBaseChangeSnd f b ≫ ofOverMap h.left :=
    pullback.lift_snd (f := homFunctor f) (g := homFunctor b'.hom) _ _ _
  change yonedaEquiv ((a.hom.unop.left ≫ ((etaleBaseChange f).map h).left) ≫
    etaleBaseChangeSnd f b') = _
  erw [Category.assoc, hs, ← Category.assoc, yonedaEquiv_comp]
  rfl

/-- Naturality of the specified limit lifts is checked on every Kan projection. -/
private theorem ranLift_naturality
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (L : C ⥤ D) (F : C ⥤ E) [∀ P : C ⥤ E, L.HasRightKanExtension P]
    [L.HasPointwiseRightKanExtension F]
    {U V : D} (g : U ⟶ V)
    (c : Cone (StructuredArrow.proj U L ⋙ F))
    (d : Cone (StructuredArrow.proj V L ⋙ F)) (h : c.pt ⟶ d.pt)
    (w : ∀ a : StructuredArrow V L,
      h ≫ d.π.app a = c.π.app (StructuredArrow.mk (g ≫ a.hom))) :
    h ≫ (limit.lift _ d ≫ (L.ranObjObjIsoLimit F V).inv) =
      (limit.lift _ c ≫ (L.ranObjObjIsoLimit F U).inv) ≫ (L.ran.obj F).map g := by
  apply (cancel_mono (L.ranObjObjIsoLimit F V).hom).1
  apply limit.hom_ext
  intro a
  simp only [Category.assoc, Functor.ranObjObjIsoLimit_hom_π]
  rw [← Category.assoc ((L.ran.obj F).map g), ← Functor.map_comp]
  have hc := L.ranObjObjIsoLimit_inv_π F U (StructuredArrow.mk (g ≫ a.hom))
  change (L.ranObjObjIsoLimit F U).inv ≫ (L.ran.obj F).map (g ≫ a.hom) ≫
    (L.ranCounit.app F).app a.right = limit.π _ (StructuredArrow.mk (g ≫ a.hom)) at hc
  have hd := L.ranObjObjIsoLimit_inv_π F V a
  simpa only [Category.assoc, hd, hc, limit.lift_π] using w a

/-- The section cone sends a scalar to its pullback along each explicit scheme map. -/
def structureCone (f : X ⟶ Y) (b : smallEtaleSite Y) :
    Cone (StructuredArrow.proj (op ((etaleBaseChange f).obj b))
      (AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts.inclusion X).op ⋙
        ((AlgebraicGeometry.AlgebraicSpace.EtaleTopos.smallEquivalence X).functor.obj (structureTypes X)).obj) where
  pt := (structureTypes Y).obj.obj (op b)
  π :=
    { app := fun a ↦ TypeCat.ofHom (schemeMap f b a).left.appTop.hom
      naturality := by
        intro a a' g
        ext r
        change (schemeMap f b a').left.appTop r =
          (((SmallEtale.AtlasCharts.inclusion X).map g.right.unop).left.left.appTop)
            ((schemeMap f b a).left.appTop r)
        exact congrArg (fun k ↦ k.left.appTop.hom r) (schemeMap_comp f b g) }

/-- The structure map on every target chart is an actual small-limit lift. -/
def structureUnderlying (f : X ⟶ Y) :
    structureTypes Y ⟶ (AlgebraicGeometry.AlgebraicSpace.EtaleTopos.directImage f).obj (structureTypes X) where
  hom :=
    { app := fun b ↦ limit.lift _ (structureCone f b.unop) ≫
        ((AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
          ((AlgebraicGeometry.AlgebraicSpace.EtaleTopos.smallEquivalence X).functor.obj (structureTypes X)).obj
          (op ((etaleBaseChange f).obj b.unop))).inv
      naturality := by
        intro U V g
        change (structureTypes Y).obj.map g ≫ _ = _ ≫
          ((SpacesEtale.AtlasCharts.inclusion X).op.ran.obj
            ((EtaleTopos.smallEquivalence X).functor.obj (structureTypes X)).obj).map
              ((etaleBaseChange f).map g.unop).op
        refine ranLift_naturality
          (SpacesEtale.AtlasCharts.inclusion X).op
          ((EtaleTopos.smallEquivalence X).functor.obj (structureTypes X)).obj
          ((etaleBaseChange f).map g.unop).op
          (structureCone f U.unop) (structureCone f V.unop) ((structureTypes Y).obj.map g) ?_
        intro a
        ext r
        change (schemeMap f V.unop a).left.appTop (g.unop.left.left.appTop r) =
          (schemeMap f U.unop
            (StructuredArrow.mk (((etaleBaseChange f).map g.unop).op ≫ a.hom))).left.appTop r
        exact (congrArg (fun k ↦ k.left.appTop.hom r)
          (schemeMap_baseChange f g.unop a)).symm }

/-- Ring direct image is the canonical internal-ring lift of the constructed direct image. -/
def ringPushforward (f : X ⟶ Y) :
    Sheaf (smallEtaleTopology X) RingCat.{u} ⥤ Sheaf (smallEtaleTopology Y) RingCat.{u} :=
  (topos f).ringDirectImage

/-- Its underlying sheaf comparison is the canonical ring reconstruction comparison. -/
def forgetIso (f : X ⟶ Y) :
    ringPushforward f ⋙ sheafCompose (smallEtaleTopology Y) (forget RingCat.{u}) ≅
      sheafCompose (smallEtaleTopology X) (forget RingCat.{u}) ⋙
        AlgebraicGeometry.AlgebraicSpace.EtaleTopos.directImage f :=
  (topos f).ringDirectImageForgetIso

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

/-- The canonical ring reconstruction comparison is the identity on section functions. -/
theorem forgetIso_eq_refl (f : X ⟶ Y) : forgetIso f = Iso.refl _ := by
  ext R U x
  simp [forgetIso, MorphismOfTopoiIn.ringDirectImageForgetIso,
    MorphismOfTopoiIn.internalRingDirectImageForgetIso,
    Functor.mapRingOfFiniteProductsForgetIso,
    Sheaf.InternalRing.toInternalForgetIso, Sheaf.InternalRing.fromInternalForgetIso]
  rfl

/-- Evaluate an extended sheaf on the supplied atlas chart. -/
def chartEvaluation (f : X ⟶ Y) (b : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj b)) (SpacesEtale.AtlasCharts.inclusion X).op)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) :=
  EtaleTopos.extensionEvaluation X Q a.hom.unop

/-- Chart evaluation takes the canonical product comparison to the pair of evaluations. -/
theorem chartEvaluation_pair (f : X ⟶ Y) (b : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj b)) (SpacesEtale.AtlasCharts.inclusion X).op)
    (P Q : Sheaf (smallEtaleTopology X) (Type u))
    (x : ((topos f).pushforward.obj P).obj.obj (op b))
    (y : ((topos f).pushforward.obj Q).obj.obj (op b)) :
    letI := LeftExactAdjunction.pushforwardPreservesFiniteProducts (topos f)
    letI := Functor.Monoidal.ofChosenFiniteProducts (topos f).pushforward
    chartEvaluation f b a (P ⊗ Q)
      ((Functor.LaxMonoidal.μ (topos f).pushforward P Q).hom.app (op b) (x, y)) =
        (chartEvaluation f b a P x, chartEvaluation f b a Q y) := by
  let F := (topos f).pushforward
  letI := LeftExactAdjunction.pushforwardPreservesFiniteProducts (topos f)
  letI := Functor.Monoidal.ofChosenFiniteProducts F
  apply Prod.ext
  · have hn := ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (fst P Q) a.hom.unop)
      ((Functor.LaxMonoidal.μ F P Q).hom.app (op b) (x, y))
    have hm := congrArg (fun k ↦ k.hom.app (op b) (x, y))
      (Functor.Monoidal.μ_fst F P Q)
    exact hn.symm.trans (congrArg (chartEvaluation f b a P) hm)
  · have hn := ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (snd P Q) a.hom.unop)
      ((Functor.LaxMonoidal.μ F P Q).hom.app (op b) (x, y))
    have hm := congrArg (fun k ↦ k.hom.app (op b) (x, y))
      (Functor.Monoidal.μ_snd F P Q)
    exact hn.symm.trans (congrArg (chartEvaluation f b a Q) hm)

/-- Evaluation on an atlas chart preserves the canonical internal-ring operations. -/
def chartEvaluationRingHom (f : X ⟶ Y) (b : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj b)) (SpacesEtale.AtlasCharts.inclusion X).op) :
    ((ringPushforward f).obj (structureSheaf X)).obj.obj (op b) →+*
      (structureSheaf X).obj.obj (op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) := by
  let F := (topos f).pushforward
  let P := structureTypes X
  letI := LeftExactAdjunction.pushforwardPreservesFiniteProducts (topos f)
  letI := Functor.Monoidal.ofChosenFiniteProducts F
  refine
    { toFun := chartEvaluation f b a P
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }
  · change chartEvaluation f b a P
      ((F.map (Sheaf.InternalRing.one (structureSheaf X))).hom.app (op b)
        ((Functor.LaxMonoidal.ε F).hom.app (op b) PUnit.unit)) =
      (1 : (structureSheaf X).obj.obj (op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)))
    exact ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (Sheaf.InternalRing.one (structureSheaf X)) a.hom.unop)
      ((Functor.LaxMonoidal.ε F).hom.app (op b) PUnit.unit)
  · intro x y
    change chartEvaluation f b a P
      ((F.map (Sheaf.InternalRing.mul (structureSheaf X))).hom.app (op b)
        ((Functor.LaxMonoidal.μ F P P).hom.app (op b) (x, y))) = _
    have hn := ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (Sheaf.InternalRing.mul (structureSheaf X)) a.hom.unop)
      ((Functor.LaxMonoidal.μ F P P).hom.app (op b) (x, y))
    exact hn.trans (congrArg
      ((Sheaf.InternalRing.mul (structureSheaf X)).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)))
      (chartEvaluation_pair f b a P P x y))
  · change chartEvaluation f b a P
      ((F.map (Sheaf.InternalRing.zero (structureSheaf X))).hom.app (op b)
        ((Functor.LaxMonoidal.ε F).hom.app (op b) PUnit.unit)) =
      (0 : (structureSheaf X).obj.obj (op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)))
    exact ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (Sheaf.InternalRing.zero (structureSheaf X)) a.hom.unop)
      ((Functor.LaxMonoidal.ε F).hom.app (op b) PUnit.unit)
  · intro x y
    change chartEvaluation f b a P
      ((F.map (Sheaf.InternalRing.add (structureSheaf X))).hom.app (op b)
        ((Functor.LaxMonoidal.μ F P P).hom.app (op b) (x, y))) = _
    have hn := ConcreteCategory.congr_hom
      (EtaleTopos.extensionEvaluation_naturality X (Sheaf.InternalRing.add (structureSheaf X)) a.hom.unop)
      ((Functor.LaxMonoidal.μ F P P).hom.app (op b) (x, y))
    exact hn.trans (congrArg
      ((Sheaf.InternalRing.add (structureSheaf X)).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)))
      (chartEvaluation_pair f b a P P x y))

/-- Atlas-chart projections jointly detect equality of direct-image sections. -/
theorem chartEvaluation_ext (f : X ⟶ Y) (b : smallEtaleSite Y)
    {x y : ((ringPushforward f).obj (structureSheaf X)).obj.obj (op b)}
    (h : ∀ a, chartEvaluationRingHom f b a x = chartEvaluationRingHom f b a y) : x = y := by
  let i := (SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
    ((EtaleTopos.smallEquivalence X).functor.obj (structureTypes X)).obj
    (op ((etaleBaseChange f).obj b))
  apply (ConcreteCategory.bijective_of_isIso i.hom).injective
  apply Types.limit_ext
  intro a
  have ha := h a
  change chartEvaluation f b a (structureTypes X) x = chartEvaluation f b a (structureTypes X) y at ha
  dsimp only [chartEvaluation] at ha
  erw [EtaleTopos.extensionEvaluation_atlas] at ha
  exact ha

/-- Each chart component of geometric pullback is the actual scheme pullback of functions. -/
theorem structureUnderlying_chartEvaluation (f : X ⟶ Y) (b : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj b)) (SpacesEtale.AtlasCharts.inclusion X).op)
    (r : (structureSheaf Y).obj.obj (op b)) :
    chartEvaluationRingHom f b a
      (((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app (op b)) r) =
      (schemeMap f b a).left.appTop r := by
  rw [forgetIso_eq_refl]
  change chartEvaluation f b a (structureTypes X) ((structureUnderlying f).hom.app (op b) r) = _
  have h : (structureUnderlying f).hom.app (op b) ≫ chartEvaluation f b a (structureTypes X) =
      (structureCone f b).π.app a := by
    dsimp only [chartEvaluation]
    rw [EtaleTopos.extensionEvaluation_atlas]
    change (limit.lift _ (structureCone f b) ≫
      ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence X).functor.obj (structureTypes X)).obj
        (op ((etaleBaseChange f).obj b))).inv) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, limit.lift_π]
  exact ConcreteCategory.congr_hom h r

/-- The geometric structure map evaluates on every scheme chart, including
non-affine charts, by the represented scheme map. -/
theorem structureUnderlying_schemeEvaluation (f : X ⟶ Y) (b : smallEtaleSite Y)
    (U : smallEtaleSite X)
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj b)
    (r : (structureSheaf Y).obj.obj (op b)) :
    EtaleTopos.extensionEvaluation X (structureTypes X) a
        ((structureUnderlying f).hom.app (op b) r) =
      (yonedaEquiv (a.left ≫ etaleBaseChangeSnd f b)).left.appTop r := by
  apply Functor.IsCoverDense.ext (SmallEtale.AtlasCharts.inclusion X) (structureTypes X) U
  intro c g
  let d : StructuredArrow (op ((etaleBaseChange f).obj b))
      (SpacesEtale.AtlasCharts.inclusion X).op :=
    StructuredArrow.mk ((smallEtaleToSpaces X).map g ≫ a).op
  have hn := ConcreteCategory.congr_hom
    (EtaleTopos.extensionEvaluation_restrict X (structureTypes X) a g)
    ((structureUnderlying f).hom.app (op b) r)
  have hf := structureUnderlying_chartEvaluation f b d r
  rw [forgetIso_eq_refl] at hf
  change EtaleTopos.extensionEvaluation X (structureTypes X)
    ((smallEtaleToSpaces X).map g ≫ a)
    ((structureUnderlying f).hom.app (op b) r) = (schemeMap f b d).left.appTop r at hf
  have hw : schemeMap f b d =
      g.left ≫ yonedaEquiv (a.left ≫ etaleBaseChangeSnd f b) := by
    dsimp only [schemeMap, d]
    change yonedaEquiv ((ofOverMap g.left ≫ a.left) ≫ etaleBaseChangeSnd f b) = _
    rw [Category.assoc]
    exact (yonedaEquiv_naturality _ _).symm
  exact hn.symm.trans (hf.trans (congrArg (fun k ↦ k.left.appTop.hom r) hw))

/-- The section function induced by geometric pullback preserves one. -/
theorem structureMap_map_one (f : X ⟶ Y) (U : (smallEtaleSite Y)ᵒᵖ) :
    ((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) (1 : ((structureSheaf Y).obj.obj U)) =
      (1 : (((ringPushforward f).obj (structureSheaf X)).obj.obj U)) := by
  apply chartEvaluation_ext f U.unop
  intro c
  erw [structureUnderlying_chartEvaluation, map_one, map_one]

/-- The section function induced by geometric pullback preserves multiplication. -/
theorem structureMap_map_mul (f : X ⟶ Y) (U : (smallEtaleSite Y)ᵒᵖ) (a b : ((structureSheaf Y).obj.obj U)) :
    ((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) (a * b) =
      ((inferInstance : Mul (((ringPushforward f).obj (structureSheaf X)).obj.obj U)).mul (((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) a) (((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) b) : (((ringPushforward f).obj (structureSheaf X)).obj.obj U)) := by
  apply chartEvaluation_ext f U.unop
  intro c
  erw [structureUnderlying_chartEvaluation, map_mul, map_mul,
    structureUnderlying_chartEvaluation, structureUnderlying_chartEvaluation]

/-- The section function induced by geometric pullback preserves zero. -/
theorem structureMap_map_zero (f : X ⟶ Y) (U : (smallEtaleSite Y)ᵒᵖ) :
    ((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) (0 : ((structureSheaf Y).obj.obj U)) =
      (0 : (((ringPushforward f).obj (structureSheaf X)).obj.obj U)) := by
  apply chartEvaluation_ext f U.unop
  intro c
  erw [structureUnderlying_chartEvaluation, map_zero, map_zero]

/-- The section function induced by geometric pullback preserves addition. -/
theorem structureMap_map_add (f : X ⟶ Y) (U : (smallEtaleSite Y)ᵒᵖ) (a b : ((structureSheaf Y).obj.obj U)) :
    ((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) (a + b) =
      ((inferInstance : Add (((ringPushforward f).obj (structureSheaf X)).obj.obj U)).add (((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) a) (((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U) b) : (((ringPushforward f).obj (structureSheaf X)).obj.obj U)) := by
  apply chartEvaluation_ext f U.unop
  intro c
  erw [structureUnderlying_chartEvaluation, map_add, map_add,
    structureUnderlying_chartEvaluation, structureUnderlying_chartEvaluation]

/-- The ring-valued structure map has the same section functions as the geometric map. -/
def structureMap (f : X ⟶ Y) :
    structureSheaf Y ⟶ (ringPushforward f).obj (structureSheaf X) where
  hom :=
    { app := fun U ↦ @RingCat.ofHom
        ((structureSheaf Y).obj.obj U)
        (((ringPushforward f).obj (structureSheaf X)).obj.obj U) _ _
        { toFun := ((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.app U)
          map_one' := by exact structureMap_map_one f U
          map_mul' := by exact structureMap_map_mul f U
          map_zero' := by exact structureMap_map_zero f U
          map_add' := by exact structureMap_map_add f U }
      naturality := by
        intro U V g
        ext r
        exact ConcreteCategory.congr_hom
          ((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)).hom.naturality g) r }

/-- The direct presentation preserves the canonical internal-ring operations. -/
theorem structureMap_isRingCompatible (f : X ⟶ Y) :
    RingedSite.ToposHom.Direct.IsRingCompatible (X := ringedSite X) (Y := ringedSite Y)
      (topos f) (ringPushforward f) (forgetIso f) (structureMap f) := by
  let i := (Sheaf.InternalRing.toInternal.{u + 1, u, u} (J := smallEtaleTopology Y)).map (structureMap f)
  let j := Sheaf.InternalRing.Comparison.fromToHom.{u + 1, u, u} (J := smallEtaleTopology Y)
    ((topos f).internalRingDirectImage.obj ((Sheaf.InternalRing.toInternal.{u + 1, u, u} (J := smallEtaleTopology X)).obj (structureSheaf X)))
  have he : (i ≫ j).hom = RingedSite.ToposHom.Direct.underlyingMap
      (X := ringedSite X) (Y := ringedSite Y)
      (topos f) (ringPushforward f) (forgetIso f) (structureMap f) := by
    dsimp only [RingedSite.ToposHom.Direct.underlyingMap]
    rw [forgetIso_eq_refl]
    ext U x
    rfl
  unfold RingedSite.ToposHom.Direct.IsRingCompatible
  erw [← he]
  exact (i ≫ j).isRingHom

/-- The ringed-topos map uses the actual constructed direct-image map and adjunction. -/
def ringedHom (f : X ⟶ Y) :
    RingedSite.ToposHom.{u + 1, u, u + 1, u, u} (ringedSite X) (ringedSite Y) :=
  RingedSite.ToposHom.ofDirectImage.{u + 1, u, u + 1, u, u}
    (topos f) (ringPushforward f) (forgetIso f) (structureMap f) (structureMap_isRingCompatible f)

/-- Ring-valued extension uses actual limits on the essentially small chart index. -/
def ringChartLimits (X : AlgebraicSpace S) (U : (spacesEtaleSite X)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow U (SpacesEtale.AtlasCharts.inclusion X).op) RingCat.{u} :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

/-- The small chart presentation for ring sheaves uses the constructed Kan adjunction. -/
def ringSmallEquivalence (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) RingCat.{u} ≌
      Sheaf (SmallEtale.AtlasCharts.topology X) RingCat.{u} := by
  -- Local instance justification (defeq pin): fix the genuine small ring limits used by the chart restriction and its Kan right adjoint.
  letI (U : (smallEtaleSite X)ᵒᵖ) :
      HasLimitsOfShape (StructuredArrow U (SmallEtale.AtlasCharts.inclusion X).op) RingCat.{u} :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  exact Functor.IsDenseSubsite.RightKanSheafification.equivalence
    (SmallEtale.AtlasCharts.topology X) (smallEtaleTopology X)
    (SmallEtale.AtlasCharts.inclusion X) RingCat.{u}
    (SmallEtale.AtlasCharts.fullyFaithful X)

/-- Ring sheaves on the spaces-étale site have the same explicit small-chart presentation. -/
def ringSpaceEquivalence (X : AlgebraicSpace S) :
    Sheaf (spacesEtaleTopology X) RingCat.{u} ≌
      Sheaf (SmallEtale.AtlasCharts.topology X) RingCat.{u} := by
  -- Local instance justification (defeq pin): retain the specified ring limits when constructing the spaces-chart Kan unit and counit.
  letI := ringChartLimits X
  exact Functor.IsDenseSubsite.RightKanSheafification.equivalence
    (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)
    (SpacesEtale.AtlasCharts.inclusion X) RingCat.{u}
    (SpacesEtale.AtlasCharts.fullyFaithful X)

/-- The reverse chart counit is the specified pointwise right-Kan lift. -/
@[simp] theorem ringSmallEquivalence_counit_inv (X : AlgebraicSpace S)
    (N : Sheaf (SmallEtale.AtlasCharts.topology X) RingCat.{u}) :
    (ringSmallEquivalence X).counitIso.inv.app N =
      Functor.IsDenseSubsite.RightKanSheafification.counitInv
        (SmallEtale.AtlasCharts.topology X) (smallEtaleTopology X)
        (SmallEtale.AtlasCharts.inclusion X) RingCat.{u}
        (SmallEtale.AtlasCharts.fullyFaithful X) N := rfl

/-- The reverse spaces-chart counit uses the same explicit lift on Hom sets. -/
@[simp] theorem ringSpaceEquivalence_counit_inv (X : AlgebraicSpace S)
    (N : Sheaf (SmallEtale.AtlasCharts.topology X) RingCat.{u}) :
    (ringSpaceEquivalence X).counitIso.inv.app N =
      Functor.IsDenseSubsite.RightKanSheafification.counitInv
        (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)
        (SpacesEtale.AtlasCharts.inclusion X) RingCat.{u}
        (SpacesEtale.AtlasCharts.fullyFaithful X) N := rfl

/-- The inverse small-chart unit glues its actual counit on the specified chart sieve. -/
@[simp] theorem ringSmallEquivalence_unit_inv (X : AlgebraicSpace S)
    (N : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (ringSmallEquivalence X).unitIso.inv.app N =
      Functor.IsDenseSubsite.RightKanSheafification.unitInv
        (SmallEtale.AtlasCharts.topology X) (smallEtaleTopology X)
        (SmallEtale.AtlasCharts.inclusion X) RingCat.{u} N := rfl

/-- The inverse spaces-chart unit is the prescribed dense-site amalgamation. -/
@[simp] theorem ringSpaceEquivalence_unit_inv (X : AlgebraicSpace S)
    (N : Sheaf (spacesEtaleTopology X) RingCat.{u}) :
    (ringSpaceEquivalence X).unitIso.inv.app N =
      Functor.IsDenseSubsite.RightKanSheafification.unitInv
        (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)
        (SpacesEtale.AtlasCharts.inclusion X) RingCat.{u} N := rfl

/-- Extend a ring sheaf through small charts, retaining its ring operations and restriction maps. -/
def ringExtension (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) RingCat.{u} ⥤ Sheaf (spacesEtaleTopology X) RingCat.{u} :=
  (ringSmallEquivalence X).functor ⋙ (ringSpaceEquivalence X).inverse

/-- The chart counit hom followed by its inv is the identity on the restricted ring sheaf. -/
private theorem ringExtensionChart_hom_inv_id (X : AlgebraicSpace S)
    (N : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    let e := (ringSpaceEquivalence X).counitIso.app ((ringSmallEquivalence X).functor.obj N)
    e.hom.hom ≫ e.inv.hom = 𝟙 _ := by
  dsimp only
  exact congrArg (sheafToPresheaf (SmallEtale.AtlasCharts.topology X) RingCat.{u}).map
    ((ringSpaceEquivalence X).counitIso.app ((ringSmallEquivalence X).functor.obj N)).hom_inv_id

/-- The chart counit inv followed by its hom is the identity on the restricted ring sheaf. -/
private theorem ringExtensionChart_inv_hom_id (X : AlgebraicSpace S)
    (N : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    let e := (ringSpaceEquivalence X).counitIso.app ((ringSmallEquivalence X).functor.obj N)
    e.inv.hom ≫ e.hom.hom = 𝟙 _ := by
  dsimp only
  exact congrArg (sheafToPresheaf (SmallEtale.AtlasCharts.topology X) RingCat.{u}).map
    ((ringSpaceEquivalence X).counitIso.app ((ringSmallEquivalence X).functor.obj N)).inv_hom_id

/-- The small-chart counit identifies restriction of the constructed ring extension. -/
def ringExtensionRestrictionIso (X : AlgebraicSpace S) :
    ringExtension X ⋙ (smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology X) (spacesEtaleTopology X) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun N ↦
      let e := (ringSpaceEquivalence X).counitIso.app ((ringSmallEquivalence X).functor.obj N)
      let i : (SmallEtale.AtlasCharts.inclusion X).op ⋙
          (((smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
            (smallEtaleTopology X) (spacesEtaleTopology X)).obj ((ringExtension X).obj N)).obj ≅
          (SmallEtale.AtlasCharts.inclusion X).op ⋙ N.obj :=
        { hom := e.hom.hom, inv := e.inv.hom, hom_inv_id := by exact ringExtensionChart_hom_inv_id X N,
          inv_hom_id := by exact ringExtensionChart_inv_hom_id X N }
      { hom := ⟨Functor.IsCoverDense.sheafHom i.hom⟩
        inv := ⟨Functor.IsCoverDense.sheafHom i.inv⟩
        hom_inv_id := by
          apply (ringSmallEquivalence X).functor.map_injective
          apply Sheaf.hom_ext
          change Functor.whiskerLeft (SmallEtale.AtlasCharts.inclusion X).op
            (Functor.IsCoverDense.sheafHom i.hom ≫
              Functor.IsCoverDense.sheafHom i.inv) = 𝟙 _
          rw [Functor.whiskerLeft_comp, Functor.IsCoverDense.sheafHom_restrict_eq,
            Functor.IsCoverDense.sheafHom_restrict_eq]
          exact i.hom_inv_id
        inv_hom_id := by
          apply (ringSmallEquivalence X).functor.map_injective
          apply Sheaf.hom_ext
          change Functor.whiskerLeft (SmallEtale.AtlasCharts.inclusion X).op
            (Functor.IsCoverDense.sheafHom i.inv ≫
              Functor.IsCoverDense.sheafHom i.hom) = 𝟙 _
          rw [Functor.whiskerLeft_comp, Functor.IsCoverDense.sheafHom_restrict_eq,
            Functor.IsCoverDense.sheafHom_restrict_eq]
          exact i.inv_hom_id })
    (by
      intro N M g
      apply (ringSmallEquivalence X).functor.map_injective
      apply Sheaf.hom_ext
      change Functor.whiskerLeft (SmallEtale.AtlasCharts.inclusion X).op
          (_ ≫ Functor.IsCoverDense.sheafHom _) =
        Functor.whiskerLeft (SmallEtale.AtlasCharts.inclusion X).op
          (Functor.IsCoverDense.sheafHom _ ≫ _)
      simp only [Functor.whiskerLeft_comp,
        Functor.IsCoverDense.sheafHom_restrict_eq]
      exact congrArg (sheafToPresheaf (SmallEtale.AtlasCharts.topology X) RingCat.{u}).map
        ((ringSpaceEquivalence X).counitIso.hom.naturality
          ((ringSmallEquivalence X).functor.map g)))

/-- Evaluate the ring extension on an actual scheme chart by restriction and the small-chart counit. -/
def ringExtensionEvaluation (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) RingCat.{u})
    {W : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) :
    ((ringExtension X).obj Q).obj.obj (op W) ⟶ Q.obj.obj (op U) :=
  ((ringExtension X).obj Q).obj.map a.op ≫
    ((ringExtensionRestrictionIso X).hom.app Q).hom.app (op U)

/-- Restrict a cone over all scheme charts to the supplied small chart family. -/
def ringExtensionSmallCone (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) RingCat.{u})
    (W : spacesEtaleSite X)
    (c : Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj)) :
    Cone (StructuredArrow.proj (op W) (SpacesEtale.AtlasCharts.inclusion X).op ⋙
      ((ringSmallEquivalence X).functor.obj Q).obj) where
  pt := c.pt
  π :=
    { app := fun a ↦ c.π.app
        (StructuredArrow.mk (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) a.hom)
      naturality := by
        intro a b g
        let h :
            StructuredArrow.mk
                (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) a.hom ⟶
              StructuredArrow.mk
                (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj b.right.unop)) b.hom :=
          StructuredArrow.homMk (T := (smallEtaleToSpaces X).op)
            ((SmallEtale.AtlasCharts.inclusion X).op.map g.right)
            (by exact StructuredArrow.w g)
        exact c.π.naturality h }

/-- Lift an actual cone of ring maps into the small-chart extension, using genuine small limits. -/
def ringExtensionLift (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) RingCat.{u})
    (W : spacesEtaleSite X)
    (c : Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj)) :
    c.pt ⟶ ((ringExtension X).obj Q).obj.obj (op W) := by
  -- Local instance justification (defeq pin): the limit lift uses exactly the ring limits chosen for the explicit spaces-chart extension.
  letI := ringChartLimits X
  exact limit.lift _ (ringExtensionSmallCone X Q W c) ≫
    ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
      ((ringSmallEquivalence X).functor.obj Q).obj (op W)).inv

/-- Pullback of regular functions into every small chart over the actual fibre product. -/
def ringStructureCone (f : X ⟶ Y) (b : smallEtaleSite Y) :
    Cone (StructuredArrow.proj (op ((etaleBaseChange f).obj b))
      (SpacesEtale.AtlasCharts.inclusion X).op ⋙
        ((ringSmallEquivalence X).functor.obj (structureSheaf X)).obj) where
  pt := (structureSheaf Y).obj.obj (op b)
  π :=
    { app := fun a ↦ (forget₂ CommRingCat RingCat).map (schemeMap f b a).left.appTop
      naturality := by
        intro a a' g
        ext r
        change (schemeMap f b a').left.appTop r =
          (((SmallEtale.AtlasCharts.inclusion X).map g.right.unop).left.left.appTop)
            ((schemeMap f b a).left.appTop r)
        exact congrArg (fun k ↦ k.left.appTop.hom r) (schemeMap_comp f b g) }

/-- The structure map into the ring extension is the actual small-limit lift of scheme maps. -/
def ringExtensionStructureMap (f : X ⟶ Y) :
    structureSheaf Y ⟶ ((etaleBaseChange f).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology Y) (spacesEtaleTopology X)).obj
        ((ringExtension X).obj (structureSheaf X)) := by
  -- Local instance justification (defeq pin): use the same small ring limits as ringSpaceEquivalence, so the lift lands in that exact extension.
  letI := ringChartLimits X
  exact ⟨{
    app := fun b ↦ limit.lift _ (ringStructureCone f b.unop) ≫
      ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((ringSmallEquivalence X).functor.obj (structureSheaf X)).obj
        (op ((etaleBaseChange f).obj b.unop))).inv
    naturality := by
        intro U V g
        change (structureSheaf Y).obj.map g ≫ _ = _ ≫
          ((SpacesEtale.AtlasCharts.inclusion X).op.ran.obj
            ((ringSmallEquivalence X).functor.obj (structureSheaf X)).obj).map
              ((etaleBaseChange f).map g.unop).op
        refine ranLift_naturality
          (SpacesEtale.AtlasCharts.inclusion X).op
          ((ringSmallEquivalence X).functor.obj (structureSheaf X)).obj
          ((etaleBaseChange f).map g.unop).op
          (ringStructureCone f U.unop) (ringStructureCone f V.unop)
          ((structureSheaf Y).obj.map g) ?_
        intro a
        ext r
        change (schemeMap f V.unop a).left.appTop (g.unop.left.left.appTop r) =
          (schemeMap f U.unop
            (StructuredArrow.mk (((etaleBaseChange f).map g.unop).op ≫ a.hom))).left.appTop r
        exact (congrArg (fun k ↦ k.left.appTop.hom r)
          (schemeMap_baseChange f g.unop a)).symm }⟩

end AlgebraicGeometry.AlgebraicSpace.EtaleRingedTopos

namespace AlgebraicGeometry.AlgebraicSpace.EtaleAdditive
variable {S : Scheme.{u}}

/-- Continuous direct image and coefficient composition have definitionally equal
carriers and maps, so their comparison is the actual identity isomorphism. -/
def continuousComposeIso
    {C D : Type _} [Category C] [Category D] {A B : Type _} [Category A] [Category B]
    (v : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [v.IsContinuous J K] [J.HasSheafCompose F] [K.HasSheafCompose F] :
    v.sheafPushforwardContinuous A J K ⋙ sheafCompose J F ≅
      sheafCompose K F ⋙ v.sheafPushforwardContinuous B J K := Iso.refl _

/-- Forgetting ring structure preserves the actual small-chart right Kan extensions. -/
theorem ringForgetPreservesRan (X : AlgebraicSpace S) :
    (forget RingCat.{u}).PreservesRightKanExtensions (SpacesEtale.AtlasCharts.inclusion X).op := by
  -- Local instance justification (defeq pin): the preservation calculation uses the explicit ring limits of ringSpaceEquivalence.
  letI := EtaleRingedTopos.ringChartLimits X
  -- Local instance justification (defeq pin): assemble pointwise right Kan extensions from those exact small ring limits before proving forgetful preservation.
  letI (P : (SmallEtale.AtlasCharts.Site X)ᵒᵖ ⥤ RingCat.{u}) :
      (SpacesEtale.AtlasCharts.inclusion X).op.HasPointwiseRightKanExtension P := by
    intro U
    infer_instance
  -- Local instance justification (proof-local temporary data): transport ring-forgetful limit preservation from the actual small model of each comma category.
  letI (U : (spacesEtaleSite X)ᵒᵖ) :
      PreservesLimitsOfShape (StructuredArrow U (SpacesEtale.AtlasCharts.inclusion X).op)
        (forget RingCat.{u}) :=
    preservesLimitsOfShape_of_equiv
      (equivSmallModel.{u} (StructuredArrow U (SpacesEtale.AtlasCharts.inclusion X).op)).symm
      (forget RingCat.{u})
  intro P
  infer_instance

/-- Forgetting ring operations commutes with the constructed spaces-étale ring extension. -/
def ringExtensionForgetIso (X : AlgebraicSpace S) :
    EtaleRingedTopos.ringExtension X ⋙ sheafCompose (spacesEtaleTopology X) (forget RingCat.{u}) ≅
      sheafCompose (smallEtaleTopology X) (forget RingCat.{u}) ⋙ EtaleTopos.extension X := by
  -- Local instance justification (defeq pin): select the ring-limit witness stored by the extension whose comparison is constructed here.
  letI := EtaleRingedTopos.ringChartLimits X
  -- Local instance justification (proof-local temporary data): the proved forgetful preservation witness supplies the explicit Kan comparison maps.
  letI := ringForgetPreservesRan X
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (EtaleRingedTopos.ringSmallEquivalence X).functor
      (Functor.sheafPushforwardCocontinuous.compSheafComposeIso
        (SpacesEtale.AtlasCharts.inclusion X) (forget RingCat.{u})
        (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (continuousComposeIso
        (SmallEtale.AtlasCharts.inclusion X) (forget RingCat.{u})
        (SmallEtale.AtlasCharts.topology X) (smallEtaleTopology X))
      (EtaleTopos.spaceEquivalence X).inverse ≪≫ Functor.associator _ _ _

end AlgebraicGeometry.AlgebraicSpace.EtaleAdditive

namespace AlgebraicGeometry.AlgebraicSpace.EtaleRingedTopos
variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the fixed ring extension counit is its original chartwise Kan counit. -/
theorem ringExtensionRestrictionIso_hom_restrict (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    Functor.whiskerLeft (SmallEtale.AtlasCharts.inclusion X).op
      (((ringExtensionRestrictionIso X).hom.app Q).hom) =
    ((ringSpaceEquivalence X).counitIso.hom.app
      ((ringSmallEquivalence X).functor.obj Q)).hom := by
  exact Functor.IsCoverDense.sheafHom_restrict_eq _

set_option backward.isDefEq.respectTransparency false in
private theorem ringExtensionChart_counit_hom (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    ((ringSpaceEquivalence X).counitIso.hom.app
      ((ringSmallEquivalence X).functor.obj Q)).hom =
      (SpacesEtale.AtlasCharts.inclusion X).op.ranCounit.app
        (((ringSmallEquivalence X).functor.obj Q).obj) := by
  letI := ringChartLimits X
  change (((SpacesEtale.AtlasCharts.inclusion X).sheafAdjunctionCocontinuous RingCat.{u}
    (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)).counit.app
      ((ringSmallEquivalence X).functor.obj Q)).hom = _
  rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]

set_option backward.isDefEq.respectTransparency false in
private theorem typeExtensionChart_counit_hom (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) :
    ((EtaleTopos.spaceEquivalence X).counitIso.hom.app
      ((EtaleTopos.smallEquivalence X).functor.obj Q)).hom =
      (SpacesEtale.AtlasCharts.inclusion X).op.ranCounit.app
        (((EtaleTopos.smallEquivalence X).functor.obj Q).obj) := by
  change (((SpacesEtale.AtlasCharts.inclusion X).sheafAdjunctionCocontinuous (Type u)
    (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)).counit.app
      ((EtaleTopos.smallEquivalence X).functor.obj Q)).hom = _
  rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting ring operations commutes with the specified extension counit. -/
theorem ringExtensionForgetIso_restriction (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    ((smallEtaleToSpaces X).sheafPushforwardContinuous (Type u)
        (smallEtaleTopology X) (spacesEtaleTopology X)).map
          ((EtaleAdditive.ringExtensionForgetIso X).hom.app Q) ≫
        (EtaleTopos.extensionRestrictionIso X).hom.app
          ((sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj Q) =
      (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        ((ringExtensionRestrictionIso X).hom.app Q) := by
  letI := ringChartLimits X
  letI := EtaleAdditive.ringForgetPreservesRan X
  let QT := (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj Q
  let P := ((ringSmallEquivalence X).functor.obj Q).obj
  let I := (SpacesEtale.AtlasCharts.inclusion X).op
  apply (EtaleTopos.smallEquivalence X).functor.map_injective
  ext U r
  have ht := congrArg (fun k ↦ k.hom.app U)
    (EtaleTopos.extensionRestrictionIso_map_hom X QT)
  change ((EtaleTopos.extensionRestrictionIso X).hom.app QT).hom.app
      (op ((SmallEtale.AtlasCharts.inclusion X).obj U.unop)) = _ at ht
  rw [typeExtensionChart_counit_hom] at ht
  have hr := congrArg (fun k ↦ (forget RingCat.{u}).map (k.app U))
    (ringExtensionRestrictionIso_hom_restrict X Q)
  change (forget RingCat.{u}).map
      (((ringExtensionRestrictionIso X).hom.app Q).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj U.unop))) = _ at hr
  rw [ringExtensionChart_counit_hom] at hr
  change
    (((EtaleAdditive.ringExtensionForgetIso X).hom.app Q).hom.app
        (op ((SpacesEtale.AtlasCharts.inclusion X).obj U.unop)) ≫
      ((EtaleTopos.extensionRestrictionIso X).hom.app QT).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj U.unop))) r =
    ((forget RingCat.{u}).map
      (((ringExtensionRestrictionIso X).hom.app Q).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj U.unop)))) r
  rw [ht, hr]
  have hk :
      ((EtaleAdditive.ringExtensionForgetIso X).hom.app Q).hom.app (I.obj U) ≫
          (I.ranCounit.app (P ⋙ forget RingCat.{u})).app U =
        (forget RingCat.{u}).map ((I.ranCounit.app P).app U) := by
    have he : ((EtaleAdditive.ringExtensionForgetIso X).hom.app Q).hom.app (I.obj U) =
        (Functor.rightKanExtensionCompIsoOfPreserves (forget RingCat.{u}) P I).hom.app (I.obj U) := by
      have hp {F G : Sheaf (spacesEtaleTopology X) (Type u)} (α : F.obj ⟶ G.obj) :
          ((sheafToPresheaf (spacesEtaleTopology X) (Type u)).preimage α).hom = α :=
        (sheafToPresheaf (spacesEtaleTopology X) (Type u)).map_preimage α
      simp [EtaleAdditive.ringExtensionForgetIso,
        Functor.sheafPushforwardCocontinuous.compSheafComposeIso,
        EtaleAdditive.continuousComposeIso,
        Functor.fullyFaithfulCancelRight_hom_app, hp, P, I]
      rfl
    rw [he]
    exact Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app _ _ _ _
  exact congrArg (fun k ↦ k r) hk

set_option backward.isDefEq.respectTransparency false in
/-- The specified ring-valued structure map forgets to the original geometric map. -/
theorem ringExtensionStructureMap_forget {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
        (ringExtensionStructureMap f) ≫
      ((etaleBaseChange f).sheafPushforwardContinuous (Type u)
        (smallEtaleTopology Y) (spacesEtaleTopology X)).map
          ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X)) =
      structureUnderlying f := by
  letI := ringChartLimits X
  letI := EtaleAdditive.ringForgetPreservesRan X
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let P := ((ringSmallEquivalence X).functor.obj (structureSheaf X)).obj
  let T := P ⋙ forget RingCat.{u}
  let I := (SpacesEtale.AtlasCharts.inclusion X).op
  let W := op ((etaleBaseChange f).obj U.unop)
  let e := Functor.rightKanExtensionCompIsoOfPreserves (forget RingCat.{u}) P I
  change (forget RingCat.{u}).map ((ringExtensionStructureMap f).hom.app U) ≫
      ((EtaleAdditive.ringExtensionForgetIso X).hom.app (structureSheaf X)).hom.app W =
    (structureUnderlying f).hom.app U
  have he : ((EtaleAdditive.ringExtensionForgetIso X).hom.app
      (structureSheaf X)).hom.app W = e.hom.app W := by
    have hp {F G : Sheaf (spacesEtaleTopology X) (Type u)} (α : F.obj ⟶ G.obj) :
        ((sheafToPresheaf (spacesEtaleTopology X) (Type u)).preimage α).hom = α :=
      (sheafToPresheaf (spacesEtaleTopology X) (Type u)).map_preimage α
    simp [EtaleAdditive.ringExtensionForgetIso,
      Functor.sheafPushforwardCocontinuous.compSheafComposeIso,
      EtaleAdditive.continuousComposeIso,
      Functor.fullyFaithfulCancelRight_hom_app, hp, e, P, I]
    rfl
  rw [he]
  apply (I.isPointwiseRightKanExtensionRanCounit T W).hom_ext
  intro a
  change ((forget RingCat.{u}).map ((ringExtensionStructureMap f).hom.app U) ≫ e.hom.app W) ≫
      ((I.ran.obj T).map a.hom ≫ (I.ranCounit.app T).app a.right) =
    (structureUnderlying f).hom.app U ≫
      ((I.ran.obj T).map a.hom ≫ (I.ranCounit.app T).app a.right)
  have hn := e.hom.naturality a.hom
  change (forget RingCat.{u}).map ((I.ran.obj P).map a.hom) ≫ e.hom.app (I.obj a.right) =
    e.hom.app W ≫ (I.ran.obj T).map a.hom at hn
  have hc := Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app
    (forget RingCat.{u}) P I a.right
  change e.hom.app (I.obj a.right) ≫ (I.ranCounit.app T).app a.right =
    (forget RingCat.{u}).map ((I.ranCounit.app P).app a.right) at hc
  simp only [Category.assoc]
  erw [← reassoc_of% hn, hc]
  change (forget RingCat.{u}).map
      ((limit.lift _ (ringStructureCone f U.unop) ≫ (I.ranObjObjIsoLimit P W).inv) ≫
        (I.ran.obj P).map a.hom ≫ (I.ranCounit.app P).app a.right) =
    (limit.lift _ (structureCone f U.unop) ≫ (I.ranObjObjIsoLimit T W).inv) ≫
      (I.ran.obj T).map a.hom ≫ (I.ranCounit.app T).app a.right
  simp only [Category.assoc, Functor.ranObjObjIsoLimit_inv_π]
  erw [limit.lift_π, limit.lift_π]
  rfl


/-- The constructed small ringed-topos structure map forgets to the inverse
mate of the original geometric direct-image map. -/
theorem ringedHom_structureMap_forget {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (ringedHom f).structureMap =
      ((topos f).adjunction.homEquiv _ _).symm (structureUnderlying f) := by
  dsimp only [ringedHom, RingedSite.ToposHom.ofDirectImage,
    RingedSite.ToposHom.Direct.inverseStructureMap,
    RingedSite.ToposHom.Direct.inverseMap]
  simp only [MorphismOfTopoiIn.internalRingAdjunction,
    Functor.mapRingOfFiniteProductsAdjunction, Functor.mapRingAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  ext U r
  change ((((topos f).adjunction.homEquiv _ _).symm
    ((structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X)) ≫
      (forgetIso f).hom.app (structureSheaf X))).hom.app U) r = _
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- Restriction to the small site, retaining the actual extension adjunction. -/
def ringRestrictionTopos (X : AlgebraicSpace S) :
    MorphismOfTopoiIn.{u + 1, u + 1, u + 1, u, u}
      (spacesEtaleTopology X) (smallEtaleTopology X) where
  inverseImageFunctor := LeftExactFunctor.of (EtaleTopos.siteEquivalence X).functor
  pushforward := EtaleTopos.extension X
  adjunction := (EtaleTopos.siteEquivalence X).toAdjunction

/-- Extension from the small site, with the specified inverse equivalence adjunction. -/
def ringExtensionTopos (X : AlgebraicSpace S) :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u + 1, u}
      (smallEtaleTopology X) (spacesEtaleTopology X) where
  inverseImageFunctor := LeftExactFunctor.of (EtaleTopos.siteEquivalence X).inverse
  pushforward := EtaleTopos.restriction X
  adjunction := (EtaleTopos.siteEquivalence X).symm.toAdjunction

/-- Ring-valued restriction to the small site. -/
abbrev ringRestriction (X : AlgebraicSpace S) :=
  (smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
    (smallEtaleTopology X) (spacesEtaleTopology X)

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Sheaf.InternalRing

section RingTransportForget

variable {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
    {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
    {J₂ : GrothendieckTopology C₂}
    [J₀.HasSheafCompose (forget RingCat.{u})]
    [J₁.HasSheafCompose (forget RingCat.{u})]
    [J₂.HasSheafCompose (forget RingCat.{u})]

/-- The ring reconstruction comparison is the identity on the underlying sheaf. -/
theorem ringTransport_inverse_forget_hom
    (f : MorphismOfTopoiIn.{_, _, _, _, u} J₀ J₁)
    (R : Sheaf J₀ RingCat.{u}) :
    f.ringInverseImageForgetIso.hom.app R = 𝟙 _ := by
  change f.inverseImage.map (𝟙 _) = 𝟙 _
  exact f.inverseImage.map_id _

/-- The inverse reconstruction comparison is also the identity on the underlying sheaf. -/
theorem ringTransport_inverse_forget_inv
    (f : MorphismOfTopoiIn.{_, _, _, _, u} J₀ J₁)
    (R : Sheaf J₀ RingCat.{u}) :
    f.ringInverseImageForgetIso.inv.app R = 𝟙 _ := by
  change f.inverseImage.map (𝟙 _) = 𝟙 _
  exact f.inverseImage.map_id _

/-- Applying ring inverse image to a ring morphism keeps its specified Type inverse image. -/
theorem ringTransport_inverse_map_forget
    (f : MorphismOfTopoiIn.{_, _, _, _, u} J₀ J₁)
    {R T : Sheaf J₀ RingCat.{u}} (h : R ⟶ T) :
    (sheafCompose J₁ (forget RingCat.{u})).map (f.ringInverseImage.map h) =
      f.inverseImage.map ((sheafCompose J₀ (forget RingCat.{u})).map h) := rfl

/-- Lifting a specified natural isomorphism keeps its specified underlying map. -/
theorem ringTransport_natIso_hom_forget
    (f g : MorphismOfTopoiIn.{_, _, _, _, u} J₀ J₁)
    (e : f.inverseImage ≅ g.inverseImage) (R : Sheaf J₀ RingCat.{u}) :
    (sheafCompose J₁ (forget RingCat.{u})).map
      ((MorphismOfTopoiIn.ringInverseImageNatIso e).hom.app R) =
        e.hom.app ((sheafCompose J₀ (forget RingCat.{u})).obj R) := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The ring composition comparison is the identity on the underlying Type inverse images. -/
theorem ringTransport_comp_inv_forget
    (f : MorphismOfTopoiIn.{_, _, _, _, u} J₀ J₁)
    (g : MorphismOfTopoiIn.{_, _, _, _, u} J₁ J₂)
    (R : Sheaf J₀ RingCat.{u}) :
    (sheafCompose J₂ (forget RingCat.{u})).map
      ((MorphismOfTopoiIn.ringInverseImageCompIso f g).inv.app R) = 𝟙 _ := by
  ext U r
  change ((g.inverseImage.map (𝟙 _)).hom.app U) r = r
  exact congrArg (fun k ↦ k.hom.app U r) (g.inverseImage.map_id _)

set_option maxRecDepth 4096 in
/-- The ring inverse-image identity comparison keeps the identity of the underlying sheaf. -/
theorem ringTransport_id_hom_forget (R : Sheaf J₀ RingCat.{u}) :
    (sheafCompose J₀ (forget RingCat.{u})).map
      ((MorphismOfTopoiIn.ringInverseImageIdIso.{_, _, u} (J₀ := J₀)).hom.app R) = 𝟙 _ := by
  ext U r
  rfl

end RingTransportForget

/-- The identity on sections compares actual ring restriction with restriction
of the internal ring.  The product comparison is checked on both projections. -/
def ringRestrictionInternalIso (X : AlgebraicSpace S)
    (P : Sheaf (spacesEtaleTopology X) RingCat.{u}) :
    toInternal.{u + 1, u, u}.obj ((ringRestriction X).obj P) ≅
      (ringRestrictionTopos X).internalRingInverseImage.obj (toInternal.{u + 1, u + 1, u}.obj P) := by
  let F := EtaleTopos.restriction X
  let A := toInternal.{u + 1, u, u}.obj ((ringRestriction X).obj P)
  let B := (ringRestrictionTopos X).internalRingInverseImage.obj (toInternal.{u + 1, u + 1, u}.obj P)
  letI : PreservesFiniteProducts F :=
    by
      change PreservesFiniteProducts (EtaleTopos.siteEquivalence X).functor
      infer_instance
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  have hμ (M N : Sheaf (spacesEtaleTopology X) (Type u)) (U : (smallEtaleSite X)ᵒᵖ)
      (z : (F.obj M ⊗ F.obj N).obj.obj U) :
      ((Functor.LaxMonoidal.μ F M N).hom.app U) z = z := by
    apply Prod.ext
    · exact congrArg (fun k ↦ (k.hom.app U) z) (Functor.Monoidal.μ_fst F M N)
    · exact congrArg (fun k ↦ (k.hom.app U) z) (Functor.Monoidal.μ_snd F M N)
  have h : @IsRingHom (Sheaf (smallEtaleTopology X) (Type u)) _ _ A.X B.X
      A.ringObj.toAddGrpObj.toAddMonObj B.ringObj.toAddGrpObj.toAddMonObj
      A.ringObj.toMonObj B.ringObj.toMonObj (𝟙 _) := by
    refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
    · ext U x
      rfl
    · ext U x
      letI : Ring (A.X.obj.obj U) :=
        (P.obj.obj ((smallEtaleToSpaces X).op.obj U)).ring
      letI : Ring ((underlying.{u + 1, u + 1, u} P).obj.obj
          ((smallEtaleToSpaces X).op.obj U)) :=
        (P.obj.obj ((smallEtaleToSpaces X).op.obj U)).ring
      change x.1 + x.2 =
        (((Functor.LaxMonoidal.μ F (underlying.{u + 1, u + 1, u} P) (underlying.{u + 1, u + 1, u} P)).hom.app U) x).1 +
        (((Functor.LaxMonoidal.μ F (underlying.{u + 1, u + 1, u} P) (underlying.{u + 1, u + 1, u} P)).hom.app U) x).2
      rw [hμ]
    · ext U x
      rfl
    · ext U x
      letI : Ring (A.X.obj.obj U) :=
        (P.obj.obj ((smallEtaleToSpaces X).op.obj U)).ring
      letI : Ring ((underlying.{u + 1, u + 1, u} P).obj.obj
          ((smallEtaleToSpaces X).op.obj U)) :=
        (P.obj.obj ((smallEtaleToSpaces X).op.obj U)).ring
      change x.1 * x.2 =
        (((Functor.LaxMonoidal.μ F (underlying.{u + 1, u + 1, u} P) (underlying.{u + 1, u + 1, u} P)).hom.app U) x).1 *
        (((Functor.LaxMonoidal.μ F (underlying.{u + 1, u + 1, u} P) (underlying.{u + 1, u + 1, u} P)).hom.app U) x).2
      rw [hμ]
  have h' : @IsRingHom (Sheaf (smallEtaleTopology X) (Type u)) _ _ B.X A.X
      B.ringObj.toAddGrpObj.toAddMonObj A.ringObj.toAddGrpObj.toAddMonObj
      B.ringObj.toMonObj A.ringObj.toMonObj (𝟙 _) := {
    zero_hom := by simpa using h.zero_hom.symm
    add_hom := by simpa using h.add_hom.symm
    one_hom := by simpa using h.one_hom.symm
    mul_hom := by simpa using h.mul_hom.symm }
  exact {
    hom := @RingObjCat.Hom.mk (Sheaf (smallEtaleTopology X) (Type u)) _ _
      (sheafBraidedCategory (smallEtaleTopology X)) A B (𝟙 _) h
    inv := @RingObjCat.Hom.mk (Sheaf (smallEtaleTopology X) (Type u)) _ _
      (sheafBraidedCategory (smallEtaleTopology X)) B A (𝟙 _) h'
    hom_inv_id := by apply RingObjCat.Hom.ext; rfl
    inv_hom_id := by apply RingObjCat.Hom.ext; rfl }

/-- Reconstruct the preceding identity-on-sections internal-ring comparison. -/
def ringRestrictionLiftIso (X : AlgebraicSpace S)
    (P : Sheaf (spacesEtaleTopology X) RingCat.{u}) :
    (ringRestriction X).obj P ≅ (ringRestrictionTopos X).ringInverseImage.obj P :=
  (toFromIso.{u + 1, u, u}.app ((ringRestriction X).obj P)).symm ≪≫
    fromInternal.{u + 1, u, u}.mapIso (ringRestrictionInternalIso X P)

/-- Actual restriction and its ring lift have identical underlying section maps. -/
theorem ringRestrictionLiftIso_forget (X : AlgebraicSpace S)
    (P : Sheaf (spacesEtaleTopology X) RingCat.{u}) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
      (ringRestrictionLiftIso X P).hom = 𝟙 _ := by
  ext U r
  rfl

/-- Ring-valued restriction acts on underlying maps by actual Type-valued restriction. -/
theorem ringRestriction_map_forget (X : AlgebraicSpace S)
    {P Q : Sheaf (spacesEtaleTopology X) RingCat.{u}} (h : P ⟶ Q) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        ((ringRestriction X).map h) =
      (EtaleTopos.restriction X).map
        ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map h) := rfl

/-- The specified Type counit, lifted through the two ring inverse images. -/
def ringExtensionLiftCounitIso (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (ringRestriction X).obj ((ringExtensionTopos X).ringInverseImage.obj Q) ≅ Q :=
  ringRestrictionLiftIso X _ ≪≫
    ((MorphismOfTopoiIn.ringInverseImageCompIso
      (ringExtensionTopos X) (ringRestrictionTopos X)).app Q).symm ≪≫
    (MorphismOfTopoiIn.ringInverseImageNatIso
      (f := MorphismOfTopoiIn.comp (ringExtensionTopos X) (ringRestrictionTopos X))
      (g := MorphismOfTopoiIn.id.{u + 1, u, u} (smallEtaleTopology X))
      (EtaleTopos.extensionRestrictionIso X)).app Q ≪≫
    (MorphismOfTopoiIn.ringInverseImageIdIso.{u + 1, u, u} (J₀ := smallEtaleTopology X)).app Q

set_option backward.defeqAttrib.useBackward true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The lifted counit has the original extension/restriction counit as its
section function. -/
theorem ringExtensionLiftCounitIso_forget (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (ringExtensionLiftCounitIso X Q).hom =
      (EtaleTopos.restriction X).map
        ((ringExtensionTopos X).ringInverseImageForgetIso.hom.app Q) ≫
      (EtaleTopos.extensionRestrictionIso X).hom.app (underlying.{u + 1, u, u} Q) := by
  erw [ringTransport_inverse_forget_hom (ringExtensionTopos X) Q,
    (EtaleTopos.restriction X).map_id, Category.id_comp]
  ext U r
  rfl

/-- Compare the actual ring Kan extension with the ring lift of the specified
Type extension.  Both directions are the dense-site extension of the two fixed
counits; no invertibility assertion is used to select data. -/
def ringExtensionLiftIso (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (ringExtension X).obj Q ≅ (ringExtensionTopos X).ringInverseImage.obj Q :=
  (ringSpaceEquivalence X).fullyFaithfulFunctor.preimageIso
    ((ringSmallEquivalence X).functor.mapIso
      ((ringExtensionRestrictionIso X).app Q ≪≫ (ringExtensionLiftCounitIso X Q).symm))

/-- Restricting the comparison recovers the specified counit comparison. -/
theorem ringExtensionLiftIso_restriction (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (ringRestriction X).map (ringExtensionLiftIso X Q).hom ≫
      (ringExtensionLiftCounitIso X Q).hom =
        (ringExtensionRestrictionIso X).hom.app Q := by
  apply (ringSmallEquivalence X).functor.map_injective
  change (ringSpaceEquivalence X).functor.map (ringExtensionLiftIso X Q).hom ≫
    (ringSmallEquivalence X).functor.map (ringExtensionLiftCounitIso X Q).hom = _
  simp only [ringExtensionLiftIso, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Functor.mapIso_hom, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, CategoryTheory.Functor.map_comp, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, Category.comp_id, CategoryTheory.Functor.map_id]


/-- The ring-extension comparison forgets to the fixed Kan-extension
comparison, with the standard reconstruction comparison made explicit. -/
theorem ringExtensionLiftIso_forget (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) RingCat.{u}) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (ringExtensionLiftIso X Q).hom ≫
      (ringExtensionTopos X).ringInverseImageForgetIso.hom.app Q =
        (EtaleAdditive.ringExtensionForgetIso X).hom.app Q := by
  apply (EtaleTopos.siteEquivalence X).functor.map_injective
  apply (cancel_mono ((EtaleTopos.extensionRestrictionIso X).hom.app
    (underlying.{u + 1, u, u} Q))).mp
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  change (EtaleTopos.restriction X).map
      ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (ringExtensionLiftIso X Q).hom) ≫
    (EtaleTopos.restriction X).map
      ((ringExtensionTopos X).ringInverseImageForgetIso.hom.app Q) ≫
    (EtaleTopos.extensionRestrictionIso X).hom.app (underlying.{u + 1, u, u} Q) =
    (EtaleTopos.restriction X).map
      ((EtaleAdditive.ringExtensionForgetIso X).hom.app Q) ≫
    (EtaleTopos.extensionRestrictionIso X).hom.app (underlying.{u + 1, u, u} Q)
  erw [ringExtensionForgetIso_restriction X Q, ← ringExtensionLiftCounitIso_forget X Q]
  change (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
    ((ringRestriction X).map (ringExtensionLiftIso X Q).hom ≫
      (ringExtensionLiftCounitIso X Q).hom) = _
  exact congrArg
    (fun k ↦ (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map k)
    (ringExtensionLiftIso_restriction X Q)

universe uA vA uB vB w

/-- Forgetting a direct presentation takes its inverse structure map to the
mate for the specified Type-valued adjunction. -/
theorem directPresentation_underlyingMap_mate
    {A : RingedSite.{uA, vA, w}} {B : RingedSite.{uB, vB, w}}
    [A.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [B.siteTopology.HasSheafCompose (forget RingCat.{w})]
    (F : MorphismOfTopoiIn.{uB, uA, vB, vA, w}
      B.siteTopology A.siteTopology)
    (P : Sheaf A.siteTopology RingCat.{w} ⥤ Sheaf B.siteTopology RingCat.{w})
    (e : P ⋙ sheafCompose B.siteTopology (forget RingCat.{w}) ≅
      sheafCompose A.siteTopology (forget RingCat.{w}) ⋙ F.pushforward)
    (m : B.structureSheaf ⟶ P.obj A.structureSheaf)
    (h : RingedSite.ToposHom.Direct.IsRingCompatible F P e m) :
    (RingedSite.ToposHom.ofDirectImage F P e m h).underlyingMap =
      (F.adjunction.homEquiv _ _).symm
        (RingedSite.ToposHom.Direct.underlyingMap F P e m) := by
  dsimp only [RingedSite.ToposHom.underlyingMap, RingedSite.ToposHom.ofDirectImage,
    RingedSite.ToposHom.Direct.inverseStructureMap, RingedSite.ToposHom.Direct.inverseMap]
  have hi : F.ringInverseImageForgetIso.inv.app B.structureSheaf = 𝟙 _ := by
    change F.inverseImage.map (𝟙 _) = 𝟙 _
    exact F.inverseImage.map_id _
  erw [hi, Category.id_comp]
  ext U x
  change (((((F.internalRingAdjunction.homEquiv _ _).symm
    (RingedSite.ToposHom.Direct.internalMap F P e m h)).hom).hom.app U) x) = _
  simp only [MorphismOfTopoiIn.internalRingAdjunction,
    Functor.mapRingOfFiniteProductsAdjunction, Functor.mapRingAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-! A small, reusable form of the uniqueness argument for a transported
adjunction.  Keeping this argument at the level of hom-equivalences is useful
when the right adjoint is identified only through a comparison isomorphism. -/
theorem leftAdjointUniq_transport_hom
    {C D : Type*} [Category* C] [Category* D]
    {Lg Lf : C ⥤ D} {Rg Rf : D ⥤ C}
    (adjg : Lg ⊣ Rg) (adjf : Lf ⊣ Rf) (e : Rf ≅ Rg)
    {x : C} (h : Lg.obj x ⟶ Lf.obj x)
    (hh : adjg.homEquiv x (Lf.obj x) h ≫ e.inv.app (Lf.obj x) = adjf.unit.app x) :
    h = (Adjunction.leftAdjointUniq (adjg.ofNatIsoRight e.symm) adjf).hom.app x := by
  apply (adjg.ofNatIsoRight e.symm).homEquiv x (Lf.obj x) |>.injective
  calc
    _ = adjg.homEquiv x (Lf.obj x) h ≫ e.inv.app (Lf.obj x) :=
      Adjunction.homEquiv_ofNatIsoRight_apply adjg e.symm h
    _ = adjf.unit.app x := hh
    _ = _ := (Adjunction.homEquiv_leftAdjointUniq_hom_app
      (adjg.ofNatIsoRight e.symm) adjf x).symm

section RingLiftComparison

universe u₀ v₀ u₁ v₁ wr
variable {C₀ : Type u₀} [Category.{v₀} C₀]
  {C₁ : Type u₁} [Category.{v₁} C₁]
  {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
  [J₀.HasSheafCompose (forget RingCat.{wr})]
  [J₁.HasSheafCompose (forget RingCat.{wr})]

open CategoryTheory.Sheaf.InternalRing

/-- The ring-valued left-adjoint comparison induced by a fixed direct-image
comparison.  This is the canonical `Adjunction.leftAdjointUniq` datum. -/
noncomputable def ringAdjunctionLeftAdjointUniq
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) :
    g.ringInverseImage ⟶ f.ringInverseImage :=
  (Adjunction.leftAdjointUniq
    (g.ringAdjunction.ofNatIsoRight
      (MorphismOfTopoiIn.ringDirectImageNatIso e).symm)
    f.ringAdjunction).hom

/-- The Type-valued left-adjoint comparison associated to the same fixed
direct-image comparison. -/
noncomputable def typeAdjunctionLeftAdjointUniq
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) :
    g.inverseImage ⟶ f.inverseImage :=
  (Adjunction.leftAdjointUniq (g.adjunction.ofNatIsoRight e.symm)
    f.adjunction).hom

noncomputable def ringAdjunctionLeftAdjointUniqApp
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (R : Sheaf J₀ RingCat.{wr}) :
    g.ringInverseImage.obj R ⟶ f.ringInverseImage.obj R :=
  (ringAdjunctionLeftAdjointUniq f g e).app R

noncomputable def typeAdjunctionLeftAdjointUniqApp
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (R : Sheaf J₀ (Type wr)) :
    g.inverseImage.obj R ⟶ f.inverseImage.obj R :=
  (typeAdjunctionLeftAdjointUniq f g e).app R

private theorem ringInverseImageForgetIso_hom_id
    (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (R : Sheaf J₀ RingCat.{wr}) :
    f.ringInverseImageForgetIso.hom.app R = 𝟙 _ := by
  change f.inverseImage.map (𝟙 _) = 𝟙 _
  exact f.inverseImage.map_id _

private theorem ringInverseImageForgetIso_inv_id
    (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (R : Sheaf J₀ RingCat.{wr}) :
    f.ringInverseImageForgetIso.inv.app R = 𝟙 _ := by
  change f.inverseImage.map (𝟙 _) = 𝟙 _
  exact f.inverseImage.map_id _

private theorem ringDirectImageForgetIso_hom_id
    (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (Q : Sheaf J₁ RingCat.{wr}) :
    f.ringDirectImageForgetIso.hom.app Q = 𝟙 _ := by
  change f.pushforward.map (𝟙 _) = 𝟙 _
  exact f.pushforward.map_id _

private theorem ringDirectImageNatIso_inv_forget
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (Q : Sheaf J₁ RingCat.{wr}) :
    (sheafCompose J₀ (forget RingCat.{wr})).map
        ((MorphismOfTopoiIn.ringDirectImageNatIso e).inv.app Q) =
      e.inv.app ((sheafCompose J₁ (forget RingCat.{wr})).obj Q) := by
  ext U x
  rfl

private theorem ringAdjunction_leftAdjointUniq_mate
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (R : Sheaf J₀ RingCat.{wr}) :
    g.ringAdjunction.homEquiv R (f.ringInverseImage.obj R)
        (ringAdjunctionLeftAdjointUniqApp f g e R) ≫
      (MorphismOfTopoiIn.ringDirectImageNatIso e).inv.app
        (f.ringInverseImage.obj R) =
      f.ringAdjunction.unit.app R := by
  have hm := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (g.ringAdjunction.ofNatIsoRight
      (MorphismOfTopoiIn.ringDirectImageNatIso e).symm)
    f.ringAdjunction R
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at hm
  change
    g.ringAdjunction.homEquiv R (f.ringInverseImage.obj R)
          ((ringAdjunctionLeftAdjointUniq f g e).app R) ≫
        (MorphismOfTopoiIn.ringDirectImageNatIso e).inv.app
          (f.ringInverseImage.obj R) = _
  exact hm

/-- A ring-valued mate, with the reconstruction identities removed.  The
map is a parameter here so that using the interface never unfolds a comparison. -/
private theorem ringAdjunction_homEquiv_forget_map
    (g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (R : Sheaf J₀ RingCat.{wr}) (Q : Sheaf J₁ RingCat.{wr})
    (h : g.ringInverseImage.obj R ⟶ Q) :
    (sheafCompose J₀ (forget RingCat.{wr})).map
        (g.ringAdjunction.homEquiv R Q h) =
      g.adjunction.homEquiv
        ((sheafCompose J₀ (forget RingCat.{wr})).obj R)
        ((sheafCompose J₁ (forget RingCat.{wr})).obj Q)
        ((sheafCompose J₁ (forget RingCat.{wr})).map h) := by
  have hh := g.ringAdjunction_homEquiv_forget R Q h
  erw [ringDirectImageForgetIso_hom_id, ringInverseImageForgetIso_inv_id,
    Category.comp_id, Category.id_comp] at hh
  exact hh

/-- Forget the ring-valued mate equation before interpreting either side as
an equation for the Type-valued adjunction. -/
private theorem ringAdjunction_leftAdjointUniq_forgotten_mate
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (R : Sheaf J₀ RingCat.{wr}) :
    (sheafCompose J₀ (forget RingCat.{wr})).map
        (g.ringAdjunction.homEquiv R (f.ringInverseImage.obj R)
          (ringAdjunctionLeftAdjointUniqApp f g e R)) ≫
      e.inv.app ((sheafCompose J₁ (forget RingCat.{wr})).obj
        (f.ringInverseImage.obj R)) =
      f.adjunction.unit.app ((sheafCompose J₀ (forget RingCat.{wr})).obj R) := by
  have hm := congrArg
    (fun k ↦ (sheafCompose J₀ (forget RingCat.{wr})).map k)
    (ringAdjunction_leftAdjointUniq_mate f g e R)
  rw [Functor.map_comp, ringDirectImageNatIso_inv_forget,
    MorphismOfTopoiIn.ringAdjunction_unit_forget] at hm
  exact hm

/-- The underlying ring comparison satisfies the Type-valued mate equation. -/
private theorem ringAdjunction_leftAdjointUniq_type_mate
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (R : Sheaf J₀ RingCat.{wr}) :
    g.adjunction.homEquiv
        ((sheafCompose J₀ (forget RingCat.{wr})).obj R)
        (f.inverseImage.obj ((sheafCompose J₀ (forget RingCat.{wr})).obj R))
        ((sheafCompose J₁ (forget RingCat.{wr})).map
          (ringAdjunctionLeftAdjointUniqApp f g e R)) ≫
      e.inv.app (f.inverseImage.obj
        ((sheafCompose J₀ (forget RingCat.{wr})).obj R)) =
      f.adjunction.unit.app ((sheafCompose J₀ (forget RingCat.{wr})).obj R) := by
  have hm := ringAdjunction_leftAdjointUniq_forgotten_mate f g e R
  rw [ringAdjunction_homEquiv_forget_map] at hm
  exact hm

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency true in
private theorem ringAdjunction_leftAdjointUniq_forget_proof
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (R : Sheaf J₀ RingCat.{wr}) :
    (sheafCompose J₁ (forget RingCat.{wr})).map
        (ringAdjunctionLeftAdjointUniqApp f g e R) ≫
      f.ringInverseImageForgetIso.hom.app R =
      typeAdjunctionLeftAdjointUniqApp f g e
        ((sheafCompose J₀ (forget RingCat.{wr})).obj R) := by
  erw [ringInverseImageForgetIso_hom_id, Category.comp_id]
  exact leftAdjointUniq_transport_hom g.adjunction f.adjunction e
    ((sheafCompose J₁ (forget RingCat.{wr})).map
      (ringAdjunctionLeftAdjointUniqApp f g e R))
    (ringAdjunction_leftAdjointUniq_type_mate f g e R)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency true in
/-- Forgetting the canonical ring-valued comparison gives the canonical
Type-valued comparison for the same direct-image isomorphism. -/
theorem ringAdjunction_leftAdjointUniq_forget
    (f g : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, wr} J₀ J₁)
    (e : f.pushforward ≅ g.pushforward) (R : Sheaf J₀ RingCat.{wr}) :
    (sheafCompose J₁ (forget RingCat.{wr})).map
        (ringAdjunctionLeftAdjointUniqApp f g e R) ≫
      f.ringInverseImageForgetIso.hom.app R =
      typeAdjunctionLeftAdjointUniqApp f g e
        ((sheafCompose J₀ (forget RingCat.{wr})).obj R) := by
  exact ringAdjunction_leftAdjointUniq_forget_proof f g e R

end RingLiftComparison

set_option maxHeartbeats 800000 in
/-- The direct-image structure map of the specified ringed topos recovers
its original geometric section map. -/
theorem ringedHom_underlyingDirectImageMap {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (ringedHom f).underlyingDirectImageMap = structureUnderlying f := by
  have he : (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).map
      (structureMap f) =
      structureUnderlying f ≫ (forgetIso f).inv.app (structureSheaf X) := by
    ext U x
    rfl
  have hd : RingedSite.ToposHom.Direct.underlyingMap
      (X := ringedSite X) (Y := ringedSite Y) (topos f) (ringPushforward f) (forgetIso f) (structureMap f) =
      structureUnderlying f := by
    dsimp only [RingedSite.ToposHom.Direct.underlyingMap]
    erw [he]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hm := directPresentation_underlyingMap_mate
    (A := ringedSite X) (B := ringedSite Y) (topos f)
    (ringPushforward f) (forgetIso f) (structureMap f) (structureMap_isRingCompatible f)
  rw [hd] at hm
  exact (RingedSite.ToposHom.underlyingDirectImageMap_eq_adjunct (ringedHom f)).trans
    ((congrArg ((topos f).adjunction.homEquiv _ _) hm).trans
      (Equiv.apply_symm_apply _ _))

end AlgebraicGeometry.AlgebraicSpace.EtaleRingedTopos
