module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Associated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage.Sections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.UniverseComparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections.Sheaf
public import ReasLib.CategoryTheory.Functor.SectionsTerminal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute

/-! # Represented modules on scheme charts -/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory CategoryTheory.Limits Opposite TypeCat TopCat AlgebraicGeometry
open TopologicalSpace
open scoped TensorProduct ChangeOfRings
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An étale morphism of schemes over `S` remains étale after viewing it as a morphism of
algebraic spaces via `ofOverMap`. -/
instance etale_ofOverMap_of_etale {S : Scheme.{u}} {U V : Over S} (h : U ⟶ V)
    [AlgebraicGeometry.Etale h.left] : Etale (ofOverMap h) := by
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderComposition := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderBaseChange :=
    ⟨fun square etaleMap ↦ MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      (square.map (Over.forget S)) etaleMap⟩
  have hh : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (yoneda.map h) := MorphismProperty.relative_map (F := yoneda)
        (inferInstance : AlgebraicGeometry.Etale h.left)
  exact ⟨fun φ hφ ↦
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf.comp_mem _ _ hφ hh⟩

/-- The scheme over `S` underlying an object of the small étale site of `U`. -/
def schemeEtaleOverObj {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) : Over S :=
  Over.mk (W.hom ≫ U.hom)

/-- The structure morphism of `schemeEtaleOverObj U W` is `W.hom ≫ U.hom`. -/
theorem schemeEtaleOverObj_hom {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    (schemeEtaleOverObj U W).hom = W.hom ≫ U.hom :=
  rfl

/-- The morphism `ofOver (schemeEtaleOverObj U W) ⟶ ofOver U` induced by `W.hom`. -/
def schemeEtaleOverHom {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    schemeEtaleOverObj U W ⟶ U :=
  Over.homMk W.hom rfl

/-- The underlying scheme morphism of `schemeEtaleOverHom U W` is `W.hom`. -/
theorem schemeEtaleOverHom_left {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    (schemeEtaleOverHom U W).left = W.hom :=
  rfl

/-- The structure morphism of `schemeEtaleOverHom U W` is étale as a morphism of schemes. -/
instance etale_schemeEtaleOverHom_left {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    AlgebraicGeometry.Etale (schemeEtaleOverHom U W).left :=
  W.prop

/-- The algebraic-space morphism `ofOverMap (schemeEtaleOverHom U W)` is étale. -/
instance etale_ofOverMap_schemeEtaleOverHom {S : Scheme.{u}} (U : Over S)
    (W : U.left.Etale) : Etale (ofOverMap (schemeEtaleOverHom U W)) :=
  etale_ofOverMap_of_etale (schemeEtaleOverHom U W)

/-- The object of the small étale site of `ofOver U` associated to a scheme étale over `U`. -/
def schemeEtaleToSmallEtaleObj {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    smallEtaleSite (ofOver U) :=
  smallEtaleSite.mk (ofOverMap (schemeEtaleOverHom U W))

/-- On objects, `schemeEtaleToSmallEtaleObj U W` is `smallEtaleSite.mk` of `ofOverMap` of
`schemeEtaleOverHom U W`. -/
theorem schemeEtaleToSmallEtaleObj_eq {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    schemeEtaleToSmallEtaleObj U W =
      smallEtaleSite.mk (ofOverMap (schemeEtaleOverHom U W)) :=
  rfl

/-- The morphism in `Over S` induced by a morphism of schemes étale over `U`. -/
def schemeEtaleOverMap {S : Scheme.{u}} (U : Over S) {W W' : U.left.Etale} (f : W ⟶ W') :
    schemeEtaleOverObj U W ⟶ schemeEtaleOverObj U W' :=
  Over.homMk f.left (by
    change f.left ≫ (W'.hom ≫ U.hom) = W.hom ≫ U.hom
    rw [← Category.assoc]
    exact congrArg (fun g ↦ g ≫ U.hom) f.w)

/-- The underlying scheme morphism of `schemeEtaleOverMap U f` is `f.left`. -/
theorem schemeEtaleOverMap_left {S : Scheme.{u}} (U : Over S) {W W' : U.left.Etale}
    (f : W ⟶ W') : (schemeEtaleOverMap U f).left = f.left :=
  rfl

/-- The functor from the small étale site of a scheme `U` over `S` to the small étale site of
the associated algebraic space `ofOver U`. -/
def schemeEtaleToSmallEtale {S : Scheme.{u}} (U : Over S) :
    U.left.Etale ⥤ smallEtaleSite (ofOver U) where
  obj := schemeEtaleToSmallEtaleObj U
  map {W W'} f :=
    MorphismProperty.CostructuredArrow.homMk (schemeEtaleOverMap U f) trivial (by
      change yoneda.map (schemeEtaleOverMap U f) ≫
        yoneda.map (schemeEtaleOverHom U W') = yoneda.map (schemeEtaleOverHom U W)
      rw [← yoneda.map_comp]
      congr 1
      apply Over.OverMorphism.ext
      exact f.w)
  map_id _ := by apply MorphismProperty.CostructuredArrow.Hom.ext; rfl
  map_comp _ _ := by apply MorphismProperty.CostructuredArrow.Hom.ext; rfl

/-- The object map of `schemeEtaleToSmallEtale` is `schemeEtaleToSmallEtaleObj`. -/
@[simp]
theorem schemeEtaleToSmallEtale_obj {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    (schemeEtaleToSmallEtale U).obj W = schemeEtaleToSmallEtaleObj U W :=
  rfl

namespace SchemeEtaleModules

variable {S : Scheme.{u}} (U : Over S)

/-- The structure map of a represented étale chart, recovered by Yoneda. -/
def chartHom (A : smallEtaleSite (ofOver U)) : A.left ⟶ U :=
  ofOverPreimage A.hom

/-- Recovered chart maps are étale, and recovered triangles commute. -/
private theorem siteInverse_laws :
    (∀ A : smallEtaleSite (ofOver U), AlgebraicGeometry.Etale (chartHom U A).left) ∧
      (∀ {A B : smallEtaleSite (ofOver U)} (a : A ⟶ B),
        a.left.left ≫ (chartHom U B).left = (chartHom U A).left) := by
  have recover (A : smallEtaleSite (ofOver U)) : ofOverMap (chartHom U A) = A.hom :=
    Yoneda.fullyFaithful.map_preimage A.hom
  constructor
  · intro A
    apply (etale_ofOverMap_iff (chartHom U A)).mp
    rw [recover]
    exact A.prop
  · intro A B a
    have w : a.left ≫ chartHom U B = chartHom U A := by
      apply Yoneda.fullyFaithful.map_injective
      rw [Functor.map_comp]
      change ofOverMap a.left ≫ ofOverMap (chartHom U B) = ofOverMap (chartHom U A)
      rw [recover, recover]
      exact a.w
    exact congrArg (fun f ↦ f.left) w

/-- The scheme étale chart recovered from a chart over the represented algebraic space. -/
def siteInverseObj (A : smallEtaleSite (ofOver U)) : U.left.Etale :=
  MorphismProperty.Over.mk ⊤ (chartHom U A).left ((siteInverse_laws U).1 A)

/-- The inverse site comparison retains the actual underlying scheme maps. -/
def siteInverse : smallEtaleSite (ofOver U) ⥤ U.left.Etale where
  obj := siteInverseObj U
  map a := MorphismProperty.Over.homMk a.left.left ((siteInverse_laws U).2 a)
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

/-- The recovered chart and the original chart are isomorphic over the base
by the identity of their underlying scheme. -/
private def chartOverIso (A : smallEtaleSite (ofOver U)) :
    ((schemeEtaleToSmallEtale U).obj ((siteInverse U).obj A)).left ≅ A.left :=
  Over.isoMk (Iso.refl A.left.left)
    ((Category.id_comp A.left.hom).trans (chartHom U A).w.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The recovered chart maps give identity-on-scheme comparisons in both directions. -/
theorem siteEquivalence_laws :
    (∀ W : U.left.Etale,
      𝟙 W.left ≫ ((siteInverse U).obj ((schemeEtaleToSmallEtale U).obj W)).hom = W.hom) ∧
      (∀ A : smallEtaleSite (ofOver U),
        (ofOverFunctor S).map (chartOverIso U A).hom ≫ A.hom =
          ((schemeEtaleToSmallEtale U).obj ((siteInverse U).obj A)).hom) := by
  constructor
  · intro W
    change 𝟙 W.left ≫ (ofOverPreimage (ofOverMap (schemeEtaleOverHom U W))).left = W.hom
    rw [show ofOverPreimage (ofOverMap (schemeEtaleOverHom U W)) =
      schemeEtaleOverHom U W from Yoneda.fullyFaithful.preimage_map _]
    exact Category.id_comp _
  · intro A
    change ofOverMap (chartOverIso U A).hom ≫ A.hom =
      ofOverMap (schemeEtaleOverHom U ((siteInverse U).obj A))
    rw [← show ofOverMap (chartHom U A) = A.hom from
      Yoneda.fullyFaithful.map_preimage A.hom]
    change yoneda.map (chartOverIso U A).hom ≫ yoneda.map (chartHom U A) =
      yoneda.map (schemeEtaleOverHom U ((siteInverse U).obj A))
    rw [← yoneda.map_comp]
    congr 1

/-- The unit chart isomorphism is the identity on the underlying scheme. -/
private def siteUnit (W : U.left.Etale) :
    W ≅ (siteInverse U).obj ((schemeEtaleToSmallEtale U).obj W) :=
  MorphismProperty.Over.isoMk (Iso.refl _) ((siteEquivalence_laws U).1 W)

/-- The recovered chart isomorphism retains the identity on its underlying scheme. -/
private def siteCounit (A : smallEtaleSite (ofOver U)) :
    (schemeEtaleToSmallEtale U).obj ((siteInverse U).obj A) ≅ A :=
  MorphismProperty.CostructuredArrow.isoMk
    (chartOverIso U A) trivial trivial ((siteEquivalence_laws U).2 A)

/-- The small étale chart site of a represented scheme is equivalent to the
usual scheme small étale site, through recovery of the chart maps by Yoneda. -/
def siteEquivalence : U.left.Etale ≌ smallEtaleSite (ofOver U) where
  functor := schemeEtaleToSmallEtale U
  inverse := siteInverse U
  unitIso := NatIso.ofComponents (siteUnit U)
    (fun a ↦ MorphismProperty.Over.Hom.ext
      ((Category.comp_id a.left).trans (Category.id_comp a.left).symm))
  counitIso := NatIso.ofComponents (siteCounit U)
    (fun a ↦ MorphismProperty.CostructuredArrow.Hom.ext (Over.OverMorphism.ext
      ((Category.comp_id a.left.left).trans (Category.id_comp a.left.left).symm)))
  functor_unitIso_comp _ := MorphismProperty.CostructuredArrow.Hom.ext
    (Over.OverMorphism.ext (Category.id_comp _))

end SchemeEtaleModules

/-- The comparison from schemes étale over `U` to the small étale site of `ofOver U` is a
morphism of sites. -/
instance schemeEtaleToSmallEtale_isMorphismOfSites {S : Scheme.{u}} (U : Over S) :
    IsMorphismOfSites U.left.smallEtaleTopology (smallEtaleTopology (ofOver U))
      (schemeEtaleToSmallEtale U) := by
  let E := SchemeEtaleModules.siteEquivalence U
  letI : (schemeEtaleToSmallEtale U).IsEquivalence := E.isEquivalence_functor
  have covers : CoverPreserving U.left.smallEtaleTopology
      (smallEtaleTopology (ofOver U)) (schemeEtaleToSmallEtale U) := by
    constructor
    intro X R hR
    apply smallEtaleTopology.mem_of_pointwise
    intro x
    rw [Scheme.smallEtaleTopology,
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology U.left le_rfl] at hR
    obtain ⟨Y, f, y, hf, he, hy⟩ :=
      (Scheme.mem_toGrothendieck_smallPretopology _ _).1 hR x
    exact ⟨(schemeEtaleToSmallEtale U).obj Y, (schemeEtaleToSmallEtale U).map f,
      he, Sieve.image_mem_functorPushforward _ R hf, y, hy⟩
  letI : (schemeEtaleToSmallEtale U).IsContinuous U.left.smallEtaleTopology
      (smallEtaleTopology (ofOver U)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _) covers
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback :=
            Functor.sheafPullbackConstruction.preservesFiniteLimits
              (schemeEtaleToSmallEtale U) (Type (u + 1)) _ _ }

namespace SchemeEtaleModules

variable {S : Scheme.{u}} (U : Over S)

/-- Recovered charts preserve the small étale topologies. -/
private theorem fromScheme_laws :
    IsMorphismOfSites (smallEtaleTopology (ofOver U)) U.left.smallEtaleTopology
      (siteInverse U) := by
  let F := siteInverse U
  letI : F.IsEquivalence := (siteEquivalence U).symm.isEquivalence_functor
  have hle : smallEtaleTopology (ofOver U) ≤
      F.restrictedTopology U.left.smallEtaleTopology := by
    apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro X R hR
    apply Functor.mem_restrictedTopology_iff.mpr
    rw [Scheme.smallEtaleTopology,
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology U.left le_rfl]
    apply (Scheme.mem_toGrothendieck_smallPretopology _ _).2
    intro x
    obtain ⟨Y, f, hf, y, hy⟩ := smallEtalePrecoverage.point_covered hR x
    exact ⟨F.obj Y, F.map f, y,
      Sieve.image_mem_functorPushforward F _ (Sieve.le_generate R _ _ hf),
      smallEtalePrecoverage.etale_of_mem hR hf, hy⟩
  have covers : CoverPreserving (smallEtaleTopology (ofOver U))
      U.left.smallEtaleTopology F :=
    ⟨fun hR ↦ (F.coverPreserving_restrictedTopology _).cover_preserve (hle _ hR)⟩
  letI : F.IsContinuous (smallEtaleTopology (ofOver U)) U.left.smallEtaleTopology :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ F) covers
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback :=
            Functor.sheafPullbackConstruction.preservesFiniteLimits F (Type (u + 1)) _ _ }

/-- The recovered-chart functor is the coherent inverse morphism of small étale sites. -/
instance siteInverse_isMorphismOfSites :
    IsMorphismOfSites (smallEtaleTopology (ofOver U)) U.left.smallEtaleTopology
      (siteInverse U) := fromScheme_laws U

end SchemeEtaleModules


/-- Realization of `schemeEtaleToSmallEtale` as schemes recovers the source-scheme functor of
the small étale site of `U`. -/
def schemeEtaleToSmallEtale_schemeProjection {S : Scheme.{u}} (U : Over S) :
    schemeEtaleToSmallEtale U ⋙ smallEtaleToScheme (ofOver U) ⟶
      Scheme.smallEtaleToScheme U.left where
  app W := 𝟙 _
  naturality _ _ _ := by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp only [Category.comp_id, Category.id_comp]
    rfl

/-- Components of `schemeEtaleToSmallEtale_schemeProjection` are identity morphisms. -/
theorem schemeEtaleToSmallEtale_schemeProjection_app {S : Scheme.{u}} (U : Over S)
    (W : U.left.Etale) :
    (schemeEtaleToSmallEtale_schemeProjection U).app W = 𝟙 _ :=
  rfl

/-- The ringed-site morphism from the small étale ringed site of `ofOver U` to the small étale
ringed site of the underlying scheme of `U`. -/
def schemeEtaleRingedHom {S : Scheme.{u}} (U : Over S) :
    RingedSite.Hom (ringedSite (ofOver U)) (Scheme.Etale.Small.ringedSite U.left) :=
  Scheme.Site.ringedHom U.left.smallEtaleTopology (smallEtaleTopology (ofOver U))
    (Scheme.smallEtaleToScheme U.left) (smallEtaleToScheme (ofOver U))
    (schemeEtaleToSmallEtale U) (schemeEtaleToSmallEtale_schemeProjection U)
    (Scheme.Etale.Small.structurePresheaf_isSheaf U.left)
    (structurePresheaf_isSheaf (ofOver U))

/-- The base of `schemeEtaleRingedHom U` is `schemeEtaleToSmallEtale U`. -/
theorem schemeEtaleRingedHom_base {S : Scheme.{u}} (U : Over S) :
    (schemeEtaleRingedHom U).base = schemeEtaleToSmallEtale U :=
  rfl

/-- The open-subscheme inclusion preserves covers and is an equivalence of
underlying categories. The certificate uses the actual open-range isomorphisms. -/
private theorem openSubscheme_siteCertificate (S : Scheme.{u}) :
    IsMorphismOfSites (Opens.grothendieckTopology (S : TopCat))
      S.smallZariskiTopology (Scheme.smallZariskiOpenFunctor S) := by
  let F := Scheme.smallZariskiOpenFunctor S
  have thin {A B : S.smallZariskiSite} (f g : A ⟶ B) : f = g := by
    apply MorphismProperty.Over.Hom.ext
    letI : AlgebraicGeometry.IsOpenImmersion B.hom := B.prop
    apply (cancel_mono B.hom).mp
    exact f.w.trans g.w.symm
  let counit (W : S.smallZariskiSite) :
      (Scheme.smallZariskiRangeFunctor S ⋙ F).obj W ≅ W :=
    MorphismProperty.Over.isoMk
      (@Scheme.Hom.isoOpensRange W.left S W.hom W.prop).symm
      (@Scheme.Hom.isoOpensRange_inv_comp W.left S W.hom W.prop)
  letI : F.IsEquivalence := Functor.IsEquivalence.mk'
    (Scheme.smallZariskiRangeFunctor S) (Scheme.smallZariskiOpenUnitIso S)
    (NatIso.ofComponents counit (fun _ ↦ thin _ _))
  have covers : CoverPreserving (Opens.grothendieckTopology (S : TopCat))
      S.smallZariskiTopology F := by
    constructor
    intro U R hR
    change R.functorPushforward F ∈ S.smallGrothendieckTopology
      (P := @AlgebraicGeometry.IsOpenImmersion) (F.obj U)
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology S le_rfl]
    apply (Scheme.mem_toGrothendieck_smallPretopology _ _).2
    intro x
    obtain ⟨V, i, hi, hx⟩ := hR x.val x.property
    refine ⟨F.obj V, F.map i, ⟨x.val, hx⟩,
      Sieve.image_mem_functorPushforward F R hi, ?_, ?_⟩
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.homOfLE i.le))
    · apply Subtype.ext
      exact Scheme.homOfLE_apply i.le _
  letI : F.IsContinuous (Opens.grothendieckTopology (S : TopCat))
      S.smallZariskiTopology :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ F) covers
  exact { toIsContinuous := inferInstance
          preservesFiniteLimits_sheafPullback :=
            Functor.sheafPullbackConstruction.preservesFiniteLimits F (Type (u + 1)) _ _ }

/-- The composite inclusion of open immersions among étale morphisms is a morphism of sites. -/
instance smallZariskiOpenToSmallEtale_isMorphismOfSites (S : Scheme.{u}) :
    IsMorphismOfSites (Opens.grothendieckTopology (S : TopCat)) S.smallEtaleTopology
      (Scheme.smallZariskiOpenFunctor S ⋙
        Scheme.SiteRestriction.smallZariskiToSmallEtale S) := by
  letI := openSubscheme_siteCertificate S
  exact IsMorphismOfSites.comp S.smallZariskiTopology
    (Scheme.smallZariskiOpenFunctor S) (Scheme.SiteRestriction.smallZariskiToSmallEtale S)

/-- Global sections of open subschemes of `S` form a sheaf on the usual open-cover topology. -/
theorem opensStructurePresheaf_isSheaf (S : Scheme.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (S : TopCat))
      (Scheme.Site.structurePresheaf (S.restrictFunctor ⋙ Over.forget S)) := by
  exact (Presheaf.isSheaf_of_iso_iff
    (Functor.isoWhiskerRight (@Scheme.restrictFunctorΓ S) (forget₂ CommRingCat RingCat))).mpr
      S.ringCatSheaf.property

/-- Realization of open immersions as étale schemes recovers the open-subscheme functor. -/
def smallZariskiOpenToSmallEtale_schemeProjection (S : Scheme.{u}) :
    (Scheme.smallZariskiOpenFunctor S ⋙
        Scheme.SiteRestriction.smallZariskiToSmallEtale S) ⋙
      Scheme.smallEtaleToScheme S ⟶
        S.restrictFunctor ⋙ Over.forget S where
  app U := 𝟙 _
  naturality _ _ _ := by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp only [Category.comp_id, Category.id_comp]
    rfl

/-- Components of `smallZariskiOpenToSmallEtale_schemeProjection` are identity morphisms. -/
theorem smallZariskiOpenToSmallEtale_schemeProjection_app (S : Scheme.{u}) (U : S.Opens) :
    (smallZariskiOpenToSmallEtale_schemeProjection S).app U = 𝟙 _ :=
  rfl

/-- The ringed-site morphism from the small étale ringed site of a scheme to the ringed site of
open subschemes with values `Γ(U, 𝒪_U)`. -/
def smallEtaleToOpensRingedHom (S : Scheme.{u}) :
    RingedSite.Hom (Scheme.Etale.Small.ringedSite S)
      (RingedSite.ofRingSheaf (Opens.grothendieckTopology (S : TopCat))
        ⟨Scheme.Site.structurePresheaf (S.restrictFunctor ⋙ Over.forget S),
          opensStructurePresheaf_isSheaf S⟩) :=
  Scheme.Site.ringedHom (Opens.grothendieckTopology (S : TopCat)) S.smallEtaleTopology
    (S.restrictFunctor ⋙ Over.forget S) (Scheme.smallEtaleToScheme S)
    (Scheme.smallZariskiOpenFunctor S ⋙ Scheme.SiteRestriction.smallZariskiToSmallEtale S)
    (smallZariskiOpenToSmallEtale_schemeProjection S)
    (opensStructurePresheaf_isSheaf S)
    (Scheme.Etale.Small.structurePresheaf_isSheaf S)

/-- The base of `smallEtaleToOpensRingedHom S` is the composite of the open-immersion functor
with the small Zariski-to-étale comparison. -/
theorem smallEtaleToOpensRingedHom_base (S : Scheme.{u}) :
    (smallEtaleToOpensRingedHom S).base =
      Scheme.smallZariskiOpenFunctor S ⋙
        Scheme.SiteRestriction.smallZariskiToSmallEtale S :=
  rfl

/-- Restriction of scalars along the inverse of `Scheme.restrictFunctorΓ`, as a morphism of
ring sheaves. -/
def opensStructureToRingCatSheaf (S : Scheme.{u}) :
    S.ringCatSheaf ⟶
      ⟨Scheme.Site.structurePresheaf (S.restrictFunctor ⋙ Over.forget S),
        opensStructurePresheaf_isSheaf S⟩ :=
  ⟨Functor.whiskerRight (@Scheme.restrictFunctorΓ S).inv (forget₂ CommRingCat RingCat)⟩

/-- The underlying presheaf map of `opensStructureToRingCatSheaf` is whiskering of
`Scheme.restrictFunctorΓ.inv` with the forgetful functor to `RingCat`. -/
theorem opensStructureToRingCatSheaf_hom (S : Scheme.{u}) :
    (opensStructureToRingCatSheaf S).hom =
      Functor.whiskerRight (@Scheme.restrictFunctorΓ S).inv (forget₂ CommRingCat RingCat) :=
  rfl

/-- Transport of module sheaves from the open-subscheme global-sections presentation to
`Scheme.Modules`. -/
def opensToSchemeModules (S : Scheme.{u}) :
    RingedSite.ModuleCat.{u}
      (RingedSite.ofRingSheaf (Opens.grothendieckTopology (S : TopCat))
        ⟨Scheme.Site.structurePresheaf (S.restrictFunctor ⋙ Over.forget S),
          opensStructurePresheaf_isSheaf S⟩) ⥤
      S.Modules :=
  SheafOfModules.restrictScalars (opensStructureToRingCatSheaf S)

/-- `opensToSchemeModules` is restriction of scalars along `opensStructureToRingCatSheaf`. -/
theorem opensToSchemeModules_eq (S : Scheme.{u}) :
    opensToSchemeModules S =
      SheafOfModules.restrictScalars (opensStructureToRingCatSheaf S) :=
  rfl

namespace Modules

/-- Direct image from the etale module site of a representable algebraic space to
the Zariski module site of its underlying scheme. -/
noncomputable def toScheme {S : Scheme.{u}} (U : Over S) :
    (ofOver U).Modules ⥤ U.left.Modules :=
  (schemeEtaleRingedHom U).modulePushforward.{u} ⋙
    (smallEtaleToOpensRingedHom U.left).modulePushforward.{u} ⋙
      opensToSchemeModules U.left

/-- View an open-chart section as a section of the actual scheme restriction.
Restriction of scalars changes no additive section carrier; this function is the identity. -/
def toSchemeChartSection {S : Scheme.{u}} (U : Over S) (F : (ofOver U).Modules)
    (W : U.left.Opensᵒᵖ)
    (s : F.val.obj (op ((schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W.unop)))) :
    ((toScheme U).obj F).val.obj W := s

/-- The scheme map of a chart over a represented algebraic space, recovered by Yoneda. -/
def representedChartHom {S : Scheme.{u}} (U : Over S)
    (V : smallEtaleSite (ofOver U)) : V.left.left ⟶ U.left :=
  (yonedaEquiv V.hom : V.left ⟶ U).left

/-- Recovered chart maps commute with the actual chart arrows. -/
theorem representedChartHom_naturality {S : Scheme.{u}} (U : Over S)
    {V W : smallEtaleSite (ofOver U)} (i : V ⟶ W) :
    i.left.left ≫ representedChartHom U W = representedChartHom U V := by
  have h : i.left ≫ (yonedaEquiv W.hom : W.left ⟶ U) =
      (yonedaEquiv V.hom : V.left ⟶ U) :=
    (yonedaEquiv_naturality W.hom i.left).trans (congrArg yonedaEquiv i.w)
  exact congrArg (fun a : V.left ⟶ U ↦ a.left) h

/-- Recover the actual schemes over `U` from the charts of its represented algebraic space. -/
def representedChartToOver {S : Scheme.{u}} (U : Over S) :
    smallEtaleSite (ofOver U) ⥤ Over U.left where
  obj V := Over.mk (representedChartHom U V)
  map i := Over.homMk i.left.left (representedChartHom_naturality U i)
  map_id _ := by apply Over.OverMorphism.ext; rfl
  map_comp _ _ := by apply Over.OverMorphism.ext; rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Recovered charts restrict étale sheaves on schemes over `U` to the space site. -/
theorem representedChartToOver_isContinuous {S : Scheme.{u}} (U : Over S) :
    (representedChartToOver U).IsContinuous
      (smallEtaleTopology (ofOver U)) (Scheme.etaleTopology.over U.left) := by
  let F := representedChartToOver U
  let J := (Scheme.precoverage (@AlgebraicGeometry.Etale)).comap
    (smallEtaleToScheme (ofOver U))
  have arrowEtale {Z Y : smallEtaleSite (ofOver U)} {R : Presieve Z}
      (hR : R ∈ J Z) {g : Y ⟶ Z} (hg : R g) : AlgebraicGeometry.Etale g.left.left :=
    hR.2 (Presieve.map_map hg)
  letI : J.HasPullbacks := ⟨fun f hR ↦ ⟨fun {T g} hg ↦ by
    letI := arrowEtale hR hg
    have : HasPullback f g := ⟨⟨smallEtaleSite.pullbackConeOfEtale f g,
      smallEtaleSite.pullbackConeOfEtaleIsLimit f g⟩⟩
    exact hasPullback_symmetry f g⟩⟩
  letI : J.IsStableUnderBaseChange := by
    constructor
    intro ι W familyObjects family hR Y baseMap PB p₁ p₂ squares
    change (Presieve.ofArrows _ p₁).map (smallEtaleToScheme (ofOver U)) ∈
      Scheme.precoverage (@AlgebraicGeometry.Etale) _
    rw [Presieve.map_ofArrows]
    apply Precoverage.mem_coverings_of_isPullback
      (fun i ↦ (smallEtaleToScheme (ofOver U)).map (family i))
      (by simpa only [J, Precoverage.mem_comap_iff, Presieve.map_ofArrows] using hR)
      ((smallEtaleToScheme (ofOver U)).map baseMap)
      (fun i ↦ (smallEtaleToScheme (ofOver U)).map (p₁ i))
      (fun i ↦ (smallEtaleToScheme (ofOver U)).map (p₂ i))
    intro i
    letI := arrowEtale hR (Presieve.ofArrows.mk i)
    letI := smallEtaleSite.preservesPullback_toScheme_of_etale baseMap (family i)
    exact (squares i).map (smallEtaleToScheme (ofOver U))
  letI : J.PullbacksPreservedBy F := by
    constructor
    intro Z R hR
    constructor
    intro Y T f g hf hg
    letI := arrowEtale hR hg
    letI : PreservesLimit (cospan f g) (F ⋙ Over.forget U.left) :=
      smallEtaleSite.preservesPullback_toScheme_of_etale f g
    exact preservesLimit_of_reflects_of_preserves F (Over.forget U.left)
  letI : F.IsContinuous J.toGrothendieck (Scheme.etaleTopology.over U.left) := by
    rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
    exact Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy F J
      ((Scheme.precoverage (@AlgebraicGeometry.Etale)).comap (Over.forget U.left)) (by
        change (Scheme.precoverage (@AlgebraicGeometry.Etale)).comap
          (F ⋙ Over.forget U.left) ≤ _
        rw [Precoverage.comap_comp])
  have inclusion : smallEtalePrecoverage (ofOver U) ≤ J := by
    change (Scheme.overPretopology (@AlgebraicGeometry.Etale) S).toPrecoverage.comap
      (smallEtaleToOver (ofOver U)) ≤
      (Scheme.precoverage (@AlgebraicGeometry.Etale)).comap
        (smallEtaleToOver (ofOver U) ⋙ Over.forget S)
    rw [Precoverage.comap_comp]
    apply Precoverage.comap_monotone
    intro Z R hR
    obtain ⟨cover, coverOver, rfl⟩ := hR
    letI := coverOver
    change cover.toPresieveOver.map (Over.forget S) ∈
      Scheme.precoverage (@AlgebraicGeometry.Etale) _
    rw [Scheme.Cover.toPresieveOver, Presieve.map_ofArrows]
    exact cover.mem₀
  constructor
  intro G
  exact Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono inclusion)
    (F.op_comp_isSheaf_of_types J.toGrothendieck (Scheme.etaleTopology.over U.left) G)


/-- Pull a scheme module back to the underlying scheme of an étale chart. -/
def representedModuleOnChart {S : Scheme.{u}} (U : Over S) (M : U.left.Modules)
    (V : smallEtaleSite (ofOver U)) : V.left.left.Modules :=
  (Scheme.Modules.pullback (representedChartHom U V)).obj M

/-- The chart transition is pullback composition along the recovered scheme maps. -/
def representedModuleTransition {S : Scheme.{u}} (U : Over S) (M : U.left.Modules)
    {V W : smallEtaleSite (ofOver U)} (i : V ⟶ W) :
    (Scheme.Modules.pullback i.left.left).obj (representedModuleOnChart U M W) ⟶
      representedModuleOnChart U M V :=
  (Scheme.Modules.pullbackComp i.left.left (representedChartHom U W)).hom.app M ≫
    (Scheme.Modules.pullbackCongr (representedChartHom_naturality U i)).hom.app M

/-- The transition on top-open sections is the displayed pullback-composition map. -/
private theorem representedModuleTransition_app_apply {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) {V W : smallEtaleSite (ofOver U)} (i : V ⟶ W)
    (s : Scheme.Modules.globalSections
      ((Scheme.Modules.pullback i.left.left).obj (representedModuleOnChart U M W))) :
    ((representedModuleTransition U M i).app ⊤) s =
      (((Scheme.Modules.pullbackCongr (representedChartHom_naturality U i)).hom.app M).app ⊤)
        ((((Scheme.Modules.pullbackComp i.left.left (representedChartHom U W)).hom.app M).app ⊤) s) :=
  rfl

/-- Restriction of top-open chart sections is the pullback unit followed by the transition. -/
def representedModuleMap {S : Scheme.{u}} (U : Over S) (M : U.left.Modules)
    {V W : (smallEtaleSite (ofOver U))ᵒᵖ} (i : V ⟶ W) :
    (representedModuleOnChart U M V.unop).val.obj (op ⊤) ⟶
      (ModuleCat.restrictScalars ((structureSheaf (ofOver U)).obj.map i).hom).obj
        ((representedModuleOnChart U M W.unop).val.obj (op ⊤)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i.unop.left.left).unit.app
    (representedModuleOnChart U M V.unop)).val.app (op ⊤) ≫
  (ModuleCat.restrictScalars ((structureSheaf (ofOver U)).obj.map i).hom).map
    ((representedModuleTransition U M i.unop).val.app (op ⊤))

private theorem globalSectionsMap_pullbackCongr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) :
    Scheme.Modules.globalSectionsMap ((Scheme.Modules.pullbackCongr h).hom.app M) =
      eqToHom (congrArg (fun k ↦ Scheme.Modules.globalSections
        ((Scheme.Modules.pullback k).obj M)) h) := by
  subst g
  rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified chart restriction is the usual semilinear pullback-section map. -/
theorem representedModuleMap_eq_pullbackSections {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) {V W : (smallEtaleSite (ofOver U))ᵒᵖ} (i : V ⟶ W) :
    representedModuleMap U M i =
      Scheme.Modules.PullbackSections.moduleMap (representedChartToOver U) M i := by
  ext s
  change (Scheme.Modules.globalSectionsMap
      ((Scheme.Modules.pullbackCongr (representedChartHom_naturality U i.unop)).hom.app M)).hom
    ((Scheme.Modules.globalSectionsPullbackComp i.unop.left.left
      (representedChartHom U V.unop) M).hom s) = _
  rw [globalSectionsMap_pullbackCongr]
  rfl

/-- Identity coherence for the specified chart-section restriction. -/
theorem representedModuleMap_id {S : Scheme.{u}} (U : Over S) (M : U.left.Modules)
    (V : (smallEtaleSite (ofOver U))ᵒᵖ) :
    representedModuleMap U M (𝟙 V) =
      (ModuleCat.restrictScalarsId' ((structureSheaf (ofOver U)).obj.map (𝟙 V)).hom
        (congrArg RingCat.Hom.hom ((structureSheaf (ofOver U)).obj.map_id V))).inv.app _ := by
  rw [representedModuleMap_eq_pullbackSections]
  exact Scheme.Modules.PullbackSections.moduleMap_id (representedChartToOver U) M V

/-- Composition coherence for the specified chart-section restriction. -/
theorem representedModuleMap_comp {S : Scheme.{u}} (U : Over S) (M : U.left.Modules)
    {V W Z : (smallEtaleSite (ofOver U))ᵒᵖ} (i : V ⟶ W) (j : W ⟶ Z) :
    representedModuleMap U M (i ≫ j) =
      representedModuleMap U M i ≫ (ModuleCat.restrictScalars _).map
        (representedModuleMap U M j) ≫
      (ModuleCat.restrictScalarsComp' ((structureSheaf (ofOver U)).obj.map i).hom
        ((structureSheaf (ofOver U)).obj.map j).hom
        ((structureSheaf (ofOver U)).obj.map (i ≫ j)).hom
        (congrArg RingCat.Hom.hom ((structureSheaf (ofOver U)).obj.map_comp i j))).inv.app _ := by
  simp only [representedModuleMap_eq_pullbackSections]
  exact Scheme.Modules.PullbackSections.moduleMap_comp (representedChartToOver U) M i j

/-- The étale presheaf associated to a scheme module, with actual scheme-pullback values. -/
def representedModulePresheaf {S : Scheme.{u}} (U : Over S) (M : U.left.Modules) :
    PresheafOfModules.{u} (structureSheaf (ofOver U)).obj where
  obj V := (representedModuleOnChart U M V.unop).val.obj (op ⊤)
  map i := representedModuleMap U M i
  map_id := representedModuleMap_id U M
  map_comp := representedModuleMap_comp U M

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting scalars recovers the pullback-section presheaf along the recovered charts. -/
def representedModulePresheafIso {S : Scheme.{u}} (U : Over S) (M : U.left.Modules) :
    (representedModulePresheaf U M).presheaf ≅
      (representedChartToOver U).op ⋙ Scheme.Modules.PullbackSections.over U.left M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun i ↦ by
    ext s
    change (representedModuleMap U M i).hom s = _
    rw [representedModuleMap_eq_pullbackSections]
    rfl)

/-- Quasi-coherent scheme modules satisfy étale descent for these pullback sections.
Quasi-coherence is explicit here, rather than silently imposed on all scheme modules. -/
theorem representedModulePresheaf_isSheaf {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    Presheaf.IsSheaf (smallEtaleTopology (ofOver U))
      (representedModulePresheaf U M).presheaf := by
  letI := hM
  letI := representedChartToOver_isContinuous U
  apply (Presheaf.isSheaf_of_iso_iff (representedModulePresheafIso U M)).mpr
  exact (representedChartToOver U).op_comp_isSheaf_of_isSheaf _ _ _
    (Scheme.Modules.PullbackSections.isSheaf_standard .etale U.left M)

/-- The étale realization of a quasi-coherent scheme module, constructed chart by chart. -/
def representedModule {S : Scheme.{u}} (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) : (ofOver U).Modules :=
  ⟨representedModulePresheaf U M, representedModulePresheaf_isSheaf U M hM⟩

/-- The realization has the prescribed scheme-pullback section module on every chart. -/
@[simp] theorem representedModule_obj {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (V : (smallEtaleSite (ofOver U))ᵒᵖ) :
    (representedModule U M hM).val.obj V =
      ((Scheme.Modules.pullback (representedChartHom U V.unop)).obj M).val.obj (op ⊤) := rfl

/-- The affine-chart tensor comparison for the actual represented-module section value.
Both the represented base and the chart are required to be affine. -/
def representedModuleAffineTensorIso {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (V : smallEtaleSite (ofOver U))
    [IsAffine U.left] [IsAffine V.left.left] :
    (ModuleCat.extendScalars (representedChartHom U V).appTop.hom).obj
      (Scheme.Modules.PullbackSections.sectionModule M) ≅
        (representedModule U M hM).val.obj (op V) := by
  letI := hM
  exact Scheme.Modules.PullbackSections.affineTensorIso (representedChartHom U V) M

set_option backward.isDefEq.respectTransparency false in
/-- The specified affine chart comparison sends a tensor generator to the pullback section. -/
@[simp] theorem representedModuleAffineTensorIso_tmul {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (V : smallEtaleSite (ofOver U))
    [IsAffine U.left] [IsAffine V.left.left]
    (a : Γ(V.left.left, ⊤)) (m : Scheme.Modules.PullbackSections.sectionModule M) :
    (representedModuleAffineTensorIso U M hM V).hom.hom
      (a ⊗ₜ[Γ(U.left, ⊤), (representedChartHom U V).appTop.hom] m) =
    a • (Scheme.Modules.globalSectionsPullback (representedChartHom U V) M).hom m :=
  Scheme.Modules.PullbackSections.tensorToSections_tmul _ M a m

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Refining an affine étale chart pulls back the coefficient of a tensor generator.
The refinement source need not itself be affine. -/
theorem representedModuleAffineTensorIso_refine {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent)
    {V W : smallEtaleSite (ofOver U)} (i : V ⟶ W)
    [IsAffine U.left] [IsAffine W.left.left]
    (a : Γ(W.left.left, ⊤)) (m : Scheme.Modules.PullbackSections.sectionModule M) :
    (representedModuleMap U M i.op).hom
      ((representedModuleAffineTensorIso U M hM W).hom.hom
        (a ⊗ₜ[Γ(U.left, ⊤), (representedChartHom U W).appTop.hom] m)) =
      i.left.left.appTop.hom a •
        (Scheme.Modules.globalSectionsPullback (representedChartHom U V) M).hom m := by
  letI := hM
  change (Scheme.Modules.globalSectionsMap
      ((Scheme.Modules.pullbackCongr (representedChartHom_naturality U i)).hom.app M)).hom
    ((Scheme.Modules.globalSectionsPullbackComp i.left.left (representedChartHom U W) M).hom
      ((Scheme.Modules.PullbackSections.affineTensorIso (representedChartHom U W) M).hom.hom
        (a ⊗ₜ[Γ(U.left, ⊤), (representedChartHom U W).appTop.hom] m))) = _
  rw [Scheme.Modules.PullbackSections.affineTensorIso_restrict]
  change (((Scheme.Modules.pullbackCongr (representedChartHom_naturality U i)).hom.app M).val.app
    (op ⊤)).hom (i.left.left.appTop.hom a • _) = _
  rw [LinearMap.map_smul]
  have hi := congrArg (fun k : Scheme.Modules.globalSections M ⟶
      Scheme.Modules.globalSections ((Scheme.Modules.pullback (representedChartHom U V)).obj M) ↦
        k.hom m)
    (Scheme.Modules.PullbackSections.sectionUnit_congr _ _ (representedChartHom_naturality U i) M)
  exact congrArg (fun t : Scheme.Modules.PullbackSections.sectionModule
      ((Scheme.Modules.pullback (representedChartHom U V)).obj M) ↦ i.left.left.appTop.hom a • t) hi

/-- The realization of a quasi-coherent module is quasi-coherent on the space site. -/
theorem representedModule_isQuasicoherent {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    (representedModule U M hM).IsQuasicoherent := by
  sorry

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an open chart the recovered scheme map is the open immersion itself. -/
theorem representedChartHom_open {S : Scheme.{u}} (U : Over S) (W : U.left.Opens) :
    representedChartHom U ((schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) = W.ι := by
  change (yonedaEquiv (yoneda.map
    (Over.homMk W.ι rfl : Over.mk (W.ι ≫ U.hom) ⟶ U))).left = W.ι
  rw [yonedaEquiv_yoneda_map]
  rfl

/-- The openwise comparison as the composite of the canonical additive section maps. -/
def representedModuleToSchemeAddHom {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ) :
    ((toScheme U).obj (representedModule U M hM)).val.obj W →+ M.val.obj W :=
  (M.val.map (eqToHom W.unop.ι_image_top.symm).op).hom.toAddMonoidHom.comp
    (((((Scheme.Modules.restrictFunctorIsoPullback W.unop.ι).inv.app M).val.app
      (op ⊤)).hom.toAddMonoidHom).comp
      ((((Scheme.Modules.pullbackCongr (representedChartHom_open U W.unop)).hom.app M).val.app
        (op ⊤)).hom.toAddMonoidHom))

/-- On opens the comparison evaluates the canonical inverse-image/restriction comparison.
The changes of chart and of open are proved equalities, not chosen identifications. -/
def representedModuleToSchemeFunction {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ)
    (s : ((toScheme U).obj (representedModule U M hM)).val.obj W) : M.val.obj W :=
  representedModuleToSchemeAddHom U M hM W s

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit openwise comparison is linear for the actual restriction of scalars. -/
theorem representedModuleToSchemeFunction_smul {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ)
    (r : U.left.ringCatSheaf.obj.obj W)
    (s : ((toScheme U).obj (representedModule U M hM)).val.obj W) :
    representedModuleToSchemeFunction U M hM W (r • s) =
      r • representedModuleToSchemeFunction U M hM W s := by
  let s' : ((Scheme.Modules.pullback (representedChartHom U
    ((schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W.unop)))).obj M).val.obj (op ⊤) := s
  let r' : Γ(W.unop.toScheme, ⊤) := (@Scheme.restrictFunctorΓ U.left).inv.app W r
  let c := (Scheme.Modules.pullbackCongr (representedChartHom_open U W.unop)).hom.app M
  let d := (Scheme.Modules.restrictFunctorIsoPullback W.unop.ι).inv.app M
  change M.presheaf.map (eqToHom W.unop.ι_image_top.symm).op
      ((d.val.app (op ⊤)).hom ((c.val.app (op ⊤)).hom (r' • s'))) =
    r • (show M.val.obj W from
      M.presheaf.map (eqToHom W.unop.ι_image_top.symm).op
        ((d.val.app (op ⊤)).hom ((c.val.app (op ⊤)).hom s')))
  rw [(c.val.app (op ⊤)).hom.map_smul, (d.val.app (op ⊤)).hom.map_smul]
  change M.presheaf.map (eqToHom W.unop.ι_image_top.symm).op
      (((W.unop.ι.appIso ⊤).inv r') •
        (show M.val.obj (op (W.unop.ι ''ᵁ ⊤)) from
          ((d.val.app (op ⊤)).hom ((c.val.app (op ⊤)).hom s')))) = _
  rw [M.map_smul]
  have hr : U.left.presheaf.map (eqToHom W.unop.ι_image_top.symm).op
      ((W.unop.ι.appIso ⊤).inv r') = r := by
    rw [Scheme.Opens.ι_appIso]
    change ((@Scheme.restrictFunctorΓ U.left).hom.app W)
      ((@Scheme.restrictFunctorΓ U.left).inv.app W r) = r
    exact CategoryTheory.congr_fun ((@Scheme.restrictFunctorΓ U.left).inv_hom_id_app W) r
  rw [hr]

/-- Linear openwise comparison from étale realization to the original scheme module. -/
def representedModuleToSchemeApp {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ) :
    ((toScheme U).obj (representedModule U M hM)).val.obj W ⟶ M.val.obj W := by
  let N := ((toScheme U).obj (representedModule U M hM)).val.obj W
  let P := M.val.obj W
  exact @ModuleCat.ofHom _ _ N P N.isAddCommGroup N.isModule P.isAddCommGroup P.isModule
    { toFun := representedModuleToSchemeFunction U M hM W
      map_add' := (representedModuleToSchemeAddHom U M hM W).map_add
      map_smul' := representedModuleToSchemeFunction_smul U M hM W }

/-- In a thin category, a composite restriction agrees with the direct restriction. -/
private theorem presheaf_map_map_thin {C : Type*} [Category C] [Quiver.IsThin C]
    (P : C ⥤ AddCommGrpCat.{u}) {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D)
    (x : P.obj A) : P.map g (P.map f x) = P.map h x := by
  have e : f ≫ g = h := Subsingleton.elim _ _
  have he : P.map f ≫ P.map g = P.map h :=
    (P.map_comp f g).symm.trans (congrArg P.map e)
  exact ConcreteCategory.congr_hom he x

/-- Two paths between the same opens induce the same restriction map. -/
private theorem presheaf_map_map_eq_thin {C : Type*} [Category C] [Quiver.IsThin C]
    (P : C ⥤ AddCommGrpCat.{u}) {A B B' D : C}
    (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ B') (g' : B' ⟶ D) (x : P.obj A) :
    P.map g (P.map f x) = P.map g' (P.map f' x) := by
  have e : f ≫ g = f' ≫ g' := Subsingleton.elim _ _
  have he : P.map f ≫ P.map g = P.map f' ≫ P.map g' :=
    (P.map_comp f g).symm.trans ((congrArg P.map e).trans (P.map_comp f' g'))
  exact ConcreteCategory.congr_hom he x

set_option backward.isDefEq.respectTransparency false in
/-- The image of the whole open chart is its original open subset. -/
private theorem representedChartHom_open_image_top {S : Scheme.{u}} (U : Over S)
    (W : U.left.Opens)
    [AlgebraicGeometry.IsOpenImmersion (representedChartHom U
      ((schemeEtaleRingedHom U).base.obj ((smallEtaleToOpensRingedHom U.left).base.obj W)))] :
    representedChartHom U ((schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) ''ᵁ ⊤ = W := by
  apply TopologicalSpace.Opens.ext
  change (representedChartHom U ((schemeEtaleRingedHom U).base.obj
    ((smallEtaleToOpensRingedHom U.left).base.obj W))) '' Set.univ = (W : Set U.left)
  rw [representedChartHom_open]
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The openwise comparison returns pullback sections to their image open. -/
private theorem representedModuleToSchemeFunction_eq_restrict {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ)
    [AlgebraicGeometry.IsOpenImmersion (representedChartHom U
      ((schemeEtaleRingedHom U).base.obj ((smallEtaleToOpensRingedHom U.left).base.obj W.unop)))]
    (he : representedChartHom U ((schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W.unop)) ''ᵁ ⊤ = W.unop)
    (s : ((toScheme U).obj (representedModule U M hM)).val.obj W) :
    representedModuleToSchemeFunction U M hM W s =
      M.presheaf.map (eqToHom he.symm).op
        ((((Scheme.Modules.restrictFunctorIsoPullback (representedChartHom U
          ((schemeEtaleRingedHom U).base.obj
            ((smallEtaleToOpensRingedHom U.left).base.obj W.unop)))).inv.app M).app ⊤) s) := by
  let g := representedChartHom U ((schemeEtaleRingedHom U).base.obj
    ((smallEtaleToOpensRingedHom U.left).base.obj W.unop))
  have hImage : g ''ᵁ ⊤ = W.unop.ι ''ᵁ ⊤ := he.trans W.unop.ι_image_top.symm
  have hx := Scheme.Modules.restrictFunctorIsoPullback_inv_congr_apply
    g W.unop.ι (representedChartHom_open U W.unop) M ⊤ hImage s
  change M.presheaf.map _
    ((((Scheme.Modules.restrictFunctorIsoPullback W.unop.ι).inv.app M).app ⊤)
      ((((Scheme.Modules.pullbackCongr (representedChartHom_open U W.unop)).hom.app M).app ⊤) s)) = _
  refine (congrArg (fun x ↦ M.presheaf.map (eqToHom W.unop.ι_image_top.symm).op x) hx).trans ?_
  exact presheaf_map_map_thin M.presheaf _ _ _ _

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The openwise comparison commutes with restriction. -/
theorem representedModuleToSchemeApp_naturality {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) {V W : U.left.Opensᵒᵖ} (i : V ⟶ W) :
    ((toScheme U).obj (representedModule U M hM)).val.map i ≫
        (ModuleCat.restrictScalars (U.left.ringCatSheaf.obj.map i).hom).map
          (representedModuleToSchemeApp U M hM W) =
      representedModuleToSchemeApp U M hM V ≫ M.val.map i := by
  let CV := (schemeEtaleRingedHom U).base.obj
    ((smallEtaleToOpensRingedHom U.left).base.obj V.unop)
  let CW := (schemeEtaleRingedHom U).base.obj
    ((smallEtaleToOpensRingedHom U.left).base.obj W.unop)
  let j : CW ⟶ CV := (schemeEtaleRingedHom U).base.map
    ((smallEtaleToOpensRingedHom U.left).base.map i.unop)
  let f := j.left.left
  let g := representedChartHom U CV
  let h := representedChartHom U CW
  have eg : g = V.unop.ι := representedChartHom_open U V.unop
  have eh : h = W.unop.ι := representedChartHom_open U W.unop
  letI : AlgebraicGeometry.IsOpenImmersion f := by
    change AlgebraicGeometry.IsOpenImmersion (U.left.homOfLE (leOfHom i.unop))
    infer_instance
  letI : AlgebraicGeometry.IsOpenImmersion g := by rw [eg]; infer_instance
  letI : AlgebraicGeometry.IsOpenImmersion h := by rw [eh]; infer_instance
  have e : f ≫ g = h := representedChartHom_naturality U j
  have heV : g ''ᵁ ⊤ = V.unop := representedChartHom_open_image_top U V.unop
  have heW : h ''ᵁ ⊤ = W.unop := representedChartHom_open_image_top U W.unop
  have hle : h ''ᵁ ⊤ ≤ g ''ᵁ ⊤ := by
    calc
      _ = W.unop := heW
      _ ≤ V.unop := leOfHom i.unop
      _ = _ := heV.symm
  ext s
  change representedModuleToSchemeFunction U M hM W
    (((representedModuleTransition U M j).app ⊤)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app ((Scheme.Modules.pullback g).obj M)).app ⊤) s)) =
    M.presheaf.map i (representedModuleToSchemeFunction U M hM V s)
  let t := ((representedModuleTransition U M j).app ⊤)
    ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app ((Scheme.Modules.pullback g).obj M)).app ⊤) s)
  let x := (((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M).app ⊤) s
  have hcW := representedModuleToSchemeFunction_eq_restrict U M hM W heW t
  have hcV := representedModuleToSchemeFunction_eq_restrict U M hM V heV s
  have ht₀ := Scheme.Modules.restrictFunctorIsoPullback_top_naturality f g h e hle M s
  have ht₁ := representedModuleTransition_app_apply U M j
    ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app ((Scheme.Modules.pullback g).obj M)).app ⊤) s)
  have ht := (congrArg (fun y ↦
    (((Scheme.Modules.restrictFunctorIsoPullback h).inv.app M).app ⊤) y) ht₁).trans ht₀
  calc
    _ = M.presheaf.map (eqToHom heW.symm).op
        ((((Scheme.Modules.restrictFunctorIsoPullback h).inv.app M).app ⊤) t) := hcW
    _ = M.presheaf.map (eqToHom heW.symm).op (M.presheaf.map (homOfLE hle).op x) :=
      congrArg (fun y ↦ M.presheaf.map (eqToHom heW.symm).op y) ht
    _ = M.presheaf.map i (M.presheaf.map (eqToHom heV.symm).op x) :=
      presheaf_map_map_eq_thin M.presheaf _ _ _ _ _
    _ = M.presheaf.map i (representedModuleToSchemeFunction U M hM V s) :=
      congrArg (fun y ↦ M.presheaf.map i y) hcV.symm

/-- The comparison is a specified morphism of module sheaves, rather than a type-level Iso. -/
def representedModuleToSchemeHom {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    (toScheme U).obj (representedModule U M hM) ⟶ M :=
  ⟨{ app := representedModuleToSchemeApp U M hM
     naturality := representedModuleToSchemeApp_naturality U M hM }⟩

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The additive openwise comparison, with inverse given by reversing the chart,
restriction/pullback, and image-open isomorphisms. -/
def representedModuleToSchemeOpenAddIso {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ) :
    (forget₂ (ModuleCat (U.left.ringCatSheaf.obj.obj W)) AddCommGrpCat).obj
        (((toScheme U).obj (representedModule U M hM)).val.obj W) ≅
      (forget₂ (ModuleCat (U.left.ringCatSheaf.obj.obj W)) AddCommGrpCat).obj
        (M.val.obj W) :=
  ((Scheme.Modules.toPresheaf _).mapIso
      ((Scheme.Modules.pullbackCongr (representedChartHom_open U W.unop)).app M)).app (op ⊤) ≪≫
    ((Scheme.Modules.toPresheaf _).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback W.unop.ι).symm.app M)).app (op ⊤) ≪≫
    M.presheaf.mapIso (eqToIso W.unop.ι_image_top.symm).op

set_option backward.isDefEq.respectTransparency false in
/-- The openwise inverse is linear because the specified forward comparison is linear. -/
def representedModuleToSchemeOpenIso {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ) :
    ((toScheme U).obj (representedModule U M hM)).val.obj W ≅ M.val.obj W :=
  ModuleCat.isoMk (representedModuleToSchemeOpenAddIso U M hM W) (by
    intro r
    ext s
    exact (representedModuleToSchemeFunction_smul U M hM W r s).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse on each open commutes with restriction by the naturality
of the forward comparison. No inverse of an unproved invertibility certificate is used. -/
def representedModuleToSchemePresheafIso {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    ((toScheme U).obj (representedModule U M hM)).val ≅ M.val :=
  PresheafOfModules.isoMk (representedModuleToSchemeOpenIso U M hM) (by
    intro V W i
    exact representedModuleToSchemeApp_naturality U M hM i)

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison is invertible, with the displayed openwise inverse. -/
theorem representedModuleToSchemeHom_isIso {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    IsIso (representedModuleToSchemeHom U M hM) := by
  refine ⟨⟨⟨(representedModuleToSchemePresheafIso U M hM).inv⟩, ?_, ?_⟩⟩
  · apply SheafOfModules.hom_ext
    exact (representedModuleToSchemePresheafIso U M hM).hom_inv_id
  · apply SheafOfModules.hom_ext
    exact (representedModuleToSchemePresheafIso U M hM).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- Canonical scheme-module comparison for the explicit étale realization. -/
def representedModuleToSchemeIso {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    (toScheme U).obj (representedModule U M hM) ≅ M where
  hom := representedModuleToSchemeHom U M hM
  inv := ⟨(representedModuleToSchemePresheafIso U M hM).inv⟩
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    exact (representedModuleToSchemePresheafIso U M hM).hom_inv_id
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    exact (representedModuleToSchemePresheafIso U M hM).inv_hom_id

/-- Packaging the explicit inverse does not change the specified comparison morphism. -/
@[simp] theorem representedModuleToSchemeIso_hom {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    (representedModuleToSchemeIso U M hM).hom = representedModuleToSchemeHom U M hM := rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse first transports to the image open, then passes from restriction to
pullback, and finally returns along the recovered chart equality. -/
@[simp] theorem representedModuleToSchemeIso_inv_app {S : Scheme.{u}} (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opensᵒᵖ)
    (s : M.val.obj W) :
    ((representedModuleToSchemeIso U M hM).inv.val.app W).hom s =
      (((Scheme.Modules.pullbackCongr (representedChartHom_open U W.unop)).inv.app M).val.app
        (op ⊤)).hom
        ((((Scheme.Modules.restrictFunctorIsoPullback W.unop.ι).hom.app M).val.app
          (op ⊤)).hom ((M.val.map (eqToHom W.unop.ι_image_top).op).hom s)) := rfl

end Modules

end AlgebraicGeometry.AlgebraicSpace
