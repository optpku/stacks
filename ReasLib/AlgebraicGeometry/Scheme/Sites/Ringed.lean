module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Big
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import Mathlib.CategoryTheory.Whiskering

/-!
# Ringed morphisms between standard scheme sites

The maps on structure sheaves are induced by the projection from each fibre product.  The
small-to-big constructions use the continuous-and-cocontinuous site presentation of the
existing morphisms of topoi and their explicit inverse-image maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u uC vC uD vD

namespace AlgebraicGeometry.Scheme.Site

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- A natural map between scheme-valued realizations induces the contravariant map on their
global-sections presheaves. -/
noncomputable def structurePresheafMap
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    (projection : F ⋙ Q ⟶ P) :
    structurePresheaf P ⟶ F.op ⋙ structurePresheaf Q where
  app U := RingCat.ofHom (projection.app U.unop).appTop.hom
  naturality _ _ g :=
    (Functor.whiskerRight (NatTrans.op projection)
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat)).naturality g

/-- The component of `structurePresheafMap` is the usual pullback map on global sections. -/
theorem structurePresheafMap_app
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    (projection : F ⋙ Q ⟶ P) (U : Cᵒᵖ) :
    (structurePresheafMap P Q F projection).app U =
      RingCat.ofHom (projection.app U.unop).appTop.hom := rfl

/-- Bundle the global-sections map as a morphism between the corresponding ring sheaves. -/
noncomputable def structureSheafMap
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    [F.IsContinuous J K] (projection : F ⋙ Q ⟶ P)
    (hP : Presheaf.IsSheaf J (structurePresheaf P))
    (hQ : Presheaf.IsSheaf K (structurePresheaf Q)) :
    (⟨structurePresheaf P, hP⟩ : Sheaf J RingCat.{u}) ⟶
      (F.sheafPushforwardContinuous RingCat.{u} J K).obj
        (⟨structurePresheaf Q, hQ⟩ : Sheaf K RingCat.{u}) :=
  ⟨structurePresheafMap P Q F projection⟩

/-- The sheaf-map component is the map on global sections induced by the realization
projection. -/
theorem structureSheafMap_app
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    [F.IsContinuous J K] (projection : F ⋙ Q ⟶ P)
    (hP : Presheaf.IsSheaf J (structurePresheaf P))
    (hQ : Presheaf.IsSheaf K (structurePresheaf Q)) (U : Cᵒᵖ) :
    (structureSheafMap J K P Q F projection hP hQ).hom.app U =
      RingCat.ofHom (projection.app U.unop).appTop.hom := rfl

/-- A morphism of sites whose scheme realizations are related by a projection induces the
corresponding morphism of ringed sites. -/
noncomputable def ringedHom
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    [IsMorphismOfSites J K F] (projection : F ⋙ Q ⟶ P)
    (hP : Presheaf.IsSheaf J (structurePresheaf P))
    (hQ : Presheaf.IsSheaf K (structurePresheaf Q)) :
    RingedSite.Hom
      (RingedSite.ofRingSheaf K (⟨structurePresheaf Q, hQ⟩ : Sheaf K RingCat.{u}))
      (RingedSite.ofRingSheaf J (⟨structurePresheaf P, hP⟩ : Sheaf J RingCat.{u})) where
  base := F
  isMorphismOfSites := inferInstance
  structureSheafMap := structureSheafMap J K P Q F projection hP hQ

/-- The base functor of the projection-induced ringed-site morphism is the supplied site
functor. -/
theorem ringedHom_base
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    [IsMorphismOfSites J K F] (projection : F ⋙ Q ⟶ P)
    (hP : Presheaf.IsSheaf J (structurePresheaf P))
    (hQ : Presheaf.IsSheaf K (structurePresheaf Q)) :
    (ringedHom J K P Q F projection hP hQ).base = F := sorry

/-- Objectwise, the projection-induced ringed-site structure map is pullback on global
sections. -/
theorem ringedHom_structureSheafMap_app
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    [IsMorphismOfSites J K F] (projection : F ⋙ Q ⟶ P)
    (hP : Presheaf.IsSheaf J (structurePresheaf P))
    (hQ : Presheaf.IsSheaf K (structurePresheaf Q)) (U : Cᵒᵖ) :
    (ringedHom J K P Q F projection hP hQ).structureSheafMap.hom.app U =
      RingCat.ofHom (projection.app U.unop).appTop.hom := sorry

/-- A natural map from one realization to a pulled-back realization induces the opposite
global-sections map. -/
noncomputable def inverseStructurePresheafMap
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    (comparison : P ⟶ F ⋙ Q) :
    F.op ⋙ structurePresheaf Q ⟶ structurePresheaf P where
  app U := RingCat.ofHom (comparison.app U.unop).appTop.hom
  naturality _ _ g :=
    (Functor.whiskerRight (NatTrans.op comparison)
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat)).naturality g

/-- The component of `inverseStructurePresheafMap` is the pullback map induced by the
realization comparison. -/
theorem inverseStructurePresheafMap_app
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    (comparison : P ⟶ F ⋙ Q) (U : Cᵒᵖ) :
    (inverseStructurePresheafMap P Q F comparison).app U =
      RingCat.ofHom (comparison.app U.unop).appTop.hom := rfl

/-- Bundle `inverseStructurePresheafMap` as a morphism between the corresponding ring
sheaves. -/
noncomputable def inverseStructureSheafMap
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    [F.IsContinuous J K] (comparison : P ⟶ F ⋙ Q)
    (hP : Presheaf.IsSheaf J (structurePresheaf P))
    (hQ : Presheaf.IsSheaf K (structurePresheaf Q)) :
    (F.sheafPushforwardContinuous RingCat.{u} J K).obj
        (⟨structurePresheaf Q, hQ⟩ : Sheaf K RingCat.{u}) ⟶
      (⟨structurePresheaf P, hP⟩ : Sheaf J RingCat.{u}) :=
  ⟨inverseStructurePresheafMap P Q F comparison⟩

/-- The inverse-image sheaf-map component is induced by the corresponding scheme map. -/
theorem inverseStructureSheafMap_app
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (P : C ⥤ Scheme.{u}) (Q : D ⥤ Scheme.{u}) (F : C ⥤ D)
    [F.IsContinuous J K] (comparison : P ⟶ F ⋙ Q)
    (hP : Presheaf.IsSheaf J (structurePresheaf P))
    (hQ : Presheaf.IsSheaf K (structurePresheaf Q)) (U : Cᵒᵖ) :
    (inverseStructureSheafMap J K P Q F comparison hP hQ).hom.app U =
      RingCat.ofHom (comparison.app U.unop).appTop.hom := rfl

end AlgebraicGeometry.Scheme.Site

namespace AlgebraicGeometry.StandardTopology.Big

variable {S T : Scheme.{u}}

/-- Naturality of the projection from a base-changed scheme to the original scheme. -/
theorem pullbackProjection_naturality (f : T ⟶ S) {U V : Over S} (g : U ⟶ V) :
    ((Over.pullback f).map g).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ g.left := sorry

/-- The natural projection from the source scheme of a base-changed object to the source
scheme of the original object. -/
noncomputable def pullbackProjection (f : T ⟶ S) :
    Over.pullback f ⋙ Over.forget T ⟶ Over.forget S where
  app U := pullback.fst U.hom f
  naturality _ _ g := pullbackProjection_naturality f g

/-- The component of `pullbackProjection f` at `U` is the fibre-product projection. -/
theorem pullbackProjection_app (f : T ⟶ S) (U : Over S) :
    (pullbackProjection f).app U = pullback.fst U.hom f := sorry

/-- The direct-image-form structure map for a morphism between standard big sites. -/
noncomputable def structureMap (τ τ' : StandardTopology) (f : T ⟶ S)
    [IsMorphismOfSites (τ'.overTopology S) (τ.overTopology T) (Over.pullback f)] :
    structureSheaf τ' S ⟶
      ((Over.pullback f).sheafPushforwardContinuous RingCat.{u}
        (τ'.overTopology S) (τ.overTopology T)).obj (structureSheaf τ T) :=
  Scheme.Site.structureSheafMap (τ'.overTopology S) (τ.overTopology T)
    (Over.forget S) (Over.forget T) (Over.pullback f) (pullbackProjection f)
    (structurePresheaf_isSheaf τ' S) (structurePresheaf_isSheaf τ T)

/-- At `U ⟶ S`, `structureMap τ τ' f` is the usual map
`Γ(U, 𝒪_U) ⟶ Γ(T ×_S U, 𝒪_{T ×_S U})`. -/
theorem structureMap_app (τ τ' : StandardTopology) (f : T ⟶ S)
    [IsMorphismOfSites (τ'.overTopology S) (τ.overTopology T) (Over.pullback f)]
    (U : (Over S)ᵒᵖ) :
    (structureMap τ τ' f).hom.app U =
      RingCat.ofHom (pullback.fst U.unop.hom f).appTop.hom := rfl

/-- A scheme morphism, together with the previously established morphism-of-sites fact,
induces a morphism between its standard big ringed sites. -/
noncomputable def ringedHom (τ τ' : StandardTopology) (f : T ⟶ S)
    [IsMorphismOfSites (τ'.overTopology S) (τ.overTopology T) (Over.pullback f)] :
    RingedSite.Hom (ringedSite τ T) (ringedSite τ' S) where
  base := Over.pullback f
  isMorphismOfSites := inferInstance
  structureSheafMap := structureMap τ τ' f

/-- The base functor of the standard big-site ringed morphism is fibre-product pullback. -/
theorem ringedHom_base (τ τ' : StandardTopology) (f : T ⟶ S)
    [IsMorphismOfSites (τ'.overTopology S) (τ.overTopology T) (Over.pullback f)] :
    (ringedHom τ τ' f).base = Over.pullback f := rfl

/-- The structure-map component of the standard big-site ringed morphism is the usual map on
global sections induced by the fibre-product projection. -/
theorem ringedHom_structureSheafMap_app (τ τ' : StandardTopology) (f : T ⟶ S)
    [IsMorphismOfSites (τ'.overTopology S) (τ.overTopology T) (Over.pullback f)]
    (U : (Over S)ᵒᵖ) :
    (ringedHom τ τ' f).structureSheafMap.hom.app U =
      RingCat.ofHom (pullback.fst U.unop.hom f).appTop.hom := rfl

/-- The canonical unit comparison on the underlying big site.  Chosen pullbacks are
naturally isomorphic to the identity, with no literal equality of ringed-site maps asserted. -/
noncomputable def ringedHom_idIso (τ : StandardTopology) (S : Scheme.{u})
    [IsMorphismOfSites (τ.overTopology S) (τ.overTopology S) (Over.pullback (𝟙 S))] :
    (ringedHom τ τ (𝟙 S)).base ≅ (RingedSite.Hom.id (ringedSite τ S)).base :=
  Over.pullbackId

/-- The unit comparison intertwines the structure maps.  A base comparison from `F` to `G`
induces a coefficient map from the `G`-component to the `F`-component. -/
theorem ringedHom_idIso_compatibility (τ : StandardTopology) (S : Scheme.{u})
    [IsMorphismOfSites (τ.overTopology S) (τ.overTopology S) (Over.pullback (𝟙 S))]
    (U : (Over S)ᵒᵖ) :
    (RingedSite.Hom.id (ringedSite τ S)).structureSheafMap.hom.app U ≫
        (ringedSite τ S).structureSheaf.obj.map ((ringedHom_idIso τ S).hom.app U.unop).op =
      (ringedHom τ τ (𝟙 S)).structureSheafMap.hom.app U := sorry

/-- The canonical composition comparison, from iterated to direct base change.
The native `Over.pullbackComp` has the reverse direction. -/
noncomputable def ringedHom_compIso {R S T : Scheme.{u}} (τ₀ τ₁ τ₂ : StandardTopology)
    (f : R ⟶ S) (g : S ⟶ T)
    [IsMorphismOfSites (τ₁.overTopology S) (τ₀.overTopology R) (Over.pullback f)]
    [IsMorphismOfSites (τ₂.overTopology T) (τ₁.overTopology S) (Over.pullback g)]
    [IsMorphismOfSites (τ₂.overTopology T) (τ₀.overTopology R)
      (Over.pullback (f ≫ g))] :
    (RingedSite.Hom.comp (ringedHom τ₀ τ₁ f) (ringedHom τ₁ τ₂ g)).base ≅
      (ringedHom τ₀ τ₂ (f ≫ g)).base :=
  (Over.pullbackComp f g).symm

/-- The composition comparison intertwines the direct and iterated structure maps. -/
theorem ringedHom_compIso_compatibility {R S T : Scheme.{u}}
    (τ₀ τ₁ τ₂ : StandardTopology) (f : R ⟶ S) (g : S ⟶ T)
    [IsMorphismOfSites (τ₁.overTopology S) (τ₀.overTopology R) (Over.pullback f)]
    [IsMorphismOfSites (τ₂.overTopology T) (τ₁.overTopology S) (Over.pullback g)]
    [IsMorphismOfSites (τ₂.overTopology T) (τ₀.overTopology R)
      (Over.pullback (f ≫ g))] (U : (Over T)ᵒᵖ) :
    (ringedHom τ₀ τ₂ (f ≫ g)).structureSheafMap.hom.app U ≫
        (ringedSite τ₀ R).structureSheaf.obj.map
          ((ringedHom_compIso τ₀ τ₁ τ₂ f g).hom.app U.unop).op =
      (RingedSite.Hom.comp (ringedHom τ₀ τ₁ f)
        (ringedHom τ₁ τ₂ g)).structureSheafMap.hom.app U := sorry

/-- Coherence of the native composition comparison with the unit at the target scheme.
Only the scheme category's proved identity law is transported here. -/
theorem pullbackComparison_comp_id {R S : Scheme.{u}} (f : R ⟶ S) :
    (Over.pullbackComp f (𝟙 S)).hom ≫
        Functor.whiskerRight (Over.pullbackId (X := S)).hom (Over.pullback f) ≫
        (Functor.leftUnitor (Over.pullback f)).hom =
      (eqToIso (congrArg (fun k ↦ Over.pullback k) (Category.comp_id f))).hom := sorry

/-- Coherence of the native composition comparison with the unit at the source scheme. -/
theorem pullbackComparison_id_comp {S T : Scheme.{u}} (f : S ⟶ T) :
    (Over.pullbackComp (𝟙 S) f).hom ≫
        Functor.whiskerLeft (Over.pullback f) (Over.pullbackId (X := S)).hom ≫
        (Functor.rightUnitor (Over.pullback f)).hom =
      (eqToIso (congrArg (fun k ↦ Over.pullback k) (Category.id_comp f))).hom := sorry

/-- The two canonical comparisons from direct triple base change to iterated base change
agree, after transporting the proved associativity law for scheme morphisms. -/
theorem pullbackComparison_assoc {R S T V : Scheme.{u}}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ V) :
    (Over.pullbackComp (f ≫ g) h).hom ≫
        Functor.whiskerLeft (Over.pullback h) (Over.pullbackComp f g).hom =
      (eqToIso (congrArg (fun k ↦ Over.pullback k) (Category.assoc f g h))).hom ≫
        (Over.pullbackComp f (g ≫ h)).hom ≫
        Functor.whiskerRight (Over.pullbackComp g h).hom (Over.pullback f) ≫
        (Functor.associator (Over.pullback h) (Over.pullback g) (Over.pullback f)).hom := sorry

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.Etale.Small

variable {S T : Scheme.{u}}

/-- Naturality of the fibre-product projection on small étale sites. -/
theorem pullbackProjection_naturality (f : T ⟶ S) {U V : S.Etale} (g : U ⟶ V) :
    ((Scheme.smallEtalePullback f).map g).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ g.left := sorry

/-- The source-scheme projection associated to small étale base change. -/
noncomputable def pullbackProjection (f : T ⟶ S) :
    Scheme.smallEtalePullback f ⋙ Scheme.smallEtaleToScheme T ⟶
      Scheme.smallEtaleToScheme S where
  app U := pullback.fst U.hom f
  naturality _ _ g := pullbackProjection_naturality f g

/-- The small-étale projection at `U` is the projection from the fibre product. -/
theorem pullbackProjection_app (f : T ⟶ S) (U : S.Etale) :
    (pullbackProjection f).app U = pullback.fst U.hom f := sorry

/-- The direct-image-form map on small-étale structure sheaves. -/
noncomputable def structureMap (f : T ⟶ S) :
    structureSheaf S ⟶
      ((Scheme.smallEtalePullback f).sheafPushforwardContinuous RingCat.{u}
        S.smallEtaleTopology T.smallEtaleTopology).obj (structureSheaf T) :=
  Scheme.Site.structureSheafMap S.smallEtaleTopology T.smallEtaleTopology
    (Scheme.smallEtaleToScheme S) (Scheme.smallEtaleToScheme T)
    (Scheme.smallEtalePullback f) (pullbackProjection f)
    (structurePresheaf_isSheaf S) (structurePresheaf_isSheaf T)

/-- The small-étale structure map is induced by the fibre-product projection on every
object. -/
theorem structureMap_app (f : T ⟶ S) (U : S.Etaleᵒᵖ) :
    (structureMap f).hom.app U =
      RingCat.ofHom (pullback.fst U.unop.hom f).appTop.hom := rfl

/-- A scheme morphism induces a morphism of small étale ringed sites. -/
noncomputable def ringedHom (f : T ⟶ S) :
    RingedSite.Hom (ringedSite T) (ringedSite S) where
  base := Scheme.smallEtalePullback f
  isMorphismOfSites := inferInstance
  structureSheafMap := structureMap f

/-- The base of the small-étale ringed morphism is small-étale base change. -/
theorem ringedHom_base (f : T ⟶ S) :
    (ringedHom f).base = Scheme.smallEtalePullback f := rfl

/-- The structure-map component of the small-étale ringed morphism is pullback along the
fibre-product projection. -/
theorem ringedHom_structureSheafMap_app (f : T ⟶ S) (U : S.Etaleᵒᵖ) :
    (ringedHom f).structureSheafMap.hom.app U =
      RingCat.ofHom (pullback.fst U.unop.hom f).appTop.hom := rfl

/-- The canonical identity comparison for the small étale pullback functor.  Its components are
built from the native `Over.pullbackId` cone isomorphisms and then lifted to the étale
morphism-property subcategory. -/
noncomputable def smallEtalePullbackIdIso (S : Scheme.{u}) :
    Scheme.smallEtalePullback (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun U ↦
      MorphismProperty.Over.isoMk
        ((Over.forget S).mapIso
          ((Over.pullbackId).app ((MorphismProperty.Over.forget @Etale ⊤ S).obj U)))
        (Over.w ((Over.pullbackId).hom.app
          ((MorphismProperty.Over.forget @Etale ⊤ S).obj U))))
    (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      exact congrArg (fun k ↦ (Over.forget S).map k)
        ((Over.pullbackId).hom.naturality
          ((MorphismProperty.Over.forget @Etale ⊤ S).map h)))

/-- The canonical unit comparison on the underlying small étale site. -/
noncomputable def ringedHom_idIso (S : Scheme.{u}) :
    (ringedHom (𝟙 S)).base ≅ (RingedSite.Hom.id (ringedSite S)).base :=
  smallEtalePullbackIdIso S

/-- The unit comparison intertwines the small-étale structure maps. -/
theorem ringedHom_idIso_compatibility (S : Scheme.{u}) (U : (S.Etale)ᵒᵖ) :
    (RingedSite.Hom.id (ringedSite S)).structureSheafMap.hom.app U ≫
        (ringedSite S).structureSheaf.obj.map ((ringedHom_idIso S).hom.app U.unop).op =
      (ringedHom (𝟙 S)).structureSheafMap.hom.app U := sorry

/-- The canonical comparison from iterated to direct small-étale base change. -/
noncomputable def ringedHom_compIso {R S T : Scheme.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (RingedSite.Hom.comp (ringedHom f) (ringedHom g)).base ≅
      (ringedHom (f ≫ g)).base :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g).symm

/-- The composition comparison intertwines the direct and iterated structure maps. -/
theorem ringedHom_compIso_compatibility {R S T : Scheme.{u}}
    (f : R ⟶ S) (g : S ⟶ T) (U : (T.Etale)ᵒᵖ) :
    (ringedHom (f ≫ g)).structureSheafMap.hom.app U ≫
        (ringedSite R).structureSheaf.obj.map ((ringedHom_compIso f g).hom.app U.unop).op =
      (RingedSite.Hom.comp (ringedHom f) (ringedHom g)).structureSheafMap.hom.app U := sorry

/-- Coherence of the native composition comparison with the unit at the target scheme.
Only the scheme category's proved identity law is transported here. -/
theorem pullbackComparison_comp_id {R S : Scheme.{u}} (f : R ⟶ S) :
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)) f (𝟙 S)).hom ≫
        Functor.whiskerRight (ringedHom_idIso S).hom (Scheme.smallEtalePullback f) ≫
        (Functor.leftUnitor (Scheme.smallEtalePullback f)).hom =
      (eqToIso (congrArg (fun k ↦ Scheme.smallEtalePullback k) (Category.comp_id f))).hom := sorry

/-- Coherence of the native composition comparison with the unit at the source scheme. -/
theorem pullbackComparison_id_comp {S T : Scheme.{u}} (f : S ⟶ T) :
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)) (𝟙 S) f).hom ≫
        Functor.whiskerLeft (Scheme.smallEtalePullback f) (ringedHom_idIso S).hom ≫
        (Functor.rightUnitor (Scheme.smallEtalePullback f)).hom =
      (eqToIso (congrArg (fun k ↦ Scheme.smallEtalePullback k) (Category.id_comp f))).hom := sorry

/-- The two canonical comparisons from direct triple base change to iterated base change
agree, after transporting the proved associativity law for scheme morphisms. -/
theorem pullbackComparison_assoc {R S T V : Scheme.{u}}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ V) :
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)) (f ≫ g) h).hom ≫
        Functor.whiskerLeft (Scheme.smallEtalePullback h) ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)) f g).hom =
      (eqToIso (congrArg (fun k ↦ Scheme.smallEtalePullback k) (Category.assoc f g h))).hom ≫
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)) f (g ≫ h)).hom ≫
        Functor.whiskerRight ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)) g h).hom (Scheme.smallEtalePullback f) ≫
        (Functor.associator (Scheme.smallEtalePullback h) (Scheme.smallEtalePullback g) (Scheme.smallEtalePullback f)).hom := sorry

end AlgebraicGeometry.Scheme.Etale.Small

namespace AlgebraicGeometry.Scheme.Zariski.Small

variable {S T : Scheme.{u}}

/-- Naturality of the fibre-product projection on small Zariski sites. -/
theorem pullbackProjection_naturality
    (f : T ⟶ S) {U V : S.smallZariskiSite} (g : U ⟶ V) :
    ((Scheme.smallZariskiPullback f).map g).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ g.left := sorry

/-- The source-scheme projection associated to small Zariski base change. -/
noncomputable def pullbackProjection (f : T ⟶ S) :
    Scheme.smallZariskiPullback f ⋙ Scheme.smallZariskiToScheme T ⟶
      Scheme.smallZariskiToScheme S where
  app U := pullback.fst U.hom f
  naturality _ _ g := pullbackProjection_naturality f g

/-- The small-Zariski projection at `U` is the projection from the fibre product. -/
theorem pullbackProjection_app (f : T ⟶ S) (U : S.smallZariskiSite) :
    (pullbackProjection f).app U = pullback.fst U.hom f := sorry

/-- The direct-image-form map on small-Zariski structure sheaves. -/
noncomputable def structureMap (f : T ⟶ S) :
    structureSheaf S ⟶
      ((Scheme.smallZariskiPullback f).sheafPushforwardContinuous RingCat.{u}
        S.smallZariskiTopology T.smallZariskiTopology).obj (structureSheaf T) :=
  Scheme.Site.structureSheafMap S.smallZariskiTopology T.smallZariskiTopology
    (Scheme.smallZariskiToScheme S) (Scheme.smallZariskiToScheme T)
    (Scheme.smallZariskiPullback f) (pullbackProjection f)
    (structurePresheaf_isSheaf S) (structurePresheaf_isSheaf T)

/-- The small-Zariski structure map is induced by the fibre-product projection on every
object. -/
theorem structureMap_app (f : T ⟶ S) (U : S.smallZariskiSiteᵒᵖ) :
    (structureMap f).hom.app U =
      RingCat.ofHom (pullback.fst U.unop.hom f).appTop.hom := rfl

/-- A scheme morphism induces a morphism of small Zariski ringed sites. -/
noncomputable def ringedHom (f : T ⟶ S) :
    RingedSite.Hom (ringedSite T) (ringedSite S) where
  base := Scheme.smallZariskiPullback f
  isMorphismOfSites := inferInstance
  structureSheafMap := structureMap f

/-- The base of the small-Zariski ringed morphism is small-Zariski base change. -/
theorem ringedHom_base (f : T ⟶ S) :
    (ringedHom f).base = Scheme.smallZariskiPullback f := rfl

/-- The structure-map component of the small-Zariski ringed morphism is pullback along the
fibre-product projection. -/
theorem ringedHom_structureSheafMap_app (f : T ⟶ S)
    (U : S.smallZariskiSiteᵒᵖ) :
    (ringedHom f).structureSheafMap.hom.app U =
      RingCat.ofHom (pullback.fst U.unop.hom f).appTop.hom := rfl

/-- The canonical identity comparison for the small Zariski pullback functor.  Its components
are lifted from the native `Over.pullbackId` cone isomorphisms to the open-immersion
morphism-property subcategory. -/
noncomputable def smallZariskiPullbackIdIso (S : Scheme.{u}) :
    Scheme.smallZariskiPullback (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun U ↦
      MorphismProperty.Over.isoMk
        ((Over.forget S).mapIso
          ((Over.pullbackId).app ((MorphismProperty.Over.forget @IsOpenImmersion ⊤ S).obj U)))
        (Over.w ((Over.pullbackId).hom.app
          ((MorphismProperty.Over.forget @IsOpenImmersion ⊤ S).obj U))))
    (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      exact congrArg (fun k ↦ (Over.forget S).map k)
        ((Over.pullbackId).hom.naturality
          ((MorphismProperty.Over.forget @IsOpenImmersion ⊤ S).map h)))

/-- The canonical unit comparison on the underlying small Zariski site. -/
noncomputable def ringedHom_idIso (S : Scheme.{u}) :
    (ringedHom (𝟙 S)).base ≅ (RingedSite.Hom.id (ringedSite S)).base :=
  smallZariskiPullbackIdIso S

/-- The unit comparison intertwines the small-Zariski structure maps. -/
theorem ringedHom_idIso_compatibility (S : Scheme.{u}) (U : (S.smallZariskiSite)ᵒᵖ) :
    (RingedSite.Hom.id (ringedSite S)).structureSheafMap.hom.app U ≫
        (ringedSite S).structureSheaf.obj.map ((ringedHom_idIso S).hom.app U.unop).op =
      (ringedHom (𝟙 S)).structureSheafMap.hom.app U := sorry

/-- The canonical comparison from iterated to direct small-Zariski base change. -/
noncomputable def ringedHom_compIso {R S T : Scheme.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (RingedSite.Hom.comp (ringedHom f) (ringedHom g)).base ≅
      (ringedHom (f ≫ g)).base :=
  (MorphismProperty.Over.pullbackComp (P := @IsOpenImmersion) (Q := ⊤) f g).symm

/-- The composition comparison intertwines the direct and iterated structure maps. -/
theorem ringedHom_compIso_compatibility {R S T : Scheme.{u}}
    (f : R ⟶ S) (g : S ⟶ T) (U : (T.smallZariskiSite)ᵒᵖ) :
    (ringedHom (f ≫ g)).structureSheafMap.hom.app U ≫
        (ringedSite R).structureSheaf.obj.map ((ringedHom_compIso f g).hom.app U.unop).op =
      (RingedSite.Hom.comp (ringedHom f) (ringedHom g)).structureSheafMap.hom.app U := sorry

/-- Coherence of the native composition comparison with the unit at the target scheme.
Only the scheme category's proved identity law is transported here. -/
theorem pullbackComparison_comp_id {R S : Scheme.{u}} (f : R ⟶ S) :
    ((MorphismProperty.Over.pullbackComp (P := @IsOpenImmersion) (Q := ⊤)) f (𝟙 S)).hom ≫
        Functor.whiskerRight (ringedHom_idIso S).hom (Scheme.smallZariskiPullback f) ≫
        (Functor.leftUnitor (Scheme.smallZariskiPullback f)).hom =
      (eqToIso (congrArg (fun k ↦ Scheme.smallZariskiPullback k) (Category.comp_id f))).hom := sorry

/-- Coherence of the native composition comparison with the unit at the source scheme. -/
theorem pullbackComparison_id_comp {S T : Scheme.{u}} (f : S ⟶ T) :
    ((MorphismProperty.Over.pullbackComp (P := @IsOpenImmersion) (Q := ⊤)) (𝟙 S) f).hom ≫
        Functor.whiskerLeft (Scheme.smallZariskiPullback f) (ringedHom_idIso S).hom ≫
        (Functor.rightUnitor (Scheme.smallZariskiPullback f)).hom =
      (eqToIso (congrArg (fun k ↦ Scheme.smallZariskiPullback k) (Category.id_comp f))).hom := sorry

/-- The two canonical comparisons from direct triple base change to iterated base change
agree, after transporting the proved associativity law for scheme morphisms. -/
theorem pullbackComparison_assoc {R S T V : Scheme.{u}}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ V) :
    ((MorphismProperty.Over.pullbackComp (P := @IsOpenImmersion) (Q := ⊤)) (f ≫ g) h).hom ≫
        Functor.whiskerLeft (Scheme.smallZariskiPullback h) ((MorphismProperty.Over.pullbackComp (P := @IsOpenImmersion) (Q := ⊤)) f g).hom =
      (eqToIso (congrArg (fun k ↦ Scheme.smallZariskiPullback k) (Category.assoc f g h))).hom ≫
        ((MorphismProperty.Over.pullbackComp (P := @IsOpenImmersion) (Q := ⊤)) f (g ≫ h)).hom ≫
        Functor.whiskerRight ((MorphismProperty.Over.pullbackComp (P := @IsOpenImmersion) (Q := ⊤)) g h).hom (Scheme.smallZariskiPullback f) ≫
        (Functor.associator (Scheme.smallZariskiPullback h) (Scheme.smallZariskiPullback g) (Scheme.smallZariskiPullback f)).hom := sorry

end AlgebraicGeometry.Scheme.Zariski.Small
