module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Adjunction.Unique
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityChart

/-!
# Restriction of modules along étale morphisms of algebraic spaces

For an étale morphism `f : X ⟶ Y`, restriction of `𝒪_Y`-modules along the site functor
`j = etaleRestriction f` is the sheaf of modules `𝒢|_{X_étale}` with sections over `U` equal
to sections of `𝒢` over `jU`. A reducible postcomposition carrier supplies those sections
definitionally and is identified with `etaleRestriction` by `restrictPostcomposeIso`.
Restriction is isomorphic to module pullback `f^*` and, on underlying sheaves, to
`etaleRestrictionSheaf` and hence to `f_small⁻¹`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule RingedSite.ToposHom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Postcomposition of an étale morphism from a scheme with an étale morphism of algebraic
spaces remains étale. -/
instance etale_comp_hom (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    Etale (U.hom ≫ f) :=
  @Etale.etale_comp S _ X U.hom Y f U.prop ‹_›

/-- Reducible postcomposition carrier of `etaleRestriction`, sending `φ : U ⟶ X` to
`φ ≫ f : U ⟶ Y` with definitional `.left`. -/
def restrictPostcompose (f : X ⟶ Y) [Etale f] :
    smallEtaleSite X ⥤ smallEtaleSite Y where
  obj U := MorphismProperty.CostructuredArrow.mk ⊤ (U.hom ≫ f) (etale_comp_hom f U)
  map {_ _} h := MorphismProperty.CostructuredArrow.homMk h.left trivial (by
    change (ofOverFunctor S).map h.left ≫ (_ ≫ f) = _ ≫ f
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun k ↦ k ≫ f) (smallEtaleSite.w h)))
  map_id := fun _ ↦ MorphismProperty.CostructuredArrow.Hom.ext rfl
  map_comp := fun _ _ ↦ MorphismProperty.CostructuredArrow.Hom.ext rfl

/-- On objects, `restrictPostcompose f` postcomposes the structure morphism with `f`. -/
@[simp]
theorem restrictPostcompose_obj (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    (restrictPostcompose f).obj U =
      MorphismProperty.CostructuredArrow.mk ⊤ (U.hom ≫ f) (etale_comp_hom f U) :=
  rfl

/-- Postcomposition with `f` does not change the underlying object of `Over S`. -/
@[simp]
theorem restrictPostcompose_obj_left (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    ((restrictPostcompose f).obj U).left = U.left :=
  rfl

/-- The reducible postcomposition carrier is continuous for the small étale topologies. -/
instance restrictPostcompose_isContinuous (f : X ⟶ Y) [Etale f] :
    (restrictPostcompose f).IsContinuous (smallEtaleTopology X) (smallEtaleTopology Y) :=
  etaleRestriction_isContinuous f

/-- The reducible postcomposition carrier is cocontinuous for the small étale topologies. -/
instance restrictPostcompose_isCocontinuous (f : X ⟶ Y) [Etale f] :
    (restrictPostcompose f).IsCocontinuous (smallEtaleTopology X) (smallEtaleTopology Y) :=
  etaleRestriction_isCocontinuous f

/-- Identity-on-left comparison from the reducible postcomposition carrier to
`etaleRestriction`. Components are `CostructuredArrow.homMk` of `𝟙`. -/
def restrictPostcomposeIso (f : X ⟶ Y) [Etale f] :
    restrictPostcompose f ≅ etaleRestriction f :=
  NatIso.ofComponents
    (fun U ↦
      { hom := MorphismProperty.CostructuredArrow.homMk (𝟙 _) trivial (by
          change yoneda.map (𝟙 U.left) ≫ (U.hom ≫ f) = U.hom ≫ f
          exact (congrArg (fun k ↦ k ≫ (U.hom ≫ f)) (yoneda.map_id U.left)).trans
            (Category.id_comp _))
        inv := MorphismProperty.CostructuredArrow.homMk (𝟙 _) trivial (by
          change yoneda.map (𝟙 U.left) ≫ (U.hom ≫ f) = U.hom ≫ f
          exact (congrArg (fun k ↦ k ≫ (U.hom ≫ f)) (yoneda.map_id U.left)).trans
            (Category.id_comp _))
        hom_inv_id := by
          apply MorphismProperty.CostructuredArrow.Hom.ext
          change (𝟙 U.left) ≫ (𝟙 U.left) = 𝟙 U.left
          exact Category.id_comp _
        inv_hom_id := by
          apply MorphismProperty.CostructuredArrow.Hom.ext
          change (𝟙 U.left) ≫ (𝟙 U.left) = 𝟙 U.left
          exact Category.id_comp _ })
    (by
      intro U V h
      apply MorphismProperty.CostructuredArrow.Hom.ext
      change h.left ≫ 𝟙 _ = 𝟙 _ ≫ h.left
      simp)

/-- The forward component of `restrictPostcomposeIso` retains the identity on underlying
schemes over `S`. -/
@[simp]
theorem restrictPostcomposeIso_hom_app_left (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    ((restrictPostcomposeIso f).hom.app U).left = 𝟙 _ :=
  rfl

/-- The identity-on-sections comparison `𝒪_X ⟶ j_small⁻¹ 𝒪_Y` for an étale morphism
`f : X ⟶ Y`. -/
def restrictStructureMap (f : X ⟶ Y) [Etale f] :
    structureSheaf X ⟶
      ((restrictPostcompose f).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (smallEtaleTopology Y)).obj (structureSheaf Y) :=
  ⟨{ app := fun _ ↦ 𝟙 _
     naturality := by
       intro U V h
       change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
       simp only [Category.comp_id, Category.id_comp]
       rfl }⟩

/-- The structure comparison of étale restriction is the identity on sections. -/
@[simp]
theorem restrictStructureMap_app (f : X ⟶ Y) [Etale f] (U : (smallEtaleSite X)ᵒᵖ) :
    (restrictStructureMap f).hom.app U = 𝟙 _ :=
  rfl

/-- Inverse of `restrictStructureMap`: identity on sections. -/
def restrictStructureMapInv (f : X ⟶ Y) [Etale f] :
    ((restrictPostcompose f).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (smallEtaleTopology Y)).obj (structureSheaf Y) ⟶
      structureSheaf X :=
  ⟨{ app := fun _ ↦ 𝟙 _
     naturality := by
       intro U V h
       change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
       simp only [Category.comp_id, Category.id_comp]
       rfl }⟩

/-- The two identity-on-sections comparisons compose to the identity of `𝒪_X`. -/
theorem restrictStructureMap_hom_inv_id (f : X ⟶ Y) [Etale f] :
    restrictStructureMap f ≫ restrictStructureMapInv f = 𝟙 (structureSheaf X) := by
  ext U x
  rfl

/-- The two identity-on-sections comparisons compose to the identity of `j_small⁻¹ 𝒪_Y`. -/
theorem restrictStructureMap_inv_hom_id (f : X ⟶ Y) [Etale f] :
    restrictStructureMapInv f ≫ restrictStructureMap f =
      𝟙 (((restrictPostcompose f).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (smallEtaleTopology Y)).obj (structureSheaf Y)) := by
  ext U x
  rfl

/-- The identification `j_small⁻¹ 𝒪_Y = 𝒪_X` as sheaves of rings, given by identity on
sections. -/
def restrictStructureIso (f : X ⟶ Y) [Etale f] :
    structureSheaf X ≅
      ((restrictPostcompose f).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (smallEtaleTopology Y)).obj (structureSheaf Y) where
  hom := restrictStructureMap f
  inv := restrictStructureMapInv f
  hom_inv_id := restrictStructureMap_hom_inv_id f
  inv_hom_id := restrictStructureMap_inv_hom_id f

/-- Restriction of sheaves of modules along an étale morphism of algebraic spaces. This is
isomorphic to `pullback` (see `restrictFunctorIsoPullback`) but has better definitional
behaviour on sections. -/
def restrictFunctor (f : X ⟶ Y) [Etale f] : Y.Modules ⥤ X.Modules :=
  SheafOfModules.pushforward (restrictStructureMap f)

/-- The restriction of a sheaf of modules along an étale morphism of algebraic spaces. -/
abbrev restrict (𝒢 : Y.Modules) (f : X ⟶ Y) [Etale f] : X.Modules :=
  (restrictFunctor f).obj 𝒢

/-- Objectwise, étale restriction is evaluation of `restrictFunctor`. -/
theorem restrict_obj (𝒢 : Y.Modules) (f : X ⟶ Y) [Etale f] :
    restrict 𝒢 f = (restrictFunctor f).obj 𝒢 :=
  rfl

/-- Objectwise, `restrictFunctor` evaluates to `restrict`. -/
theorem restrictFunctor_obj (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules) :
    (restrictFunctor f).obj 𝒢 = restrict 𝒢 f :=
  rfl

/-- Sections of `restrict 𝒢 f` over `U` identify with sections of `𝒢` over `jU`. -/
def restrictAppIso (𝒢 : Y.Modules) (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    (restrict 𝒢 f).val.obj (op U) ≅ 𝒢.val.obj (op ((restrictPostcompose f).obj U)) :=
  Iso.refl _

/-- The morphism `jU ⟶ V` in `Y_étale` associated to an `f`-square. -/
def restrictPostcomposeHomOfSquare (f : X ⟶ Y) [Etale f] (sq : EtaleSquare f) :
    (restrictPostcompose f).obj sq.left ⟶ sq.right :=
  MorphismProperty.CostructuredArrow.homMk sq.map trivial sq.w.symm

/-- The underlying scheme morphism of `restrictPostcomposeHomOfSquare` is the square edge. -/
@[simp]
theorem restrictPostcomposeHomOfSquare_left (f : X ⟶ Y) [Etale f] (sq : EtaleSquare f) :
    (restrictPostcomposeHomOfSquare f sq).left = sq.map :=
  rfl

/-- The Ran diagram of an `X`-module at the fibre product `X ×_Y V`. -/
abbrev restrictAdjunctionRanDiagram (f : X ⟶ Y) [Etale f] (M : X.Modules)
    (V : smallEtaleSite Y) :
    StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op ⥤ Type u :=
  StructuredArrow.proj (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op ⋙
    ((ToInternal.underlying (structureSheaf X)).obj M).obj

/-- The Ran diagram of a module sheaf has a limit, as a pointwise right Kan extension along
the small étale inclusion. -/
instance restrictAdjunctionRanDiagram_hasLimit (f : X ⟶ Y) [Etale f] (M : X.Modules)
    (V : smallEtaleSite Y) : HasLimit (restrictAdjunctionRanDiagram f M V) :=
  EtaleTopos.allChartHasLimit X ((ToInternal.underlying (structureSheaf X)).obj M)
    ((etaleBaseChange f).obj V)

/-- The Ran diagram is precomposition of the underlying type-valued sheaf with the structured
arrow projection. -/
theorem restrictAdjunctionRanDiagram_eq (f : X ⟶ Y) [Etale f] (M : X.Modules)
    (V : smallEtaleSite Y) :
    restrictAdjunctionRanDiagram f M V =
      StructuredArrow.proj (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op ⋙
        ((ToInternal.underlying (structureSheaf X)).obj M).obj :=
  rfl

/-- The Type-level restriction map `𝒢(V) ⟶ 𝒢(jU)` of an étale square. -/
def restrictAdjunctionUnitConeπ₀ (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules)
    (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (x : 𝒢.val.obj (op V)) :
    𝒢.val.obj (op ((restrictPostcompose f).obj (etaleSquareOfArrow f V a).left)) :=
  (𝒢.val.presheaf.map
    (op (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a)))).hom x

/-- Reinterpret `𝒢(jU)` as a section of the restricted module over `U`. -/
def restrictAdjunctionUnitConeπ (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules)
    (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op) :
    ((ToInternal.underlying (structureSheaf Y)).obj 𝒢).obj.obj (op V) ⟶
      (restrictAdjunctionRanDiagram f (restrict 𝒢 f) V).obj a :=
  ↾fun x ↦
    (ToInternal.sectionEquiv (structureSheaf X) (restrict 𝒢 f) a.right).symm
      ((restrictAppIso 𝒢 f a.right.unop).inv.hom
        (restrictAdjunctionUnitConeπ₀ f 𝒢 V a
          (ToInternal.sectionEquiv (structureSheaf Y) 𝒢 (op V) x)))

/-- The chart projection of the unit cone retains both section transports explicitly. -/
theorem restrictAdjunctionUnitConeπ_apply (f : X ⟶ Y) [Etale f] (G : Y.Modules)
    (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (x : ((ToInternal.underlying (structureSheaf Y)).obj G).obj.obj (op V)) :
    restrictAdjunctionUnitConeπ f G V a x =
      (ToInternal.sectionEquiv (structureSheaf X) (restrict G f) a.right).symm
        ((restrictAppIso G f a.right.unop).inv.hom
          (restrictAdjunctionUnitConeπ₀ f G V a
            (ToInternal.sectionEquiv (structureSheaf Y) G (op V) x))) :=
  rfl

/-- The section maps attached to étale squares commute with morphisms of charts. -/
theorem restrictAdjunctionSquare_map (f : X ⟶ Y) [Etale f] (V : smallEtaleSite Y)
    {a b : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op}
    (g : a ⟶ b) :
    (restrictPostcompose f).map g.right.unop ≫
        restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a) =
      restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V b) := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  change (yoneda.obj V.left).map g.right.unop.left.op
      (yonedaEquiv (a.hom.unop.left ≫ etaleBaseChangeSnd f V)) =
    yonedaEquiv (b.hom.unop.left ≫ etaleBaseChangeSnd f V)
  rw [yonedaEquiv_naturality, ← Category.assoc]
  have hw := congrArg (fun k ↦ k.unop.left) g.w
  change yoneda.map g.right.unop.left ≫ a.hom.unop.left = b.hom.unop.left at hw
  rw [hw]
  rfl

/-- The cone of restriction maps `𝒢(V) ⟶ 𝒢(jU)` presenting the unit at `V`. -/
def restrictAdjunctionUnitCone (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules)
    (V : smallEtaleSite Y) : Cone (restrictAdjunctionRanDiagram f (restrict 𝒢 f) V) where
  pt := ((ToInternal.underlying (structureSheaf Y)).obj 𝒢).obj.obj (op V)
  π :=
    { app := fun a ↦ restrictAdjunctionUnitConeπ f 𝒢 V a
      naturality := by
        intro a b g
        let F := ((ToInternal.underlying (structureSheaf Y)).obj 𝒢).obj
        change 𝟙 _ ≫ F.map (op (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V b))) =
          F.map (op (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a))) ≫
            F.map (op ((restrictPostcompose f).map g.right.unop))
        simpa only [Category.id_comp, Functor.map_comp, op_comp] using!
          congrArg (fun k ↦ F.map k.op) (restrictAdjunctionSquare_map f V g).symm }

/-- The graph morphism `U ⟶ X ×_Y jU` of a scheme étale over `X`. -/
def restrictGraph (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    ofOver U.left ⟶ etaleBaseChangeSpace f ((restrictPostcompose f).obj U) :=
  pullback.lift (f := homFunctor f)
    (g := homFunctor ((restrictPostcompose f).obj U).hom)
    (U.hom : (ofOver U.left).functorOfPoints ⟶ X.functorOfPoints)
    (𝟙 (ofOver U.left).functorOfPoints) rfl

/-- The first projection of `restrictGraph` is the structure morphism of `U`. -/
theorem restrictGraph_fst (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    restrictGraph f U ≫ etaleBaseChangeHom f ((restrictPostcompose f).obj U) = U.hom :=
  pullback.lift_fst (f := homFunctor f)
    (g := homFunctor ((restrictPostcompose f).obj U).hom) _ _ _

/-- The graph of `U` as a morphism over `X` in the spaces étale site. -/
def restrictGraphOver (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    (smallEtaleToSpaces X).obj U ⟶
      (etaleBaseChange f).obj ((restrictPostcompose f).obj U) :=
  MorphismProperty.Over.homMk (restrictGraph f U) (restrictGraph_fst f U)

/-- The graph of `U` as a structured arrow for the Ran diagram at `X ×_Y jU`. -/
def restrictGraphArrow (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    StructuredArrow (op ((etaleBaseChange f).obj ((restrictPostcompose f).obj U)))
      (smallEtaleToSpaces X).op :=
  StructuredArrow.mk (op (restrictGraphOver f U))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of Type-valued direct-image graph evaluation. -/
theorem restrictGraphOver_typePushforward_naturality (f : X ⟶ Y) [Etale f]
    {Q N : Sheaf (smallEtaleTopology X) (Type u)} (k : Q ⟶ N)
    (U : smallEtaleSite X) :
    ((typePushforward f).map k).hom.app
        (op ((restrictPostcompose f).obj U)) ≫
      (((typePushforwardFactor f).hom.app N).hom.app
        (op ((restrictPostcompose f).obj U)) ≫
        EtaleTopos.extensionEvaluation X N
          (restrictGraphOver f U ≫
            (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app
              ((restrictPostcompose f).obj U))) =
    (((typePushforwardFactor f).hom.app Q).hom.app
      (op ((restrictPostcompose f).obj U)) ≫
      EtaleTopos.extensionEvaluation X Q
        (restrictGraphOver f U ≫
          (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app
            ((restrictPostcompose f).obj U))) ≫ k.hom.app (op U) := by
  let j := (restrictPostcompose f).obj U
  let q := (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app j
  let a := restrictGraphOver f U ≫ q
  have hn := congrArg (fun t ↦ t.hom.app (op j))
    ((typePushforwardFactor f).hom.naturality k)
  have he := EtaleTopos.extensionEvaluation_naturality X k a
  change ((typePushforward f).map k).hom.app (op j) ≫
      ((typePushforwardFactor f).hom.app N).hom.app (op j) ≫
        EtaleTopos.extensionEvaluation X N a =
    ((typePushforwardFactor f).hom.app Q).hom.app (op j) ≫
      EtaleTopos.extensionEvaluation X Q a ≫ k.hom.app (op U)
  change ((typePushforward f).map k).hom.app (op j) ≫
      ((typePushforwardFactor f).hom.app N).hom.app (op j) =
    ((typePushforwardFactor f).hom.app Q).hom.app (op j) ≫
      ((EtaleTopos.extension X).map k).hom.app
        (op ((spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj j))) at hn
  calc
    _ = (((typePushforwardFactor f).hom.app Q).hom.app (op j) ≫
        ((EtaleTopos.extension X).map k).hom.app
          (op ((spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj j)))) ≫
        EtaleTopos.extensionEvaluation X N a := by
      rw [← Category.assoc, hn]
    _ = ((typePushforwardFactor f).hom.app Q).hom.app (op j) ≫
        (((EtaleTopos.extension X).map k).hom.app
          (op ((spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj j))) ≫
          EtaleTopos.extensionEvaluation X N a) := Category.assoc _ _ _
    _ = ((typePushforwardFactor f).hom.app Q).hom.app (op j) ≫
        (EtaleTopos.extensionEvaluation X Q a ≫ k.hom.app (op U)) := by
      exact congrArg (fun t ↦ ((typePushforwardFactor f).hom.app Q).hom.app (op j) ≫ t) he
    _ = _ := (Category.assoc _ _ _).symm

/-- Restrict the cone of actual étale-square section maps to the explicit small chart family. -/
def restrictAdjunctionSmallCone (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules)
    (V : smallEtaleSite Y) :
    Cone (StructuredArrow.proj (op ((etaleBaseChange f).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op ⋙
      ((EtaleTopos.smallEquivalence X).functor.obj
        ((ToInternal.underlying (structureSheaf X)).obj (restrict 𝒢 f))).obj) where
  pt := ((ToInternal.underlying (structureSheaf Y)).obj 𝒢).obj.obj (op V)
  π :=
    { app := fun a ↦ restrictAdjunctionUnitConeπ f 𝒢 V
        (StructuredArrow.mk (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) a.hom)
      naturality := by
        intro a b g
        let a' : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op :=
          StructuredArrow.mk (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) a.hom
        let b' : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op :=
          StructuredArrow.mk (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj b.right.unop)) b.hom
        let g' : a' ⟶ b' :=
          StructuredArrow.homMk ((SmallEtale.AtlasCharts.inclusion X).op.map g.right) g.w
        exact (restrictAdjunctionUnitCone f 𝒢 V).π.naturality g' }

/-- The Type-level unit component `𝒢(V) ⟶ f_*(𝒢|_{X_étale})(V)`. -/
def restrictAdjunctionUnitAppType (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules)
    (V : (smallEtaleSite Y)ᵒᵖ) :
    ((ToInternal.underlying (structureSheaf Y)).obj 𝒢).obj.obj V ⟶
      ((ToInternal.underlying (structureSheaf Y)).obj
          ((pushforward f).obj ((restrictFunctor f).obj 𝒢))).obj.obj V :=
  (limit.lift _ (restrictAdjunctionSmallCone f 𝒢 V.unop) ≫
      ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence X).functor.obj
          ((ToInternal.underlying (structureSheaf X)).obj (restrict 𝒢 f))).obj
        (op ((etaleBaseChange f).obj V.unop))).inv) ≫
    ((ModulePushforward.forgetIso (ringedToposHom f)).inv.app
      ((restrictFunctor f).obj 𝒢)).hom.app V

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of an extended sheaf on a scheme chart is natural in the sheaf. -/
theorem restrictExtensionEvaluation_naturality
    {M N : Sheaf (smallEtaleTopology X) (Type u)} (h : M ⟶ N)
    {W : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) :
    ((EtaleTopos.extension X).map h).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation X N a =
      EtaleTopos.extensionEvaluation X M a ≫ h.hom.app (op U) := by
  exact EtaleTopos.extensionEvaluation_naturality X h a

set_option backward.isDefEq.respectTransparency false in
/-- Type-sheaf naturality on the canonical graph chart.  The map `k` is an
arbitrary morphism of Type-valued sheaves; no module structure is involved. -/
theorem restrictGraphOver_type_naturality (f : X ⟶ Y) [Etale f]
    {Q N : Sheaf (smallEtaleTopology X) (Type u)} (k : Q ⟶ N)
    (U : smallEtaleSite X) :
    ((EtaleTopos.extension X).map k).hom.app
        (op ((etaleBaseChange f).obj ((restrictPostcompose f).obj U))) ≫
      EtaleTopos.extensionEvaluation X N (restrictGraphOver f U) =
    EtaleTopos.extensionEvaluation X Q (restrictGraphOver f U) ≫
      k.hom.app (op U) := by
  exact restrictExtensionEvaluation_naturality k (restrictGraphOver f U)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation transports along an equality of the composite chart arrow. -/
theorem restrictExtensionEvaluation_comp_eq (Q : Sheaf (smallEtaleTopology X) (Type u))
    {W W' : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) (d : W ⟶ W')
    (c : (smallEtaleToSpaces X).obj U ⟶ W') (h : a ≫ d = c) :
    EtaleTopos.extensionEvaluation X Q c =
      ((EtaleTopos.extension X).obj Q).obj.map d.op ≫
        EtaleTopos.extensionEvaluation X Q a := by
  rw [← h]
  exact EtaleTopos.extensionEvaluation_comp X Q a d

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation transports along an `eqToHom` on the target chart. -/
theorem restrictExtensionEvaluation_eqToHom (Q : Sheaf (smallEtaleTopology X) (Type u))
    {W W' : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) (h : W = W') :
    EtaleTopos.extensionEvaluation X Q (a ≫ eqToHom h) =
      ((EtaleTopos.extension X).obj Q).obj.map (eqToHom h).op ≫
        EtaleTopos.extensionEvaluation X Q a := by
  exact EtaleTopos.extensionEvaluation_comp X Q a (eqToHom h)

/-- Module morphisms are determined by their underlying functions on sections. -/
theorem restrict_hom_ext {M N : X.Modules} {h k : M ⟶ N}
    (he : ∀ U, ((ToInternal.underlying (structureSheaf X)).map h).hom.app U =
      ((ToInternal.underlying (structureSheaf X)).map k).hom.app U) : h = k := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact CategoryTheory.congr_fun (he U) x

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The universal lift of the unit cone is natural in the module. -/
theorem restrictAdjunctionUnitLift_naturality (f : X ⟶ Y) [Etale f]
    {G H : Y.Modules} (h : G ⟶ H) (V : smallEtaleSite Y) :
    ((ToInternal.underlying (structureSheaf Y)).map h).hom.app (op V) ≫
        EtaleTopos.allChartLift X
          ((ToInternal.underlying (structureSheaf X)).obj (restrict H f))
          ((etaleBaseChange f).obj V) (restrictAdjunctionUnitCone f H V) =
      EtaleTopos.allChartLift X
          ((ToInternal.underlying (structureSheaf X)).obj (restrict G f))
          ((etaleBaseChange f).obj V) (restrictAdjunctionUnitCone f G V) ≫
        ((EtaleTopos.extension X).map
          ((ToInternal.underlying (structureSheaf X)).map ((restrictFunctor f).map h))).hom.app
          (op ((etaleBaseChange f).obj V)) := by
  let GX := (ToInternal.underlying (structureSheaf X)).obj (restrict G f)
  let HX := (ToInternal.underlying (structureSheaf X)).obj (restrict H f)
  let hX := (ToInternal.underlying (structureSheaf X)).map ((restrictFunctor f).map h)
  let hY := (ToInternal.underlying (structureSheaf Y)).map h
  let W := (etaleBaseChange f).obj V
  let lG := EtaleTopos.allChartLift X GX W (restrictAdjunctionUnitCone f G V)
  let lH := EtaleTopos.allChartLift X HX W (restrictAdjunctionUnitCone f H V)
  apply (EtaleTopos.allChartIsLimit X HX W).hom_ext
  intro a
  have fG := (EtaleTopos.allChartIsLimit X GX W).fac (restrictAdjunctionUnitCone f G V) a
  have fH := (EtaleTopos.allChartIsLimit X HX W).fac (restrictAdjunctionUnitCone f H V) a
  change lG ≫ EtaleTopos.extensionEvaluation X GX a.hom.unop =
    restrictAdjunctionUnitConeπ f G V a at fG
  change lH ≫ EtaleTopos.extensionEvaluation X HX a.hom.unop =
    restrictAdjunctionUnitConeπ f H V a at fH
  change (hY.hom.app (op V) ≫ lH) ≫ EtaleTopos.extensionEvaluation X HX a.hom.unop =
    (lG ≫ ((EtaleTopos.extension X).map hX).hom.app (op W)) ≫
      EtaleTopos.extensionEvaluation X HX a.hom.unop
  calc
    _ = hY.hom.app (op V) ≫ restrictAdjunctionUnitConeπ f H V a := by
      rw [Category.assoc, fH]
    _ = restrictAdjunctionUnitConeπ f G V a ≫ hX.hom.app a.right := by
      exact (hY.hom.naturality
        (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a)).op).symm
    _ = _ := by
      rw [Category.assoc, restrictExtensionEvaluation_naturality, ← Category.assoc, fG]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise restriction–pushforward unit is natural in the module. -/
theorem restrictAdjunctionUnitAppType_naturality (f : X ⟶ Y) [Etale f] {G H : Y.Modules} (h : G ⟶ H)
    (V : (smallEtaleSite Y)ᵒᵖ) :
    ((ToInternal.underlying (structureSheaf Y)).map h).hom.app V ≫
        restrictAdjunctionUnitAppType f H V =
      restrictAdjunctionUnitAppType f G V ≫
        ((ToInternal.underlying (structureSheaf Y)).map
          ((pushforward f).map ((restrictFunctor f).map h))).hom.app V := by
  let GX := (ToInternal.underlying (structureSheaf X)).obj (restrict G f)
  let HX := (ToInternal.underlying (structureSheaf X)).obj (restrict H f)
  let hX := (ToInternal.underlying (structureSheaf X)).map ((restrictFunctor f).map h)
  let W := (etaleBaseChange f).obj V.unop
  let lG := EtaleTopos.allChartLift X GX W (restrictAdjunctionUnitCone f G V.unop)
  let lH := EtaleTopos.allChartLift X HX W (restrictAdjunctionUnitCone f H V.unop)
  let e := ModulePushforward.forgetIso (ringedToposHom f)
  have he := congrArg (fun k ↦ k.hom.app V) (e.inv.naturality ((restrictFunctor f).map h))
  change ((EtaleTopos.extension X).map hX).hom.app (op W) ≫
      (e.inv.app (restrict H f)).hom.app V =
    (e.inv.app (restrict G f)).hom.app V ≫
      ((ToInternal.underlying (structureSheaf Y)).map
        ((pushforward f).map ((restrictFunctor f).map h))).hom.app V at he
  change _ ≫ (lH ≫ (e.inv.app (restrict H f)).hom.app V) =
    (lG ≫ (e.inv.app (restrict G f)).hom.app V) ≫ _
  rw [← Category.assoc, restrictAdjunctionUnitLift_naturality f h V.unop, Category.assoc, he, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The target-chart edge of an étale square commutes with changing the target chart. -/
theorem restrictPostcomposeHomOfSquare_reindex (f : X ⟶ Y) [Etale f] {V W : smallEtaleSite Y} (g : V ⟶ W)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op) :
    restrictPostcomposeHomOfSquare f
        (etaleSquareOfArrow f W
          (StructuredArrow.mk (Y := a.right)
            (op (a.hom.unop ≫ (etaleBaseChange f).map g)))) =
      restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a) ≫ g := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  change yonedaEquiv
      ((a.hom.unop.left : yoneda.obj a.right.unop.left ⟶
          Limits.pullback (homFunctor f) (homFunctor V.hom)) ≫
        etaleBaseChangeMapNat f g ≫ pullback.snd (homFunctor f) (homFunctor W.hom)) =
    yonedaEquiv (a.hom.unop.left ≫ etaleBaseChangeSnd f V) ≫ g.left
  have hs : etaleBaseChangeMapNat f g ≫
      pullback.snd (homFunctor f) (homFunctor W.hom) =
    pullback.snd (homFunctor f) (homFunctor V.hom) ≫ yoneda.map g.left :=
    pullback.lift_snd _ _ _
  calc
    _ = yonedaEquiv ((a.hom.unop.left : yoneda.obj a.right.unop.left ⟶
          Limits.pullback (homFunctor f) (homFunctor V.hom)) ≫
        pullback.snd (homFunctor f) (homFunctor V.hom) ≫ yoneda.map g.left) :=
      congrArg (fun k ↦ yonedaEquiv (a.hom.unop.left ≫ k)) hs
    _ = _ := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The universal lift of the unit cone commutes with restriction on the target site. -/
theorem restrictAdjunctionUnitLift_naturality_site (f : X ⟶ Y) [Etale f] (G : Y.Modules)
    {V W : smallEtaleSite Y} (g : V ⟶ W) :
    ((ToInternal.underlying (structureSheaf Y)).obj G).obj.map g.op ≫
        EtaleTopos.allChartLift X
          ((ToInternal.underlying (structureSheaf X)).obj (restrict G f))
          ((etaleBaseChange f).obj V) (restrictAdjunctionUnitCone f G V) =
      EtaleTopos.allChartLift X
          ((ToInternal.underlying (structureSheaf X)).obj (restrict G f))
          ((etaleBaseChange f).obj W) (restrictAdjunctionUnitCone f G W) ≫
        ((EtaleTopos.extension X).obj
          ((ToInternal.underlying (structureSheaf X)).obj (restrict G f))).obj.map
          ((etaleBaseChange f).map g).op := by
  let Q := (ToInternal.underlying (structureSheaf X)).obj (restrict G f)
  let E := ((EtaleTopos.extension X).obj Q).obj
  let F := ((ToInternal.underlying (structureSheaf Y)).obj G).obj
  let lV := EtaleTopos.allChartLift X Q ((etaleBaseChange f).obj V) (restrictAdjunctionUnitCone f G V)
  let lW := EtaleTopos.allChartLift X Q ((etaleBaseChange f).obj W) (restrictAdjunctionUnitCone f G W)
  apply (EtaleTopos.allChartIsLimit X Q ((etaleBaseChange f).obj V)).hom_ext
  intro a
  let a' : StructuredArrow (op ((etaleBaseChange f).obj W)) (smallEtaleToSpaces X).op :=
    StructuredArrow.mk (Y := a.right) (op (a.hom.unop ≫ (etaleBaseChange f).map g))
  have fV := (EtaleTopos.allChartIsLimit X Q ((etaleBaseChange f).obj V)).fac
    (restrictAdjunctionUnitCone f G V) a
  have fW := (EtaleTopos.allChartIsLimit X Q ((etaleBaseChange f).obj W)).fac
    (restrictAdjunctionUnitCone f G W) a'
  change lV ≫ EtaleTopos.extensionEvaluation X Q a.hom.unop = restrictAdjunctionUnitConeπ f G V a at fV
  change lW ≫ EtaleTopos.extensionEvaluation X Q a'.hom.unop = restrictAdjunctionUnitConeπ f G W a' at fW
  have ev : E.map ((etaleBaseChange f).map g).op ≫
      EtaleTopos.extensionEvaluation X Q a.hom.unop =
    EtaleTopos.extensionEvaluation X Q a'.hom.unop := by
    change E.map ((etaleBaseChange f).map g).op ≫
        (E.map a.hom.unop.op ≫
          ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom.app a.right) =
      E.map (a.hom.unop ≫ (etaleBaseChange f).map g).op ≫
        ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom.app a.right
    simp only [op_comp, Functor.map_comp, Category.assoc]
  change (F.map g.op ≫ lV) ≫ EtaleTopos.extensionEvaluation X Q a.hom.unop =
    (lW ≫ E.map ((etaleBaseChange f).map g).op) ≫ EtaleTopos.extensionEvaluation X Q a.hom.unop
  calc
    _ = F.map g.op ≫ restrictAdjunctionUnitConeπ f G V a := by rw [Category.assoc, fV]
    _ = restrictAdjunctionUnitConeπ f G W a' := by
      change F.map g.op ≫ F.map (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a)).op =
        F.map (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f W a')).op
      rw [← F.map_comp, ← op_comp, ← restrictPostcomposeHomOfSquare_reindex f g a]
    _ = _ := by rw [Category.assoc, ev, fW]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The sectionwise unit commutes with restriction along target-chart morphisms. -/
theorem restrictAdjunctionUnitAppType_naturality_site (f : X ⟶ Y) [Etale f] (G : Y.Modules) {V W : smallEtaleSite Y} (g : V ⟶ W) :
    ((ToInternal.underlying (structureSheaf Y)).obj G).obj.map g.op ≫
        restrictAdjunctionUnitAppType f G (op V) =
      restrictAdjunctionUnitAppType f G (op W) ≫
        ((ToInternal.underlying (structureSheaf Y)).obj
          ((pushforward f).obj (restrict G f))).obj.map g.op := by
  let Q := (ToInternal.underlying (structureSheaf X)).obj (restrict G f)
  let E := ((EtaleTopos.extension X).obj Q).obj
  let lV := EtaleTopos.allChartLift X Q ((etaleBaseChange f).obj V) (restrictAdjunctionUnitCone f G V)
  let lW := EtaleTopos.allChartLift X Q ((etaleBaseChange f).obj W) (restrictAdjunctionUnitCone f G W)
  let e := ((ModulePushforward.forgetIso (ringedToposHom f)).inv.app (restrict G f)).hom
  have he := e.naturality g.op
  change E.map ((etaleBaseChange f).map g).op ≫ e.app (op V) =
    e.app (op W) ≫ ((ToInternal.underlying (structureSheaf Y)).obj
      ((pushforward f).obj (restrict G f))).obj.map g.op at he
  change _ ≫ (lV ≫ e.app (op V)) = (lW ≫ e.app (op W)) ≫ _
  rw [← Category.assoc, restrictAdjunctionUnitLift_naturality_site f G g, Category.assoc, he, ← Category.assoc]

/-- The underlying type-valued sheaf map of the restriction–pushforward unit. -/
def restrictAdjunctionUnitUnderlying (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules) :
    (ToInternal.underlying (structureSheaf Y)).obj 𝒢 ⟶
      (ToInternal.underlying (structureSheaf Y)).obj
        ((pushforward f).obj ((restrictFunctor f).obj 𝒢)) :=
  InducedCategory.homMk
    { app := fun V ↦ restrictAdjunctionUnitAppType f 𝒢 V
      naturality := fun _ _ g ↦ restrictAdjunctionUnitAppType_naturality_site f 𝒢 g.unop }

/-- The unit component `𝒢 ⟶ f_*(𝒢|_{X_étale})` as a morphism of sheaves of modules. -/
def restrictAdjunctionUnitApp (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules) :
    𝒢 ⟶ (pushforward f).obj ((restrictFunctor f).obj 𝒢) :=
  homOfUnderlying (structureSheaf Y) (restrictAdjunctionUnitUnderlying f 𝒢) sorry sorry

/-- The unit of étale restriction ⊣ module pushforward. -/
def restrictAdjunctionUnit (f : X ⟶ Y) [Etale f] :
    𝟭 Y.Modules ⟶ restrictFunctor f ⋙ pushforward f where
  app := restrictAdjunctionUnitApp f
  naturality := by
    intro G H h
    change h ≫ restrictAdjunctionUnitApp f H =
      restrictAdjunctionUnitApp f G ≫ (pushforward f).map ((restrictFunctor f).map h)
    apply restrict_hom_ext
    intro V
    exact restrictAdjunctionUnitAppType_naturality f h V

/-- The Type-level counit component `f_*(M)(jU) ⟶ M(U)`. -/
def restrictAdjunctionCounitAppType (f : X ⟶ Y) [Etale f] (M : X.Modules)
    (U : smallEtaleSite X) :
    ((ToInternal.underlying (structureSheaf X)).obj
        ((restrictFunctor f).obj ((pushforward f).obj M))).obj.obj (op U) ⟶
      ((ToInternal.underlying (structureSheaf X)).obj M).obj.obj (op U) :=
  ((ModulePushforward.forgetIso (ringedToposHom f)).hom.app M).hom.app
      (op ((restrictPostcompose f).obj U)) ≫
    EtaleTopos.extensionEvaluation X ((ToInternal.underlying (structureSheaf X)).obj M)
      (restrictGraphOver f U)

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise restriction–pushforward counit is natural in the module. -/
theorem restrictAdjunctionCounitAppType_naturality (f : X ⟶ Y) [Etale f]
    {M N : X.Modules} (h : M ⟶ N) (U : smallEtaleSite X) :
    ((ToInternal.underlying (structureSheaf X)).map
        ((restrictFunctor f).map ((pushforward f).map h))).hom.app (op U) ≫
        restrictAdjunctionCounitAppType f N U =
      restrictAdjunctionCounitAppType f M U ≫
        ((ToInternal.underlying (structureSheaf X)).map h).hom.app (op U) := by
  let e := ModulePushforward.forgetIso (ringedToposHom f)
  let h' := (ToInternal.underlying (structureSheaf X)).map h
  change ((ToInternal.underlying (structureSheaf Y)).map
      ((pushforward f).map h)).hom.app (op ((restrictPostcompose f).obj U)) ≫
      (e.hom.app N).hom.app (op ((restrictPostcompose f).obj U)) ≫
        EtaleTopos.extensionEvaluation X _ (restrictGraphOver f U) = _
  rw [← Category.assoc]
  have he := congrArg (fun k ↦ k.hom.app (op ((restrictPostcompose f).obj U)))
    (e.hom.naturality h)
  change ((ToInternal.underlying (structureSheaf Y)).map
      ((pushforward f).map h)).hom.app (op ((restrictPostcompose f).obj U)) ≫
      (e.hom.app N).hom.app (op ((restrictPostcompose f).obj U)) =
    (e.hom.app M).hom.app (op ((restrictPostcompose f).obj U)) ≫
    ((EtaleTopos.extension X).map h').hom.app
      (op ((etaleBaseChange f).obj ((restrictPostcompose f).obj U))) at he
  calc
    _ = (e.hom.app M).hom.app (op ((restrictPostcompose f).obj U)) ≫
        ((EtaleTopos.extension X).map h').hom.app
          (op ((etaleBaseChange f).obj ((restrictPostcompose f).obj U))) ≫
        EtaleTopos.extensionEvaluation X _ (restrictGraphOver f U) := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ k ≫ EtaleTopos.extensionEvaluation X _ (restrictGraphOver f U)) he
    _ = _ := by
      simpa only [restrictAdjunctionCounitAppType, Category.assoc] using congrArg
        (fun k ↦ (e.hom.app M).hom.app (op ((restrictPostcompose f).obj U)) ≫ k)
        (restrictExtensionEvaluation_naturality h' (restrictGraphOver f U))

set_option backward.isDefEq.respectTransparency false in
/-- The graph over `X ×_Y jU` is natural in the scheme chart. -/
theorem restrictGraphOver_naturality (f : X ⟶ Y) [Etale f] {U V : smallEtaleSite X} (h : U ⟶ V) :
    (smallEtaleToSpaces X).map h ≫ restrictGraphOver f V =
      restrictGraphOver f U ≫ (etaleBaseChange f).map ((restrictPostcompose f).map h) := by
  apply MorphismProperty.Over.Hom.ext
  change yoneda.map h.left ≫
      pullback.lift (f := homFunctor f)
        (g := homFunctor ((restrictPostcompose f).obj V).hom)
        V.hom (𝟙 (yoneda.obj V.left)) rfl =
    pullback.lift (f := homFunctor f)
        (g := homFunctor ((restrictPostcompose f).obj U).hom)
        U.hom (𝟙 (yoneda.obj U.left)) rfl ≫
      etaleBaseChangeMapNat f ((restrictPostcompose f).map h)
  apply pullback.hom_ext
  · simp only [etaleBaseChangeMapNat, Category.assoc,
      pullback.lift_fst, pullback.map, Category.comp_id]
    exact smallEtaleSite.w h
  · simp only [etaleBaseChangeMapNat, Category.assoc,
      pullback.lift_snd, pullback.map, pullback.lift_snd_assoc, Category.comp_id, Category.id_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise counit commutes with restriction along chart morphisms. -/
theorem restrictAdjunctionCounitAppType_naturality_site (f : X ⟶ Y) [Etale f] (M : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V) :
    ((ToInternal.underlying (structureSheaf X)).obj
        ((restrictFunctor f).obj ((pushforward f).obj M))).obj.map g ≫
        restrictAdjunctionCounitAppType f M V.unop =
      restrictAdjunctionCounitAppType f M U.unop ≫
        ((ToInternal.underlying (structureSheaf X)).obj M).obj.map g := by
  let Q := (ToInternal.underlying (structureSheaf X)).obj M
  let E := ((EtaleTopos.extension X).obj Q).obj
  let e := ((ModulePushforward.forgetIso (ringedToposHom f)).hom.app M).hom
  let t := ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom
  let j := restrictPostcompose f
  let b := etaleBaseChange f
  let i := smallEtaleToSpaces X
  have he := e.naturality (j.map g.unop).op
  change ((ToInternal.underlying (structureSheaf X)).obj
      ((restrictFunctor f).obj ((pushforward f).obj M))).obj.map g ≫
      e.app (op (j.obj V.unop)) = e.app (op (j.obj U.unop)) ≫
        E.map (b.map (j.map g.unop)).op at he
  have hb : E.map (b.map (j.map g.unop)).op ≫ E.map (restrictGraphOver f V.unop).op =
      E.map (restrictGraphOver f U.unop).op ≫ E.map (i.map g.unop).op := by
    simpa only [op_comp, Functor.map_comp] using
      (congrArg (fun k ↦ E.map k.op) (restrictGraphOver_naturality f g.unop)).symm
  have ht := t.naturality g
  change E.map (i.map g.unop).op ≫ t.app V = t.app U ≫ Q.obj.map g at ht
  change _ ≫ (e.app (op (j.obj V.unop)) ≫
      E.map (restrictGraphOver f V.unop).op ≫ t.app V) =
    (e.app (op (j.obj U.unop)) ≫ E.map (restrictGraphOver f U.unop).op ≫ t.app U) ≫ _
  calc
    _ = e.app (op (j.obj U.unop)) ≫ E.map (b.map (j.map g.unop)).op ≫
        E.map (restrictGraphOver f V.unop).op ≫ t.app V := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ k ≫ E.map (restrictGraphOver f V.unop).op ≫ t.app V) he
    _ = e.app (op (j.obj U.unop)) ≫ E.map (restrictGraphOver f U.unop).op ≫
        E.map (i.map g.unop).op ≫ t.app V := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ e.app (op (j.obj U.unop)) ≫ k ≫ t.app V) hb
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ e.app (op (j.obj U.unop)) ≫ E.map (restrictGraphOver f U.unop).op ≫ k) ht

/-- The underlying type-valued sheaf map of the restriction–pushforward counit. -/
def restrictAdjunctionCounitUnderlying (f : X ⟶ Y) [Etale f] (M : X.Modules) :
    (ToInternal.underlying (structureSheaf X)).obj
        ((restrictFunctor f).obj ((pushforward f).obj M)) ⟶
      (ToInternal.underlying (structureSheaf X)).obj M :=
  InducedCategory.homMk
    { app := fun U ↦ restrictAdjunctionCounitAppType f M U.unop
      naturality := fun _ _ g ↦ restrictAdjunctionCounitAppType_naturality_site f M g }

/-- The counit component ` (f_* M)|_{X_étale} ⟶ M` as a morphism of sheaves of modules. -/
def restrictAdjunctionCounitApp (f : X ⟶ Y) [Etale f] (M : X.Modules) :
    (restrictFunctor f).obj ((pushforward f).obj M) ⟶ M :=
  homOfUnderlying (structureSheaf X) (restrictAdjunctionCounitUnderlying f M) sorry sorry

/-- The counit of étale restriction ⊣ module pushforward. -/
def restrictAdjunctionCounit (f : X ⟶ Y) [Etale f] :
    pushforward f ⋙ restrictFunctor f ⟶ 𝟭 X.Modules where
  app := restrictAdjunctionCounitApp f
  naturality := by
    intro M N h
    change (restrictFunctor f).map ((pushforward f).map h) ≫ restrictAdjunctionCounitApp f N =
      restrictAdjunctionCounitApp f M ≫ h
    apply restrict_hom_ext
    intro U
    exact restrictAdjunctionCounitAppType_naturality f h U.unop

set_option backward.isDefEq.respectTransparency false in
/-- The square associated to the graph has the identity as its target-chart edge. -/
theorem restrictPostcomposeHomOfSquare_graph (f : X ⟶ Y) [Etale f] (U : smallEtaleSite X) :
    restrictPostcomposeHomOfSquare f
      (etaleSquareOfArrow f ((restrictPostcompose f).obj U) (restrictGraphArrow f U)) =
      𝟙 ((restrictPostcompose f).obj U) := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  change yonedaEquiv (restrictGraph f U ≫
      etaleBaseChangeSnd f ((restrictPostcompose f).obj U)) = 𝟙 U.left
  have hs : restrictGraph f U ≫ etaleBaseChangeSnd f ((restrictPostcompose f).obj U) =
      𝟙 (ofOver U.left).functorOfPoints :=
    pullback.lift_snd (f := homFunctor f)
      (g := homFunctor ((restrictPostcompose f).obj U).hom) _ _ _
  calc
    _ = yonedaEquiv (𝟙 (yoneda.obj U.left)) :=
      congrArg (fun k : yoneda.obj U.left ⟶ yoneda.obj U.left ↦ yonedaEquiv k) hs
    _ = _ := by
      simpa only [yoneda.map_id] using yonedaEquiv_yoneda_map (𝟙 U.left)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Restricting the unit and evaluating the counit returns the original section. -/
theorem restrictAdjunction_left_triangle_app (f : X ⟶ Y) [Etale f] (G : Y.Modules) (U : smallEtaleSite X) :
    restrictAdjunctionUnitAppType f G (op ((restrictPostcompose f).obj U)) ≫
        restrictAdjunctionCounitAppType f (restrict G f) U = 𝟙 _ := by
  let Q := (ToInternal.underlying (structureSheaf X)).obj (restrict G f)
  let V := (restrictPostcompose f).obj U
  let W := (etaleBaseChange f).obj V
  let l := EtaleTopos.allChartLift X Q W (restrictAdjunctionUnitCone f G V)
  let e := ModulePushforward.forgetIso (ringedToposHom f)
  have he := congrArg (fun k ↦ k.hom.app (op V)) (e.inv_hom_id_app (restrict G f))
  change (e.inv.app (restrict G f)).hom.app (op V) ≫
      (e.hom.app (restrict G f)).hom.app (op V) = 𝟙 _ at he
  change (l ≫ (e.inv.app (restrict G f)).hom.app (op V)) ≫
    ((e.hom.app (restrict G f)).hom.app (op V) ≫
      EtaleTopos.extensionEvaluation X Q (restrictGraphOver f U)) = 𝟙 _
  calc
    _ = l ≫ EtaleTopos.extensionEvaluation X Q (restrictGraphOver f U) := by
      rw [Category.assoc, ← Category.assoc
        ((e.inv.app (restrict G f)).hom.app (op V)), he, Category.id_comp]
    _ = restrictAdjunctionUnitConeπ f G V (restrictGraphArrow f U) :=
      (EtaleTopos.allChartIsLimit X Q W).fac (restrictAdjunctionUnitCone f G V)
        (restrictGraphArrow f U)
    _ = 𝟙 _ := by
      change ((ToInternal.underlying (structureSheaf Y)).obj G).obj.map
        (restrictPostcomposeHomOfSquare f
          (etaleSquareOfArrow f V (restrictGraphArrow f U))).op = 𝟙 _
      rw [restrictPostcomposeHomOfSquare_graph]
      exact ((ToInternal.underlying (structureSheaf Y)).obj G).obj.map_id (op V)

/-- The canonical restriction unit and counit satisfy the left triangle identity. -/
theorem restrictAdjunction_left_triangle (f : X ⟶ Y) [Etale f] :
    Functor.whiskerRight (restrictAdjunctionUnit f) (restrictFunctor f) ≫
        (Functor.associator (restrictFunctor f) (pushforward f) (restrictFunctor f)).hom ≫
        Functor.whiskerLeft (restrictFunctor f) (restrictAdjunctionCounit f) =
      NatTrans.id (𝟭 Y.Modules ⋙ restrictFunctor f) := by
  apply NatTrans.ext
  funext G
  apply restrict_hom_ext
  intro U
  change restrictAdjunctionUnitAppType f G (op ((restrictPostcompose f).obj U.unop)) ≫
    restrictAdjunctionCounitAppType f (restrict G f) U.unop = 𝟙 _
  exact restrictAdjunction_left_triangle_app f G U.unop

set_option backward.isDefEq.respectTransparency false in
/-- A chart arrow into a fibre product factors through its graph and its associated square. -/
theorem restrictGraphOver_square (f : X ⟶ Y) [Etale f] (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op) :
    restrictGraphOver f a.right.unop ≫
        (etaleBaseChange f).map (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a)) =
      a.hom.unop := by
  apply MorphismProperty.Over.Hom.ext
  change pullback.lift (f := homFunctor f)
      (g := homFunctor ((restrictPostcompose f).obj a.right.unop).hom)
      a.right.unop.hom (𝟙 (yoneda.obj a.right.unop.left)) rfl ≫
      etaleBaseChangeMapNat f
        (restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V a)) =
    (a.hom.unop.left : yoneda.obj a.right.unop.left ⟶
      Limits.pullback (homFunctor f) (homFunctor V.hom))
  apply pullback.hom_ext
  · simp only [etaleBaseChangeMapNat, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.comp_id, Category.id_comp]
    exact a.hom.unop.w.symm
  · simp only [etaleBaseChangeMapNat, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id, Category.id_comp]
    change yonedaEquiv.symm (yonedaEquiv
      (a.hom.unop.left ≫ etaleBaseChangeSnd f V)) = _
    exact yonedaEquiv.symm_apply_apply _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The unit of a pushed-forward module followed by the pushed-forward counit is the identity. -/
theorem restrictAdjunction_right_triangle_app (f : X ⟶ Y) [Etale f] (M : X.Modules)
    (V : (smallEtaleSite Y)ᵒᵖ) :
    restrictAdjunctionUnitAppType f ((pushforward f).obj M) V ≫
        ((ToInternal.underlying (structureSheaf Y)).map
          ((pushforward f).map (restrictAdjunctionCounitApp f M))).hom.app V = 𝟙 _ := by
  let Q := (ToInternal.underlying (structureSheaf X)).obj M
  let P := (pushforward f).obj M
  let R := (ToInternal.underlying (structureSheaf X)).obj (restrict P f)
  let c := (ToInternal.underlying (structureSheaf X)).map (restrictAdjunctionCounitApp f M)
  let W := (etaleBaseChange f).obj V.unop
  let E := ((EtaleTopos.extension X).obj Q).obj
  let l := EtaleTopos.allChartLift X R W (restrictAdjunctionUnitCone f P V.unop)
  let e := ModulePushforward.forgetIso (ringedToposHom f)
  have he := congrArg (fun k ↦ k.hom.app V)
    (e.hom.naturality (restrictAdjunctionCounitApp f M))
  change ((ToInternal.underlying (structureSheaf Y)).map
      ((pushforward f).map (restrictAdjunctionCounitApp f M))).hom.app V ≫
      (e.hom.app M).hom.app V = (e.hom.app (restrict P f)).hom.app V ≫
        ((EtaleTopos.extension X).map c).hom.app (op W) at he
  have hi := congrArg (fun k ↦ k.hom.app V) (e.inv_hom_id_app (restrict P f))
  change (e.inv.app (restrict P f)).hom.app V ≫
    (e.hom.app (restrict P f)).hom.app V = 𝟙 _ at hi
  apply (cancel_mono ((e.hom.app M).hom.app V)).1
  change ((l ≫ (e.inv.app (restrict P f)).hom.app V) ≫ _) ≫
    (e.hom.app M).hom.app V = 𝟙 _ ≫ (e.hom.app M).hom.app V
  rw [Category.assoc, Category.assoc, he, ← Category.assoc
    ((e.inv.app (restrict P f)).hom.app V), hi, Category.id_comp, Category.id_comp]
  apply (EtaleTopos.allChartIsLimit X Q W).hom_ext
  intro a
  change (l ≫ ((EtaleTopos.extension X).map c).hom.app (op W)) ≫
      EtaleTopos.extensionEvaluation X Q a.hom.unop =
    (e.hom.app M).hom.app V ≫ EtaleTopos.extensionEvaluation X Q a.hom.unop
  rw [Category.assoc, restrictExtensionEvaluation_naturality, ← Category.assoc]
  have hf := (EtaleTopos.allChartIsLimit X R W).fac (restrictAdjunctionUnitCone f P V.unop) a
  change l ≫ EtaleTopos.extensionEvaluation X R a.hom.unop =
    restrictAdjunctionUnitConeπ f P V.unop a at hf
  rw [hf]
  let k := restrictPostcomposeHomOfSquare f (etaleSquareOfArrow f V.unop a)
  have hn := ((e.hom.app M).hom).naturality k.op
  change ((ToInternal.underlying (structureSheaf Y)).obj P).obj.map k.op ≫
    (e.hom.app M).hom.app (op ((restrictPostcompose f).obj a.right.unop)) =
    (e.hom.app M).hom.app V ≫ E.map ((etaleBaseChange f).map k).op at hn
  change (((ToInternal.underlying (structureSheaf Y)).obj P).obj.map k.op) ≫
      ((e.hom.app M).hom.app (op ((restrictPostcompose f).obj a.right.unop)) ≫
        EtaleTopos.extensionEvaluation X Q (restrictGraphOver f a.right.unop)) = _
  rw [← Category.assoc, hn, Category.assoc]
  dsimp only [EtaleTopos.extensionEvaluation]
  rw [← Category.assoc (E.map _), ← E.map_comp, ← op_comp, restrictGraphOver_square]

/-- The canonical restriction unit and counit satisfy the right triangle identity. -/
theorem restrictAdjunction_right_triangle (f : X ⟶ Y) [Etale f] :
    Functor.whiskerLeft (pushforward f) (restrictAdjunctionUnit f) ≫
        (Functor.associator (pushforward f) (restrictFunctor f) (pushforward f)).inv ≫
        Functor.whiskerRight (restrictAdjunctionCounit f) (pushforward f) =
      NatTrans.id (pushforward f ⋙ 𝟭 Y.Modules) := by
  apply NatTrans.ext
  funext M
  apply restrict_hom_ext
  intro V
  change restrictAdjunctionUnitAppType f ((pushforward f).obj M) V ≫
    ((ToInternal.underlying (structureSheaf Y)).map
      ((pushforward f).map (restrictAdjunctionCounitApp f M))).hom.app V = 𝟙 _
  exact restrictAdjunction_right_triangle_app f M V

/-- The adjunction `restrictFunctor f ⊣ pushforward f` for an étale morphism of algebraic
spaces, with unit and counit given by the canonical sectionwise comparison maps. -/
def restrictAdjunction (f : X ⟶ Y) [Etale f] :
    restrictFunctor f ⊣ pushforward f :=
  Adjunction.mkOfUnitCounit
    { unit := restrictAdjunctionUnit f
      counit := restrictAdjunctionCounit f
      left_triangle := restrictAdjunction_left_triangle f
      right_triangle := restrictAdjunction_right_triangle f }

/-- Étale restriction of modules is left adjoint to module pushforward. -/
instance restrictFunctor_isLeftAdjoint (f : X ⟶ Y) [Etale f] :
    (restrictFunctor f).IsLeftAdjoint :=
  (restrictAdjunction f).isLeftAdjoint

/-- The unit of `restrictAdjunction` is `restrictAdjunctionUnit`. -/
theorem restrictAdjunction_unit (f : X ⟶ Y) [Etale f] :
    (restrictAdjunction f).unit = restrictAdjunctionUnit f :=
  rfl

/-- The component of the restriction–pushforward unit at `𝒢` is `restrictAdjunctionUnitApp`. -/
theorem restrictAdjunction_unit_app (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules) :
    (restrictAdjunction f).unit.app 𝒢 = restrictAdjunctionUnitApp f 𝒢 :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual adjunction unit projects to the restriction map of any étale square.
The pushforward comparison is retained explicitly before chart evaluation. -/
theorem restrictAdjunction_unit_app_fac (f : X ⟶ Y) [Etale f] (G : Y.Modules)
    (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op) :
    ((ToInternal.underlying (structureSheaf Y)).map
        ((restrictAdjunction f).unit.app G)).hom.app (op V) ≫
      ((ModulePushforward.forgetIso (ringedToposHom f)).hom.app
        (restrict G f)).hom.app (op V) ≫
      EtaleTopos.extensionEvaluation X
        ((ToInternal.underlying (structureSheaf X)).obj (restrict G f)) a.hom.unop =
      restrictAdjunctionUnitConeπ f G V a := by
  let Q := (ToInternal.underlying (structureSheaf X)).obj (restrict G f)
  let W := (etaleBaseChange f).obj V
  let l := EtaleTopos.allChartLift X Q W (restrictAdjunctionUnitCone f G V)
  let e := ModulePushforward.forgetIso (ringedToposHom f)
  have he := congrArg (fun k ↦ k.hom.app (op V)) (e.inv_hom_id_app (restrict G f))
  change (e.inv.app (restrict G f)).hom.app (op V) ≫
      (e.hom.app (restrict G f)).hom.app (op V) = 𝟙 _ at he
  change (l ≫ (e.inv.app (restrict G f)).hom.app (op V)) ≫
    ((e.hom.app (restrict G f)).hom.app (op V) ≫
      EtaleTopos.extensionEvaluation X Q a.hom.unop) = _
  calc
    _ = l ≫ EtaleTopos.extensionEvaluation X Q a.hom.unop := by
      rw [Category.assoc, ← Category.assoc
        ((e.inv.app (restrict G f)).hom.app (op V)), he, Category.id_comp]
    _ = _ := EtaleTopos.allChartLift_fac X Q W (restrictAdjunctionUnitCone f G V) a

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction unit evaluates to its specified étale-square cone map. -/
theorem restrictAdjunction_unit_evaluation (f : X ⟶ Y) [Etale f]
    (M : Y.Modules) (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V) :
    ((ToInternal.underlying (structureSheaf Y)).map
      ((restrictAdjunction f).unit.app M)).hom.app (op V) ≫
      EtaleTopos.extensionEvaluation X
        ((ToInternal.underlying (structureSheaf X)).obj ((restrictFunctor f).obj M)) c =
      restrictAdjunctionUnitConeπ f M V (StructuredArrow.mk c.op) := by
  have h := restrictAdjunction_unit_app_fac f M V (StructuredArrow.mk c.op)
  rw [pullbackComparison_forget_hom] at h
  change ((ToInternal.underlying (structureSheaf Y)).map
      ((restrictAdjunction f).unit.app M)).hom.app (op V) ≫ 𝟙 _ ≫
    EtaleTopos.extensionEvaluation X
      ((ToInternal.underlying (structureSheaf X)).obj ((restrictFunctor f).obj M)) c = _ at h
  exact (congrArg
    (fun k ↦ ((ToInternal.underlying (structureSheaf Y)).map
      ((restrictAdjunction f).unit.app M)).hom.app (op V) ≫ k)
    (Category.id_comp (EtaleTopos.extensionEvaluation X
      ((ToInternal.underlying (structureSheaf X)).obj ((restrictFunctor f).obj M)) c))).symm.trans h

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction unit evaluates to the identity on the graph chart. -/
theorem restrictAdjunction_unit_graph (f : X ⟶ Y) [Etale f]
    (M : Y.Modules) (U : smallEtaleSite X) :
    ((ToInternal.underlying (structureSheaf Y)).map
      ((restrictAdjunction f).unit.app M)).hom.app
        (op ((restrictPostcompose f).obj U)) ≫
      EtaleTopos.extensionEvaluation X
        ((ToInternal.underlying (structureSheaf X)).obj ((restrictFunctor f).obj M))
          (restrictGraphOver f U) = 𝟙 _ := by
  have h := restrictAdjunction_unit_app_fac f M
    ((restrictPostcompose f).obj U) (restrictGraphArrow f U)
  rw [pullbackComparison_forget_hom] at h
  change ((ToInternal.underlying (structureSheaf Y)).map
      ((restrictAdjunction f).unit.app M)).hom.app
        (op ((restrictPostcompose f).obj U)) ≫ 𝟙 _ ≫
      EtaleTopos.extensionEvaluation X
        ((ToInternal.underlying (structureSheaf X)).obj ((restrictFunctor f).obj M))
          (restrictGraphOver f U) = _ at h
  rw [Category.id_comp] at h
  rw [h]
  change ((ToInternal.underlying (structureSheaf Y)).obj M).obj.map
    (restrictPostcomposeHomOfSquare f
      (etaleSquareOfArrow f ((restrictPostcompose f).obj U) (restrictGraphArrow f U))).op = 𝟙 _
  rw [restrictPostcomposeHomOfSquare_graph]
  exact ((ToInternal.underlying (structureSheaf Y)).obj M).obj.map_id _

/-- The counit of `restrictAdjunction` is `restrictAdjunctionCounit`. -/
theorem restrictAdjunction_counit (f : X ⟶ Y) [Etale f] :
    (restrictAdjunction f).counit = restrictAdjunctionCounit f :=
  rfl

/-- The component of the restriction–pushforward counit at `M` is `restrictAdjunctionCounitApp`. -/
theorem restrictAdjunction_counit_app (f : X ⟶ Y) [Etale f] (M : X.Modules) :
    (restrictAdjunction f).counit.app M = restrictAdjunctionCounitApp f M :=
  rfl

/-- The unit of `restrictAdjunction` at `𝒢` is adjoint transpose of the identity of
`restrict 𝒢 f`. -/
theorem restrictAdjunction_homEquiv_id (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules) :
    (restrictAdjunction f).homEquiv 𝒢 ((restrictFunctor f).obj 𝒢) (𝟙 _) =
      (restrictAdjunction f).unit.app 𝒢 :=
  (restrictAdjunction f).homEquiv_id 𝒢

/-- The identification `𝒢 |_{X_étale} = f^* 𝒢` as functors on sheaves of modules, obtained
from uniqueness of left adjoints to `pushforward`. -/
def restrictFunctorIsoPullback (f : X ⟶ Y) [Etale f] :
    restrictFunctor f ≅ pullback f :=
  (restrictAdjunction f).leftAdjointUniq (pullbackPushforwardAdjunction f)

/-- Objectwise, étale restriction is isomorphic to module pullback. -/
abbrev restrictIsoPullback (𝒢 : Y.Modules) (f : X ⟶ Y) [Etale f] :
    restrict 𝒢 f ≅ (pullback f).obj 𝒢 :=
  (restrictFunctorIsoPullback f).app 𝒢

/-- The component of `restrictFunctorIsoPullback` at a module sheaf is `restrictIsoPullback`. -/
theorem restrictFunctorIsoPullback_app (𝒢 : Y.Modules) (f : X ⟶ Y) [Etale f] :
    (restrictFunctorIsoPullback f).app 𝒢 = restrictIsoPullback 𝒢 f :=
  rfl

/-- Compatibility of units characterizing `restrictFunctorIsoPullback`. -/
theorem restrictFunctorIsoPullback_spec (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules) :
    (restrictAdjunction f).unit.app 𝒢 ≫
        (pushforward f).map ((restrictFunctorIsoPullback f).hom.app 𝒢) =
      (pullbackPushforwardAdjunction f).unit.app 𝒢 :=
  (restrictAdjunction f).unit_leftAdjointUniq_hom_app (pullbackPushforwardAdjunction f) 𝒢

/-- The specified forward comparison is the adjoint transpose of the pullback unit. -/
theorem restrictFunctorIsoPullback_hom_formula (f : X ⟶ Y) [Etale f] (M : Y.Modules) :
    (restrictFunctorIsoPullback f).hom.app M =
      ((restrictAdjunction f).homEquiv M ((pullback f).obj M)).symm
        ((pullbackPushforwardAdjunction f).unit.app M) := by
  let e := (restrictAdjunction f).homEquiv M ((pullback f).obj M)
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (restrictAdjunction f) (pullbackPushforwardAdjunction f) M
  exact (e.symm_apply_apply _).symm.trans (congrArg e.symm h)

/-- The specified inverse comparison is the adjoint transpose of the restriction unit. -/
theorem restrictFunctorIsoPullback_inv_formula (f : X ⟶ Y) [Etale f] (M : Y.Modules) :
    (restrictFunctorIsoPullback f).inv.app M =
      ((pullbackPushforwardAdjunction f).homEquiv M ((restrictFunctor f).obj M)).symm
        ((restrictAdjunction f).unit.app M) := by
  let e := (pullbackPushforwardAdjunction f).homEquiv M ((restrictFunctor f).obj M)
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (pullbackPushforwardAdjunction f) (restrictAdjunction f) M
  exact (Adjunction.leftAdjointUniq_inv_app (restrictAdjunction f)
    (pullbackPushforwardAdjunction f) M).trans
      ((e.symm_apply_apply _).symm.trans (congrArg e.symm h))

/-- The forward comparison commutes with restriction of sections on the source site. -/
theorem restrictFunctorIsoPullback_hom_naturality_apply (f : X ⟶ Y) [Etale f]
    (M : Y.Modules) {A B : (smallEtaleSite X)ᵒᵖ} (a : A ⟶ B)
    (x : ((restrictFunctor f).obj M).val.obj A) :
    (((restrictFunctorIsoPullback f).hom.app M).val.app B).hom
        (((restrictFunctor f).obj M).val.map a x) =
      ((pullback f).obj M).val.map a
        ((((restrictFunctorIsoPullback f).hom.app M).val.app A).hom x) :=
  PresheafOfModules.naturality_apply ((restrictFunctorIsoPullback f).hom.app M).val a x

/-- The underlying type-valued sheaf of étale module restriction is sheaf restriction along
the reducible postcomposition carrier. -/
def restrictUnderlyingIsoPostcompose (f : X ⟶ Y) [Etale f] :
    restrictFunctor f ⋙ ToInternal.underlying (structureSheaf X) ≅
      ToInternal.underlying (structureSheaf Y) ⋙
        (restrictPostcompose f).sheafPushforwardContinuous (Type u)
          (smallEtaleTopology X) (smallEtaleTopology Y) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := ⟨{ app := fun _ ↦ 𝟙 _
                  naturality := by
                    intro U V h
                    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
                    simp only [Category.comp_id, Category.id_comp]
                    rfl }⟩
        inv := ⟨{ app := fun _ ↦ 𝟙 _
                  naturality := by
                    intro U V h
                    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
                    simp only [Category.comp_id, Category.id_comp]
                    rfl }⟩
        hom_inv_id := by
          ext U
          rfl
        inv_hom_id := by
          ext U
          rfl })
    (by
      intro M N h
      ext U x
      rfl)

/-- The underlying type-valued sheaf of étale module restriction is naturally isomorphic
to restriction by `etaleRestrictionSheaf`. The `𝒪_X`-module action is induced by the
identity-on-sections structure-sheaf comparison `restrictStructureIso`. -/
def restrictFunctorIsoInverseImage (f : X ⟶ Y) [Etale f] :
    restrictFunctor f ⋙ ToInternal.underlying (structureSheaf X) ≅
      ToInternal.underlying (structureSheaf Y) ⋙ etaleRestrictionSheaf f (Type u) :=
  restrictUnderlyingIsoPostcompose f ≪≫
    Functor.isoWhiskerLeft (ToInternal.underlying (structureSheaf Y))
      (Functor.sheafPushforwardContinuousIso (restrictPostcomposeIso f) (Type u)
        (smallEtaleTopology X) (smallEtaleTopology Y))

/-- Objectwise, the underlying sheaf of étale module restriction is étale sheaf restriction. -/
abbrev restrictIsoInverseImage (𝒢 : Y.Modules) (f : X ⟶ Y) [Etale f] :
    (ToInternal.underlying (structureSheaf X)).obj (restrict 𝒢 f) ≅
      (etaleRestrictionSheaf f (Type u)).obj
        ((ToInternal.underlying (structureSheaf Y)).obj 𝒢) :=
  (restrictFunctorIsoInverseImage f).app 𝒢

/-- The component of `restrictFunctorIsoInverseImage` at a module sheaf is
`restrictIsoInverseImage`. -/
theorem restrictFunctorIsoInverseImage_app (𝒢 : Y.Modules) (f : X ⟶ Y) [Etale f] :
    (restrictFunctorIsoInverseImage f).app 𝒢 = restrictIsoInverseImage 𝒢 f :=
  rfl

/-- Inverse-image comparison is restriction of scalars along `restrictStructureIso` on
underlying sections. -/
theorem restrictFunctorIsoInverseImage_spec (f : X ⟶ Y) [Etale f] (𝒢 : Y.Modules)
    (U : smallEtaleSite X) :
    ((restrictFunctorIsoInverseImage f).hom.app 𝒢).hom.app (op U) =
      ((ToInternal.underlying (structureSheaf Y)).obj 𝒢).obj.map
        (op ((restrictPostcomposeIso f).hom.app U)) := by
  rfl

/-- Evaluation on all scheme charts jointly reflects isomorphisms of module sheaves. -/
theorem isIso_of_chart_app {X : AlgebraicSpace S} {M N : X.Modules} (a : M ⟶ N)
    (ha : ∀ U : smallEtaleSite X, IsIso (a.val.app (op U))) : IsIso a := by
  let e : M ≅ N := (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ by
      rcases U with ⟨U⟩
      let h := ha U
      let i := Classical.choose h.out
      exact
        { hom := a.val.app (op U)
          inv := i
          hom_inv_id := (Classical.choose_spec h.out).1
          inv_hom_id := (Classical.choose_spec h.out).2 })
      (fun {U V} f ↦ a.val.naturality f))
  have he : e.hom = a := by
    ext U x
    rfl
  exact he ▸ (inferInstance : IsIso e.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of chart restriction at the identity chart is naturally the
original module of sections. Module pullback is related to this evaluation
through `restrictFunctorIsoPullback`, rather than by definitional equality. -/
def restrictIdentityEvaluation (U : smallEtaleSite X) :
    restrictFunctor U.hom ⋙ SheafOfModules.evaluation (structureSheaf (ofOver U.left))
        (op (SmallEtaleGlueing.idObj U.left)) ≅
      SheafOfModules.evaluation (structureSheaf X) (op U) := by
  rcases U with ⟨⟨T, ⟨⟨⟩⟩, f⟩, hf⟩
  let E : {g : ofOver T ⟶ X // Etale g} →
      X.Modules ⥤ _root_.ModuleCat ((structureSheaf X).obj.obj
        (op (smallEtaleSite.mk f hf))) := fun g ↦
    SheafOfModules.evaluation (structureSheaf X) (op (smallEtaleSite.mk g.val g.property))
  change E ⟨𝟙 (ofOver T) ≫ f, (Category.id_comp f).symm ▸ hf⟩ ≅ E ⟨f, hf⟩
  exact eqToIso (congrArg E (Subtype.ext (Category.id_comp f)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Pullback followed by identity-chart evaluation is original chart evaluation.
This uses the specified restriction/pullback comparison in its actual direction. -/
def pullbackIdentityEvaluation (U : smallEtaleSite X) :
    pullback U.hom ⋙ SheafOfModules.evaluation (structureSheaf (ofOver U.left))
        (op (SmallEtaleGlueing.idObj U.left)) ≅
      SheafOfModules.evaluation (structureSheaf X) (op U) :=
  Functor.isoWhiskerRight (restrictFunctorIsoPullback U.hom).symm
    (SheafOfModules.evaluation (structureSheaf (ofOver U.left))
      (op (SmallEtaleGlueing.idObj U.left))) ≪≫ restrictIdentityEvaluation U

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A specified pullback isomorphism gives its isomorphism on sections of the
original chart, through the actual identity-evaluation comparison. -/
def chartSectionsIso {M N : X.Modules} (U : smallEtaleSite X)
    (e : (pullback U.hom).obj M ≅ (pullback U.hom).obj N) :
    M.val.obj (op U) ≅ N.val.obj (op U) :=
  ((pullbackIdentityEvaluation U).app M).symm ≪≫
    (SheafOfModules.evaluation (structureSheaf (ofOver U.left))
      (op (SmallEtaleGlueing.idObj U.left))).mapIso e ≪≫
    (pullbackIdentityEvaluation U).app N

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Section evaluation retains the prescribed forward morphism. -/
theorem chartSectionsIso_hom {M N : X.Modules} (a : M ⟶ N) (U : smallEtaleSite X)
    (e : (pullback U.hom).obj M ≅ (pullback U.hom).obj N)
    (he : e.hom = (pullback U.hom).map a) :
    (chartSectionsIso U e).hom = a.val.app (op U) := by
  simp only [chartSectionsIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, he]
  change (pullbackIdentityEvaluation U).inv.app M ≫
    ((pullback U.hom ⋙ SheafOfModules.evaluation (structureSheaf (ofOver U.left))
      (op (SmallEtaleGlueing.idObj U.left))).map a ≫
        (pullbackIdentityEvaluation U).hom.app N) = _
  rw [(pullbackIdentityEvaluation U).hom.naturality a]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pullback to all scheme étale charts jointly detects isomorphisms. -/
theorem isIso_of_chart_pullback {M N : X.Modules} (a : M ⟶ N)
    (ha : ∀ U : smallEtaleSite X, IsIso ((pullback U.hom).map a)) : IsIso a := by
  apply isIso_of_chart_app a
  intro U
  letI : IsIso ((pullback U.hom).map a) := ha U
  letI : IsIso ((restrictFunctor U.hom).map a) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback U.hom) a).2 inferInstance
  exact (NatIso.isIso_map_iff (restrictIdentityEvaluation U) a).1
    (inferInstance : IsIso ((SheafOfModules.evaluation
      (structureSheaf (ofOver U.left)) (op (SmallEtaleGlueing.idObj U.left))).map
        ((restrictFunctor U.hom).map a)))

/-- The scheme charts of inverse images of target étale charts jointly
detect isomorphisms. They cover the source after refining its stored atlas. -/
theorem isIso_of_inverseImage_chart_pullback {Y : AlgebraicSpace S} (f : X ⟶ Y)
    {M N : X.Modules} (a : M ⟶ N)
    (ha : ∀ (V : smallEtaleSite Y)
      (c : StructuredArrow (op ((etaleBaseChange f).obj V))
        (SpacesEtale.AtlasCharts.inclusion X).op),
      IsIso ((pullback (SmallEtale.AtlasCharts.object X c.right.unop).hom).map a)) :
    IsIso a := by
  let G := SpacesEtale.AtlasCharts.inverseImageInclusion X f
  let a' : (⟨M.val.presheaf, M.isSheaf⟩ : Sheaf (smallEtaleTopology X) AddCommGrpCat) ⟶
      ⟨N.val.presheaf, N.isSheaf⟩ :=
    ⟨(PresheafOfModules.toPresheaf _).map a.val⟩
  haveI : IsIso (Functor.whiskerLeft G.op a'.hom) := by
    have hi (U : (SpacesEtale.AtlasCharts.InverseImageSite X f)ᵒᵖ) :
        IsIso ((Functor.whiskerLeft G.op a'.hom).app U) := by
      let W := G.obj U.unop
      letI : IsIso (a.val.app (op W)) :=
        (NatIso.isIso_map_iff (pullbackIdentityEvaluation W) a).1
          (((SheafOfModules.evaluation (structureSheaf (ofOver W.left))
            (op (SmallEtaleGlueing.idObj W.left))).mapIso
              (@asIso _ _ _ _ ((pullback W.hom).map a) (ha U.unop.1 U.unop.2))).isIso_hom)
      exact inferInstanceAs (IsIso ((forget₂ _ AddCommGrpCat).map (a.val.app (op W))))
    letI := hi
    exact NatIso.isIso_of_isIso_app _
  haveI : IsIso a' := Functor.IsCoverDense.iso_of_restrict_iso (G := G) a' inferInstance
  haveI : IsIso a'.hom := inferInstanceAs
    (IsIso ((sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat).map a'))
  apply isIso_of_chart_app a
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (a'.hom.app (op U))


/-- A coordinate of the actual right-Kan model for module pushforward.
The target is the section carrier on the specified atlas chart. -/
def pushforwardKanProjection (f : X ⟶ Y)
    (M : X.Modules) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op) :
    ((pushforward f).obj M).val.obj (op V) →
      M.val.obj (op (SmallEtale.AtlasCharts.object X a.right.unop)) :=
  ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
    ((EtaleTopos.smallEquivalence X).functor.obj
      ((ToInternal.underlying (structureSheaf X)).obj M)).obj
    (op ((etaleBaseChange f).obj V))).hom ≫ limit.π _ a

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward on modules acts on each Kan coordinate by chart evaluation. -/
theorem pushforwardKanProjection_map (f : X ⟶ Y)
    {M N : X.Modules} (k : M ⟶ N) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op)
    (s : ((pushforward f).obj M).val.obj (op V)) :
    pushforwardKanProjection f N V a (((pushforward f).map k).val.app (op V) s) =
      k.val.app (op (SmallEtale.AtlasCharts.object X a.right.unop))
        (pushforwardKanProjection f M V a s) := by
  let α := (ToInternal.underlying (structureSheaf X)).map k
  have hf := congrArg (fun t ↦ t.hom.app (op V))
    ((ModulePushforward.forgetIso (ringedToposHom f)).hom.naturality k)
  simp only [pullbackComparison_forget_hom] at hf
  change ((ToInternal.underlying (structureSheaf Y)).map
    ((pushforward f).map k)).hom.app (op V) ≫ 𝟙 _ =
      𝟙 _ ≫ ((EtaleTopos.directImage f).map α).hom.app (op V) at hf
  rw [Category.comp_id, Category.id_comp] at hf
  have hn : (((SpacesEtale.AtlasCharts.inclusion X).op.ran.map
      ((EtaleTopos.smallEquivalence X).functor.map α).hom).app
        (op ((etaleBaseChange f).obj V))) ≫
      ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence X).functor.obj
          ((ToInternal.underlying (structureSheaf X)).obj N)).obj
        (op ((etaleBaseChange f).obj V))).hom ≫ limit.π _ a =
    ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
      ((EtaleTopos.smallEquivalence X).functor.obj
        ((ToInternal.underlying (structureSheaf X)).obj M)).obj
      (op ((etaleBaseChange f).obj V))).hom ≫ limit.π _ a ≫
        ((EtaleTopos.smallEquivalence X).functor.map α).hom.app a.right := by
    simp only [Functor.ranObjObjIsoLimit_hom_π, Functor.ranObjObjIsoLimit_hom_π_assoc]
    rw [← NatTrans.naturality_assoc]
    have hc := congrArg (fun t ↦ t.app a.right)
      ((SpacesEtale.AtlasCharts.inclusion X).op.ranCounit.naturality
        ((EtaleTopos.smallEquivalence X).functor.map α).hom)
    exact congrArg (fun t ↦
      (((SpacesEtale.AtlasCharts.inclusion X).op.ran.obj
        ((EtaleTopos.smallEquivalence X).functor.obj
          ((ToInternal.underlying (structureSheaf X)).obj M)).obj).map a.hom) ≫ t) hc
  have hs := ConcreteCategory.congr_hom hn s
  change pushforwardKanProjection f N V a
    (((EtaleTopos.directImage f).map α).hom.app (op V) s) =
      k.val.app (op (SmallEtale.AtlasCharts.object X a.right.unop))
        (pushforwardKanProjection f M V a s) at hs
  exact (congrArg (pushforwardKanProjection f N V a)
    (ConcreteCategory.congr_hom hf s)).trans hs

/-- The actual Kan coordinates jointly detect sections of a module pushforward. -/
theorem pushforwardKanProjection_ext (f : X ⟶ Y) (M : X.Modules)
    (V : smallEtaleSite Y)
    {s t : ((pushforward f).obj M).val.obj (op V)}
    (h : ∀ a : StructuredArrow (op ((etaleBaseChange f).obj V))
        (SpacesEtale.AtlasCharts.inclusion X).op,
      pushforwardKanProjection f M V a s =
        pushforwardKanProjection f M V a t) : s = t := by
  apply CategoryTheory.injective_of_mono
    (((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
      ((EtaleTopos.smallEquivalence X).functor.obj
        ((ToInternal.underlying (structureSheaf X)).obj M)).obj
      (op ((etaleBaseChange f).obj V))).hom)
  exact Types.limit_ext _ _ _ h

set_option backward.isDefEq.respectTransparency false in
/-- The pullback/pushforward transpose on a Kan coordinate is evaluation
of the original map on the corresponding coordinate of the actual unit. -/
theorem pullbackPushforward_homEquiv_kan_app (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules) (k : (pullback f).obj M ⟶ N)
    (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op)
    (s : M.val.obj (op V)) :
    pushforwardKanProjection f N V a
      (((pullbackPushforwardAdjunction f).homEquiv M N k).val.app (op V) s) =
      k.val.app (op (SmallEtale.AtlasCharts.object X a.right.unop))
        (pushforwardKanProjection f ((pullback f).obj M) V a
          (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) s)) := by
  rw [Adjunction.homEquiv_unit]
  exact pushforwardKanProjection_map f k V a _

end AlgebraicGeometry.AlgebraicSpace.Modules
