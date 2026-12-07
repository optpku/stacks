module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import ReasLib.CategoryTheory.Sites.Pullback.FiniteConnectedLimits
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-!
# Small-to-big Zariski relocalization

This leaf owns the reusable site and sheaf API for the functor sending an open
scheme over `T` to the same scheme over `S` along `f : T ⟶ S`, together with
its computational, adjunction, and finite-limit interfaces.
Cross-layer comparisons with big Zariski morphisms live in the narrower
`Sites/Zariski/SmallToBig` leaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme
namespace Zariski
/-- An open immersion is represented by its open image. Morphisms give inclusions
of images, without selecting representatives of isomorphism classes. -/
def Small.openRangeFunctor (S : Scheme.{u}) : S.smallZariskiSite ⥤ S.Opens where
  obj U := by
    letI : IsOpenImmersion U.hom := U.prop
    exact U.hom.opensRange
  map {U V} g := homOfLE (by
    rintro _ ⟨x, rfl⟩
    exact ⟨g.left x, by
      exact congrArg (fun f : U.left ⟶ S => f x) g.w⟩)

instance Small.openRangeFunctor_faithful (S : Scheme.{u}) :
    (Small.openRangeFunctor S).Faithful where
  map_injective {U V} f g _ := by
    letI : IsOpenImmersion V.hom := V.prop
    apply MorphismProperty.Over.Hom.ext
    exact (cancel_mono V.hom).mp (f.w.trans g.w.symm)

instance Small.openRangeFunctor_full (S : Scheme.{u}) :
    (Small.openRangeFunctor S).Full where
  map_surjective {U V} i := by
    letI : IsOpenImmersion U.hom := U.prop
    letI : IsOpenImmersion V.hom := V.prop
    let l : U.left ⟶ V.left :=
      @IsOpenImmersion.lift V.left U.left S V.hom U.hom V.prop i.le
    refine ⟨MorphismProperty.Over.homMk (A := U) (B := V) l
      (IsOpenImmersion.lift_fac V.hom U.hom i.le), ?_⟩
    exact Subsingleton.elim _ _

/-- Open images give a fully faithful embedding into the `u`-small category
of opens; the category of all open immersions itself need not be `u`-small. -/
instance Small.essentiallySmall (S : Scheme.{u}) :
    EssentiallySmall.{u} S.smallZariskiSite :=
  essentiallySmall_of_fully_faithful (Small.openRangeFunctor S)

namespace SmallToBig

variable {S T : Scheme.{u}}

/-- The relocalization functor from the small Zariski site of `T` to the big
Zariski slice site over `S`. -/
abbrev relocalizationFunctor (f : T ⟶ S) : T.smallZariskiSite ⥤ S.bigZariskiSite :=
  MorphismProperty.Over.forget @IsOpenImmersion ⊤ T ⋙ Over.map f

/-- The small Zariski site has all finite connected limits. -/
instance hasFiniteConnectedLimits (T : Scheme.{u}) :
    HasFiniteConnectedLimits T.smallZariskiSite := by
  infer_instance

/-- Zariski relocalization preserves all finite connected limits. -/
instance Relocalization.preservesFiniteConnectedLimits (f : T ⟶ S) :
    PreservesFiniteConnectedLimits (relocalizationFunctor f) := by
  infer_instance

/-- The relocalization functor is continuous for the small-to-big Zariski topologies. -/
instance relocalizationFunctor_isContinuous (f : T ⟶ S) :
    Functor.IsContinuous (relocalizationFunctor f) T.smallZariskiTopology
      S.bigZariskiTopology := by
  letI : RepresentablyFlat (MorphismProperty.Over.forget @IsOpenImmersion ⊤ T) :=
    flat_of_preservesFiniteLimits _
  letI : Functor.IsContinuous (MorphismProperty.Over.forget @IsOpenImmersion ⊤ T)
      T.smallZariskiTopology T.bigZariskiTopology :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreservingOfFlat _ _)
      (Functor.coverPreserving_restrictedTopology _ _)
  exact Functor.isContinuous_comp (MorphismProperty.Over.forget @IsOpenImmersion ⊤ T)
    (Over.map f) T.smallZariskiTopology T.bigZariskiTopology S.bigZariskiTopology

/-- The relocalization functor is cocontinuous for the small-to-big Zariski topologies. -/
instance relocalizationFunctor_isCocontinuous (f : T ⟶ S) :
    Functor.IsCocontinuous (relocalizationFunctor f) T.smallZariskiTopology
      S.bigZariskiTopology := by
  exact isCocontinuous_comp
    (MorphismProperty.Over.forget @IsOpenImmersion ⊤ T) (Over.map f)
    T.smallZariskiTopology T.bigZariskiTopology

/-- The opposite relocalization functor has the left Kan extensions used by lower shriek.
The small Zariski site is essentially `u`-small (open subsets of `T`), and its
comma categories have `u`-small hom sets. The coefficient universe must support
these colimits; an arbitrary smaller `Type w` need not do so. -/
instance relocalizationFunctor_op_hasLeftKanExtension
    (f : T ⟶ S) [UnivLE.{u, w}] (P : T.smallZariskiSiteᵒᵖ ⥤ Type w) :
    (relocalizationFunctor f).op.HasLeftKanExtension P := by
  letI : (relocalizationFunctor f).op.HasPointwiseLeftKanExtension P := by
    intro U
    letI : HasColimitsOfShape (CostructuredArrow (relocalizationFunctor f).op U)
        (Type w) := hasColimitsOfShape_of_essentiallySmall.{u} _ _
    infer_instance
  exact Functor.HasLeftKanExtension.mk
    ((relocalizationFunctor f).op.pointwiseLeftKanExtension P)
    ((relocalizationFunctor f).op.pointwiseLeftKanExtensionUnit P)

/-- The opposite relocalization functor has the pointwise right Kan extensions used by direct image.
As for left Kan extension, the coefficient universe must support `u`-small limits. -/
instance relocalizationFunctor_op_hasPointwiseRightKanExtension
    (f : T ⟶ S) [UnivLE.{u, w}] (P : T.smallZariskiSiteᵒᵖ ⥤ Type w) :
    (relocalizationFunctor f).op.HasPointwiseRightKanExtension P := by
  intro U
  letI : HasLimitsOfShape (StructuredArrow U (relocalizationFunctor f).op)
      (Type w) := hasLimitsOfShape_of_essentiallySmall.{u} _ _
  infer_instance

/-- The inverse-image functor on sheaves induced by Zariski relocalization. -/
abbrev inverseImage (f : T ⟶ S) :
    Sheaf S.bigZariskiTopology (Type w) ⥤ Sheaf T.smallZariskiTopology (Type w) :=
  (relocalizationFunctor f).sheafPushforwardContinuous (Type w)
    T.smallZariskiTopology S.bigZariskiTopology

/-- The inverse image is computed by evaluation on the same open scheme over `S`. -/
theorem inverseImage_obj_obj
    (f : T ⟶ S) (𝒢 : Sheaf S.bigZariskiTopology (Type w)) (U : T.smallZariskiSite) :
    ((inverseImage f).obj 𝒢).1.obj (op U) =
      𝒢.1.obj (op ((relocalizationFunctor f).obj U)) := sorry

/-- The inverse-image computation as a canonical objectwise isomorphism. -/
noncomputable def inverseImage_objObjIso
    (f : T ⟶ S) (𝒢 : Sheaf S.bigZariskiTopology (Type w)) (U : T.smallZariskiSite) :
    ((inverseImage f).obj 𝒢).1.obj (op U) ≅
      𝒢.1.obj (op ((relocalizationFunctor f).obj U)) :=
  Functor.sheafPushforwardContinuousObjObjIso (relocalizationFunctor f) (Type w) 𝒢 U

/-- The inverse-image objectwise comparison is an isomorphism. -/
theorem inverseImage_objObjIso_hom_isIso
    (f : T ⟶ S) (𝒢 : Sheaf S.bigZariskiTopology (Type w)) (U : T.smallZariskiSite) :
    IsIso ((inverseImage_objObjIso f 𝒢 U).hom) := sorry

/-- The inverse-image objectwise comparison is natural in the small Zariski object. -/
theorem inverseImage_objObjIso_naturality
    (f : T ⟶ S) (𝒢 : Sheaf S.bigZariskiTopology (Type w))
    {U V : T.smallZariskiSite} (φ : U ⟶ V) :
    (inverseImage_objObjIso f 𝒢 V).hom ≫
        𝒢.1.map ((relocalizationFunctor f).map φ).op =
      ((inverseImage f).obj 𝒢).1.map φ.op ≫
        (inverseImage_objObjIso f 𝒢 U).hom := sorry

/-- The lower-shriek functor on small-to-big Zariski sheaves. -/
abbrev lowerShriek (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type w)] [UnivLE.{u, w}] :
    Sheaf T.smallZariskiTopology (Type w) ⥤ Sheaf S.bigZariskiTopology (Type w) :=
  (relocalizationFunctor f).sheafPullback (Type w)
    T.smallZariskiTopology S.bigZariskiTopology

/-- The canonical lower-shriek/inverse-image adjunction. -/
noncomputable def lowerShriekAdjunction (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type w)] [UnivLE.{u, w}] :
    lowerShriek f ⊣ inverseImage f :=
  (relocalizationFunctor f).sheafAdjunctionContinuous (Type w)
    T.smallZariskiTopology S.bigZariskiTopology

/-- The lower-shriek adjunction agrees with the canonical continuous-site adjunction. -/
theorem lowerShriekAdjunction_def (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type w)] [UnivLE.{u, w}] :
    lowerShriekAdjunction f =
      (relocalizationFunctor f).sheafAdjunctionContinuous (Type w)
        T.smallZariskiTopology S.bigZariskiTopology := rfl

/-- The inverse image is a right adjoint whenever lower shriek is available. -/
theorem inverseImage_isRightAdjoint (f : T ⟶ S) [UnivLE.{u, w}]
    [HasWeakSheafify S.bigZariskiTopology (Type w)] :
    (inverseImage.{u, w} f).IsRightAdjoint :=
  (lowerShriekAdjunction f).isRightAdjoint

/-- The direct-image functor presented by cocontinuous Zariski relocalization. -/
abbrev directImage (f : T ⟶ S) [UnivLE.{u, w}] :
    Sheaf T.smallZariskiTopology (Type w) ⥤ Sheaf S.bigZariskiTopology (Type w) :=
  (relocalizationFunctor f).sheafPushforwardCocontinuous (Type w)
    T.smallZariskiTopology S.bigZariskiTopology

/-- The relocalization inverse image preserves finite limits. -/
instance inverseImage_preservesFiniteLimits (f : T ⟶ S) :
    PreservesFiniteLimits (inverseImage f) := sorry

/-- The bundled morphism of topoi presented by Zariski relocalization. -/
noncomputable def morphismOfTopoi (f : T ⟶ S)
    [HasSheafify T.smallZariskiTopology (Type w)] [UnivLE.{u, w}] :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, w}
      S.bigZariskiTopology T.smallZariskiTopology where
  inverseImageFunctor :=
    LeftExactFunctor.of (inverseImage f)
  pushforward := directImage f
  adjunction :=
    (relocalizationFunctor f).sheafAdjunctionCocontinuous (Type w)
      T.smallZariskiTopology S.bigZariskiTopology

/-- The inverse-image projection of the bundled Zariski relocalization morphism. -/
@[simp]
theorem morphismOfTopoi_inverseImage (f : T ⟶ S)
    [HasSheafify T.smallZariskiTopology (Type w)] [UnivLE.{u, w}] :
    (morphismOfTopoi f)⁻¹ = inverseImage f := rfl

/-- The direct-image projection of the bundled Zariski relocalization morphism. -/
@[simp]
theorem morphismOfTopoi_pushforward (f : T ⟶ S)
    [HasSheafify T.smallZariskiTopology (Type w)] [UnivLE.{u, w}] :
    (morphismOfTopoi f).pushforward = directImage f := rfl

/-- The inverse-image computation through the bundled relocalization morphism. -/
noncomputable def morphismOfTopoi_inverseImage_objObjIso
    (f : T ⟶ S) [HasSheafify T.smallZariskiTopology (Type w)] [UnivLE.{u, w}]
    (𝒢 : Sheaf S.bigZariskiTopology (Type w)) (U : T.smallZariskiSite) :
    (((morphismOfTopoi f)⁻¹).obj 𝒢).1.obj (op U) ≅
      𝒢.1.obj (op ((relocalizationFunctor f).obj U)) :=
  eqToIso (congrArg (fun F => (F.obj 𝒢).1.obj (op U))
    (morphismOfTopoi_inverseImage f)) ≪≫ inverseImage_objObjIso f 𝒢 U

/-- The lower-shriek adjunction with the inverse-image projection of the bundled morphism. -/
noncomputable def lowerShriekAdjunction_via_morphism (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type w)] [UnivLE.{u, w}]
    [HasSheafify T.smallZariskiTopology (Type w)] :
    lowerShriek f ⊣ (morphismOfTopoi f)⁻¹ :=
  (lowerShriekAdjunction f).ofNatIsoRight
    (eqToIso (morphismOfTopoi_inverseImage f)).symm

section Identity

variable (S : Scheme.{u})

/-- The identity-base relocalization is a morphism of small-to-big Zariski sites. -/
instance identity_isMorphismOfSites :
    CategoryTheory.IsMorphismOfSites S.smallZariskiTopology S.bigZariskiTopology
      (relocalizationFunctor (𝟙 S)) := sorry

/-- The inverse image of the identity-base small-to-big site morphism preserves finite limits. -/
instance identity_sheafPullback_preservesFiniteLimits :
    PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).sheafPullback (Type (u + 1))
        S.smallZariskiTopology S.bigZariskiTopology) := sorry

/-- The morphism of topoi induced by the identity-base small-to-big Zariski site morphism. -/
noncomputable def siteMorphismOfTopoi :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, u + 1}
      S.smallZariskiTopology S.bigZariskiTopology :=
  Functor.morphismOfTopoiInOfContinuous.{u + 1, u + 1, u + 1, u, u}
    (relocalizationFunctor (𝟙 S)) S.smallZariskiTopology S.bigZariskiTopology

/-- The identity-base small-to-big site morphism is a retraction of the
relocalization morphism of topoi. -/
theorem siteMorphismOfTopoi_comp_morphismOfTopoi_id :
    MorphismOfTopoiIn.comp (siteMorphismOfTopoi S) (morphismOfTopoi.{u, u + 1} (𝟙 S)) =
      MorphismOfTopoiIn.id S.smallZariskiTopology := sorry

/-- The direct image of the identity-base site morphism is computed by evaluation on relocalized
small Zariski objects. -/
theorem siteMorphismOfTopoi_pushforward_obj_obj
    (𝒢 : Sheaf S.bigZariskiTopology (Type (u + 1))) (U : S.smallZariskiSite) :
    ((siteMorphismOfTopoi S).pushforward.obj 𝒢).1.obj (op U) =
      𝒢.1.obj (op ((relocalizationFunctor (𝟙 S)).obj U)) := sorry

end Identity

end SmallToBig
end Zariski
end AlgebraicGeometry.Scheme
