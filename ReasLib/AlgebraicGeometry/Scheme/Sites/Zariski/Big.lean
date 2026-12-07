module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import ReasLib.CategoryTheory.Sites.Pullback.FiniteConnectedLimits
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations

/-!
# Big Zariski sheaf functors

This leaf packages the slice-site functors associated with a morphism of schemes on
the big Zariski topology.  The underlying categorical data is the canonical
`Over.map`/`Over.pullback` adjunction.  Both the cocontinuous and continuous
direct-image presentations are exposed, together with objectwise computation,
naturality, and finite-limit APIs for downstream use.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

namespace AlgebraicGeometry
namespace Scheme
namespace Zariski
namespace Big

variable {S T : Scheme.{u}}

/-- Postcomposition on the big Zariski slice categories. -/
abbrev map (f : T ⟶ S) : Over T ⥤ Over S :=
  Over.map f

/-- Pullback on the big Zariski slice categories. -/
abbrev pullback (f : T ⟶ S) : Over S ⥤ Over T :=
  Over.pullback f

/-- The postcomposition functor is continuous for the big Zariski slice topologies. -/
instance map_isContinuous (f : T ⟶ S) :
    (map f).IsContinuous T.bigZariskiTopology S.bigZariskiTopology := by
  infer_instance

/-- The postcomposition functor is cocontinuous for the big Zariski slice topologies. -/
instance map_isCocontinuous (f : T ⟶ S) :
    (map f).IsCocontinuous T.bigZariskiTopology S.bigZariskiTopology := by
  infer_instance

/-- The canonical postcomposition-pullback adjunction on big Zariski slices. -/
abbrev mapPullbackAdjunction (f : T ⟶ S) :
    map f ⊣ pullback f :=
  Over.mapPullbackAdj f

/-- The map-pullback adjunction is the canonical adjunction on over-categories. -/
theorem mapPullbackAdjunction_def (f : T ⟶ S) :
    mapPullbackAdjunction f = Over.mapPullbackAdj f := rfl

/-- Pullback is continuous for the big Zariski slice topologies. -/
instance pullback_isContinuous (f : T ⟶ S) :
    (pullback f).IsContinuous S.bigZariskiTopology T.bigZariskiTopology := by
  infer_instance

/-- The postcomposition presentation has the left Kan extensions used by lower shriek. -/
instance map_op_hasLeftKanExtension
    (f : T ⟶ S) (P : (Over T)ᵒᵖ ⥤ Type (u + 1)) :
    (map f).op.HasLeftKanExtension P := by
  letI : (map f).op.HasPointwiseLeftKanExtension P := fun _ => inferInstance
  exact Functor.HasLeftKanExtension.mk
    ((map f).op.pointwiseLeftKanExtension P)
    ((map f).op.pointwiseLeftKanExtensionUnit P)

/-- The postcomposition presentation has pointwise right Kan extensions used by direct-image
computations. -/
instance map_op_hasPointwiseRightKanExtension
    (f : T ⟶ S) (P : (Over T)ᵒᵖ ⥤ Type (u + 1)) :
    (map f).op.HasPointwiseRightKanExtension P := by
  infer_instance

/-- The inverse-image functor on big Zariski sheaves.  The coefficient universe is
parametric: this continuous presentation only precomposes presheaves and therefore
needs no size assumption on `w`. -/
abbrev inverseImage (f : T ⟶ S) :
    Sheaf S.bigZariskiTopology (Type w) ⥤
      Sheaf T.bigZariskiTopology (Type w) :=
  (map f).sheafPushforwardContinuous (Type w)
    T.bigZariskiTopology S.bigZariskiTopology

/-- The inverse image is computed by evaluation on the postcomposed slice object. -/
theorem inverseImage_obj_obj
    (f : T ⟶ S)
    (𝒢 : Sheaf S.bigZariskiTopology (Type w)) (U : Over T) :
    (((inverseImage f).obj 𝒢).obj.obj (op U)) =
      𝒢.obj.obj (op ((map f).obj U)) := sorry

/-- The inverse-image computation as a canonical objectwise isomorphism. -/
noncomputable def inverseImage_objObjIso
    (f : T ⟶ S)
    (𝒢 : Sheaf S.bigZariskiTopology (Type w)) (U : Over T) :
    (((inverseImage f).obj 𝒢).obj.obj (op U)) ≅
      𝒢.obj.obj (op ((map f).obj U)) :=
  Functor.sheafPushforwardContinuousObjObjIso (map f) (Type w) 𝒢 U

/-- The inverse-image objectwise comparison is an isomorphism on its hom component. -/
theorem inverseImage_objObjIso_hom_isIso
    (f : T ⟶ S)
    (𝒢 : Sheaf S.bigZariskiTopology (Type w)) (U : Over T) :
    IsIso ((inverseImage_objObjIso f 𝒢 U).hom) := by infer_instance

/-- The inverse-image objectwise comparison is natural in the slice object. -/
theorem inverseImage_objObjIso_naturality
    (f : T ⟶ S)
    (𝒢 : Sheaf S.bigZariskiTopology (Type w))
    {U V : Over T} (φ : U ⟶ V) :
    (inverseImage_objObjIso f 𝒢 V).hom ≫
        𝒢.obj.map ((map f).map φ).op =
      ((inverseImage f).obj 𝒢).obj.map φ.op ≫
        (inverseImage_objObjIso f 𝒢 U).hom := sorry

/-- The direct-image functor on big Zariski sheaves, presented cocontinuously. -/
abbrev directImage (f : T ⟶ S) :
    Sheaf T.bigZariskiTopology (Type (u + 1)) ⥤
      Sheaf S.bigZariskiTopology (Type (u + 1)) :=
  (map f).sheafPushforwardCocontinuous (Type (u + 1))
    T.bigZariskiTopology S.bigZariskiTopology

/-- The bundled morphism of topoi presented by big Zariski postcomposition. -/
noncomputable def morphismOfTopoi (f : T ⟶ S) :
    MorphismOfTopoiIn S.bigZariskiTopology T.bigZariskiTopology where
  inverseImageFunctor :=
    LeftExactFunctor.of (inverseImage f)
  pushforward := directImage f
  adjunction :=
    (map f).sheafAdjunctionCocontinuous (Type (u + 1))
      T.bigZariskiTopology S.bigZariskiTopology

/-- The inverse-image projection of the bundled big Zariski morphism. -/
@[simp]
theorem morphismOfTopoi_inverseImage (f : T ⟶ S) :
    (morphismOfTopoi f)⁻¹ = inverseImage f := rfl

/-- The direct-image projection of the bundled big Zariski morphism. -/
@[simp]
theorem morphismOfTopoi_pushforward (f : T ⟶ S) :
    (morphismOfTopoi f).pushforward = directImage f := rfl

/-- Big Zariski morphisms of topoi compose along composition of scheme morphisms. -/
theorem morphismOfTopoi_comp
    {R S T : Scheme.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    MorphismOfTopoiIn.comp (morphismOfTopoi g) (morphismOfTopoi f) =
      morphismOfTopoi (f ≫ g) := sorry

/-- The direct-image functor presented by the continuous pullback right adjoint. -/
abbrev continuousDirectImage (f : T ⟶ S) :
    Sheaf T.bigZariskiTopology (Type w) ⥤
      Sheaf S.bigZariskiTopology (Type w) :=
  (pullback f).sheafPushforwardContinuous (Type w)
    S.bigZariskiTopology T.bigZariskiTopology

/-- The continuous direct image is computed by evaluation on the pullback slice object. -/
theorem continuousDirectImage_obj_obj
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type w)) (U : Over S) :
    (((continuousDirectImage f).obj ℱ).obj.obj (op U)) =
      ℱ.obj.obj (op ((pullback f).obj U)) := sorry

/-- The continuous direct-image computation as a canonical objectwise isomorphism. -/
noncomputable def continuousDirectImage_objObjIso
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type w)) (U : Over S) :
    (((continuousDirectImage f).obj ℱ).obj.obj (op U)) ≅
      ℱ.obj.obj (op ((pullback f).obj U)) :=
  Functor.sheafPushforwardContinuousObjObjIso (pullback f) (Type w) ℱ U

/-- The continuous direct-image objectwise comparison is an isomorphism on its hom component. -/
theorem continuousDirectImage_objObjIso_hom_isIso
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type w)) (U : Over S) :
    IsIso ((continuousDirectImage_objObjIso f ℱ U).hom) := by infer_instance

/-- Restriction of the opposite map-pullback adjunction to sheaves. This
construction uses precomposition on both sides, so it works in the original
coefficient universe without a right Kan extension or a sheafification choice. -/
noncomputable def continuousDirectImageAdjunction (f : T ⟶ S) :
    inverseImage.{u, w} f ⊣ continuousDirectImage.{u, w} f :=
  ((mapPullbackAdjunction f).op.whiskerLeft (Type w)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf S.bigZariskiTopology (Type w))
    (fullyFaithfulSheafToPresheaf T.bigZariskiTopology (Type w))
    ((map f).sheafPushforwardContinuousCompSheafToPresheafIso (Type w)
      T.bigZariskiTopology S.bigZariskiTopology).symm
    ((pullback f).sheafPushforwardContinuousCompSheafToPresheafIso (Type w)
      S.bigZariskiTopology T.bigZariskiTopology).symm

/-- Precomposition preserves finite limits of sheaves in every coefficient universe. -/
instance inverseImage_preservesFiniteLimits (f : T ⟶ S) :
    PreservesFiniteLimits (inverseImage.{u, w} f) := by
  letI : PreservesFiniteLimits
      (inverseImage.{u, w} f ⋙ sheafToPresheaf T.bigZariskiTopology (Type w)) :=
    preservesFiniteLimits_of_natIso
      ((map f).sheafPushforwardContinuousCompSheafToPresheafIso (Type w)
        T.bigZariskiTopology S.bigZariskiTopology).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (inverseImage f)
    (sheafToPresheaf T.bigZariskiTopology (Type w))

/-- The big Zariski geometric morphism in any coefficient universe, using the
continuous pullback presentation of direct image (Stacks, Tag 0210).
No limits over the large category of all schemes are selected. -/
noncomputable def continuousMorphismOfTopoi (f : T ⟶ S) :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, w}
      S.bigZariskiTopology T.bigZariskiTopology where
  inverseImageFunctor := LeftExactFunctor.of (inverseImage f)
  pushforward := continuousDirectImage f
  adjunction := continuousDirectImageAdjunction f

@[simp]
theorem continuousMorphismOfTopoi_inverseImage (f : T ⟶ S) :
    (continuousMorphismOfTopoi.{u, w} f)⁻¹ = inverseImage f := rfl

@[simp]
theorem continuousMorphismOfTopoi_pushforward (f : T ⟶ S) :
    (continuousMorphismOfTopoi.{u, w} f).pushforward = continuousDirectImage f := rfl

/-- The cocontinuous direct image is canonically identified with the continuous right-adjoint
presentation. -/
noncomputable def continuousDirectImageIsoDirectImage (f : T ⟶ S) :
    continuousDirectImage f ≅ directImage f :=
  Functor.ContinuousRightAdjoint.pushforwardContinuousIso
    (map f) (pullback f) (Type (u + 1)) (mapPullbackAdjunction f)

/-- The cocontinuous direct-image presentation agrees with the continuous pullback presentation. -/
noncomputable def directImageIsoPullbackPresentation (f : T ⟶ S) :
    directImage f ≅ continuousDirectImage f :=
  (continuousDirectImageIsoDirectImage f).symm

/-- The continuous/cocontinuous direct-image comparison is the canonical right-adjoint
comparison attached to `mapPullbackAdjunction`. -/
theorem continuousDirectImageIsoDirectImage_def (f : T ⟶ S) :
    continuousDirectImageIsoDirectImage f =
      Functor.ContinuousRightAdjoint.pushforwardContinuousIso
        (map f) (pullback f) (Type (u + 1)) (mapPullbackAdjunction f) := sorry

/-- The cocontinuous direct image is computed by evaluation on the pullback slice object. -/
noncomputable def directImage_objObjIso
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type (u + 1))) (U : Over S) :
    (((directImage f).obj ℱ).obj.obj (op U)) ≅
      ℱ.obj.obj (op ((pullback f).obj U)) :=
  Functor.ContinuousRightAdjoint.pushforwardCocontinuousObjObjIso
    (map f) (pullback f) (Type (u + 1)) (mapPullbackAdjunction f) ℱ U

/-- The cocontinuous direct-image objectwise comparison is an isomorphism. -/
theorem directImage_objObjIso_hom_isIso
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type (u + 1))) (U : Over S) :
    IsIso ((directImage_objObjIso f ℱ U).hom) := sorry

/-- The cocontinuous direct-image comparison is natural in the slice object. -/
theorem directImage_objObjIso_naturality
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type (u + 1)))
    {U V : Over S} (φ : U ⟶ V) :
    (directImage_objObjIso f ℱ V).hom ≫
        ℱ.obj.map ((pullback f).map φ).op =
      ((directImage f).obj ℱ).obj.map φ.op ≫
        (directImage_objObjIso f ℱ U).hom := sorry

/-- The continuous direct-image comparison is natural in the slice object. -/
theorem continuousDirectImage_objObjIso_naturality
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type w))
    {U V : Over S} (φ : U ⟶ V) :
    (continuousDirectImage_objObjIso f ℱ V).hom ≫
        ℱ.obj.map ((pullback f).map φ).op =
      ((continuousDirectImage f).obj ℱ).obj.map φ.op ≫
        (continuousDirectImage_objObjIso f ℱ U).hom := sorry

/-- The bundled inverse-image computation on every big Zariski slice object. -/
noncomputable def morphismOfTopoi_inverseImage_objObjIso
    (f : T ⟶ S)
    (𝒢 : Sheaf S.bigZariskiTopology (Type (u + 1))) (U : Over T) :
    (((morphismOfTopoi f)⁻¹).obj 𝒢).obj.obj (op U) ≅
      𝒢.obj.obj (op ((map f).obj U)) :=
  eqToIso (congrArg (fun F => (F.obj 𝒢).obj.obj (op U))
    (morphismOfTopoi_inverseImage f)) ≪≫ inverseImage_objObjIso f 𝒢 U

/-- The bundled direct-image computation on every big Zariski slice object. -/
noncomputable def morphismOfTopoi_pushforward_objObjIso
    (f : T ⟶ S)
    (ℱ : Sheaf T.bigZariskiTopology (Type (u + 1))) (U : Over S) :
    (((morphismOfTopoi f).pushforward.obj ℱ).obj.obj (op U)) ≅
      ℱ.obj.obj (op ((pullback f).obj U)) :=
  eqToIso (congrArg (fun F => (F.obj ℱ).obj.obj (op U))
    (morphismOfTopoi_pushforward f)) ≪≫ directImage_objObjIso f ℱ U

/-- The bundled direct image agrees with the continuous pullback presentation. -/
noncomputable def morphismOfTopoi_pushforwardIsoPullbackPresentation (f : T ⟶ S) :
    (morphismOfTopoi f).pushforward ≅ continuousDirectImage f :=
  eqToIso (morphismOfTopoi_pushforward f) ≪≫ directImageIsoPullbackPresentation f

/-- The lower-shriek functor on big Zariski sheaves. -/
abbrev lowerShriek (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type (u + 1))] :
    Sheaf T.bigZariskiTopology (Type (u + 1)) ⥤
      Sheaf S.bigZariskiTopology (Type (u + 1)) :=
  (map f).sheafPullback (Type (u + 1))
    T.bigZariskiTopology S.bigZariskiTopology

/-- The lower-shriek functor is a left adjoint whenever the target sheafification exists. -/
theorem lowerShriek_isLeftAdjoint (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type (u + 1))] :
    (lowerShriek f).IsLeftAdjoint := sorry

/-- The canonical lower-shriek/inverse-image adjunction on big Zariski sheaves. -/
noncomputable def lowerShriekAdjunction (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type (u + 1))] :
    lowerShriek f ⊣ inverseImage f :=
  (map f).sheafAdjunctionContinuous (Type (u + 1))
    T.bigZariskiTopology S.bigZariskiTopology

/-- The lower-shriek adjunction with the inverse-image projection of the bundled morphism. -/
noncomputable def lowerShriekAdjunction_via_morphism (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type (u + 1))] :
    lowerShriek f ⊣ (morphismOfTopoi f)⁻¹ :=
  (lowerShriekAdjunction f).ofNatIsoRight
    (eqToIso (morphismOfTopoi_inverseImage f)).symm

/-- Lower shriek on big Zariski sheaves preserves pullbacks. -/
theorem lowerShriek_preservesPullbacks (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type (u + 1))] :
    PreservesLimitsOfShape WalkingCospan (lowerShriek f) := sorry

/-- Lower shriek on big Zariski sheaves preserves equalizers. -/
theorem lowerShriek_preservesEqualizers (f : T ⟶ S)
    [HasWeakSheafify S.bigZariskiTopology (Type (u + 1))] :
    PreservesLimitsOfShape WalkingParallelPair (lowerShriek f) := sorry

/-- The big Zariski inverse image is a right adjoint. -/
theorem inverseImage_isRightAdjoint (f : T ⟶ S) :
    (inverseImage f).IsRightAdjoint := sorry


/-! ## Sheafification from the actual small open sites

Only the categories `T.Opens` are small. No smallness of `Over S` is used.
The coefficient hypothesis below is a reflector on each of these small sites;
mathlib supplies it for `Type u` and `AddCommGrpCat.{u}`.
-/

section LocalSheafification

open Functor

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v v'
variable (A : Type v) [Category.{v'} A]
variable [∀ X : Scheme.{u}, HasSheafify (_root_.Opens.grothendieckTopology X) A]

/-- Intersections of open subschemes preserve compatible families. -/
theorem restrictFunctor_compatiblePreserving (X : Scheme.{u}) :
    CompatiblePreserving X.bigZariskiTopology X.restrictFunctor := by
  constructor
  intro Q Z R x hx Y₁ Y₂ V f₁ f₂ g₁ g₂ hg₁ hg₂ he
  obtain ⟨l, hl₁, hl₂⟩ := (isPullback_opens_inf Y₁ Y₂).exists_lift
    f₁.left f₂.left (f₁.w.trans f₂.w.symm)
  let k : V ⟶ X.restrictFunctor.obj (Y₁ ⊓ Y₂) :=
    Over.homMk l (by
      change l ≫ (Y₁ ⊓ Y₂).ι = V.hom
      rw [← Scheme.homOfLE_ι X inf_le_left, ← Category.assoc, hl₁]
      exact f₁.w)
  have hk₁ : k ≫ X.restrictFunctor.map (homOfLE inf_le_left) = f₁ := by
    apply Over.OverMorphism.ext
    exact hl₁
  have hk₂ : k ≫ X.restrictFunctor.map (homOfLE inf_le_right) = f₂ := by
    apply Over.OverMorphism.ext
    exact hl₂
  have h := hx (homOfLE (show Y₁ ⊓ Y₂ ≤ Y₁ from inf_le_left))
    (homOfLE (show Y₁ ⊓ Y₂ ≤ Y₂ from inf_le_right)) hg₁ hg₂ (Subsingleton.elim _ _)
  change Q.obj.map (X.restrictFunctor.map (homOfLE inf_le_left)).op (x g₁ hg₁) =
    Q.obj.map (X.restrictFunctor.map (homOfLE inf_le_right)).op (x g₂ hg₂) at h
  simpa only [← Functor.map_comp_apply, ← op_comp, hk₁, hk₂] using
    congrArg (Q.obj.map k.op) h

/-- A covering sieve of opens gives an actual Zariski covering of schemes. -/
theorem restrictFunctor_coverPreserving (X : Scheme.{u}) :
    CoverPreserving (_root_.Opens.grothendieckTopology X) X.bigZariskiTopology
      X.restrictFunctor := by
  constructor
  intro W R hR
  rw [GrothendieckTopology.mem_over_iff, mem_grothendieckTopology_iff]
  let 𝒰 : Scheme.OpenCover (W : Scheme.{u}) :=
    { I₀ := Σ V : X.Opens, {i : V ⟶ W // R i}
      X := fun i => i.1
      f := fun i => X.homOfLE i.2.val.le
      mem₀ := by
        rw [presieve₀_mem_precoverage_iff]
        refine ⟨?_, fun i => inferInstance⟩
        intro x
        obtain ⟨V, i, hi, hx⟩ := hR x.val x.property
        exact ⟨⟨V, i, hi⟩, ⟨x.val, hx⟩, by apply Subtype.ext; simp⟩ }
  refine ⟨𝒰, ?_⟩
  rintro _ _ ⟨i⟩
  rw [Sieve.overEquiv_iff]
  refine ⟨i.1, i.2.val, Over.homMk (𝟙 _) ?_, i.2.property, ?_⟩
  · simp [𝒰]
  · ext
    simp [𝒰]

/-- The actual small open site maps continuously to the big Zariski site. -/
instance restrictFunctor_isContinuous (X : Scheme.{u}) :
    X.restrictFunctor.IsContinuous (_root_.Opens.grothendieckTopology X)
      X.bigZariskiTopology :=
  Functor.isContinuous_of_coverPreserving (restrictFunctor_compatiblePreserving X)
    (restrictFunctor_coverPreserving X)

/-- The actual open subschemes of a big-site object, still regarded over `S`. -/
def openDiagram (S : Scheme.{u}) (U : Over S) : U.left.Opens ⥤ Over S :=
  U.left.restrictFunctor ⋙ Over.map U.hom

/-- Postcomposing the open subschemes over `U` preserves the sheaf condition. -/
instance openDiagram_isContinuous (S : Scheme.{u}) (U : Over S) :
    (openDiagram S U).IsContinuous (_root_.Opens.grothendieckTopology U.left)
      S.bigZariskiTopology := by
  exact Functor.isContinuous_comp U.left.restrictFunctor (Over.map U.hom)
    (_root_.Opens.grothendieckTopology U.left) U.left.bigZariskiTopology S.bigZariskiTopology

/-- Restriction to the small open site of the source scheme. -/
abbrev onOpens {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) :=
  (openDiagram S U).op ⋙ P

/-- Sheafify on the small open site, in the original coefficient category. -/
abbrev localSheaf {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) :=
  (presheafToSheaf (_root_.Opens.grothendieckTopology U.left) A).obj
    (onOpens A P U)

/-- Restriction of a big-site arrow to an open in its target. -/
def openArrow {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) (W : V.left.Opens) :
    (openDiagram S U).obj (f.left ⁻¹ᵁ W) ⟶ (openDiagram S V).obj W :=
  Over.homMk (f.left ∣_ W) (by
    change (f.left ∣_ W) ≫ (W.ι ≫ V.hom) = (f.left ⁻¹ᵁ W).ι ≫ U.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w])

/-- Naturality of restriction to inverse images of opens. -/
theorem openArrow_naturality {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V : Over S} (f : U ⟶ V) {W W' : V.left.Opens} (i : W ⟶ W') :
    (onOpens A P V).map i.op ≫ P.map (openArrow f W).op =
      P.map (openArrow f W').op ≫
        (onOpens A P U).map ((TopologicalSpace.Opens.map f.left.base).map i).op := by
  change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
  rw [← P.map_comp, ← P.map_comp]
  congr 1
  apply congrArg Quiver.Hom.op
  apply Over.OverMorphism.ext
  exact morphismRestrict_homOfLE f.left W W' i.le

/-- The canonical map to the pushforward of the source's local sheafification. -/
def localRestriction {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V : Over S} (f : U ⟶ V) :
    onOpens A P V ⟶ (TopologicalSpace.Opens.map f.left.base).op ⋙
      (localSheaf A P U).obj :=
  ({ app := fun W => P.map (openArrow f W.unop).op
     naturality := fun _ _ i => openArrow_naturality A P f i.unop } :
      onOpens A P V ⟶ (TopologicalSpace.Opens.map f.left.base).op ⋙ onOpens A P U) ≫
    whiskerLeft (TopologicalSpace.Opens.map f.left.base).op
      (toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U))

/-- The map on local sheaves is the universal extension of restriction. -/
def localRestrictionLift {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V : Over S} (f : U ⟶ V) :
    (localSheaf A P V).obj ⟶ (TopologicalSpace.Opens.map f.left.base).op ⋙
      (localSheaf A P U).obj :=
  sheafifyLift (_root_.Opens.grothendieckTopology V.left)
    (localRestriction A P f)
    ((TopologicalSpace.Opens.map f.left.base).op_comp_isSheaf _ _ (localSheaf A P U))

/-- The local extension factors the original restriction map through the unit. -/
@[reassoc (attr := simp)]
theorem localRestrictionLift_fac {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V : Over S} (f : U ⟶ V) (W : V.left.Opens) :
    (toSheafify (_root_.Opens.grothendieckTopology V.left) (onOpens A P V)).app (op W) ≫
        (localRestrictionLift A P f).app (op W) =
      P.map (openArrow f W).op ≫
        (toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U)).app
          (op (f.left ⁻¹ᵁ W)) := by
  exact congr_app (toSheafify_sheafifyLift
    (_root_.Opens.grothendieckTopology V.left) (localRestriction A P f)
    ((TopologicalSpace.Opens.map f.left.base).op_comp_isSheaf _ _ (localSheaf A P U))) (op W)

/-- Local extensions respect composition by small-site uniqueness. -/
theorem localRestrictionLift_comp {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V W : Over S} (f : U ⟶ V) (g : V ⟶ W) :
    localRestrictionLift A P (f ≫ g) = localRestrictionLift A P g ≫
      whiskerLeft (TopologicalSpace.Opens.map g.left.base).op (localRestrictionLift A P f) := by
  apply sheafify_hom_ext (_root_.Opens.grothendieckTopology W.left) _ _
    ((TopologicalSpace.Opens.map (f ≫ g).left.base).op_comp_isSheaf _ _ (localSheaf A P U))
  ext E
  change (toSheafify _ _).app E ≫ (localRestrictionLift A P (f ≫ g)).app E =
    (toSheafify _ _).app E ≫ ((localRestrictionLift A P g).app E ≫
      (localRestrictionLift A P f).app (op (g.left ⁻¹ᵁ E.unop)))
  rw [localRestrictionLift_fac, ← Category.assoc,
    localRestrictionLift_fac, Category.assoc, localRestrictionLift_fac,
    ← Category.assoc, ← P.map_comp]
  congr 2
  apply congrArg Quiver.Hom.op
  apply Over.OverMorphism.ext
  exact morphismRestrict_comp f.left g.left E.unop

/-- Local extensions are natural in the presheaf. -/
theorem localRestrictionLift_map {S : Scheme.{u}}
    {P Q : (Over S)ᵒᵖ ⥤ A} (α : P ⟶ Q) {U V : Over S} (f : U ⟶ V) :
    localRestrictionLift A P f ≫ whiskerLeft (TopologicalSpace.Opens.map f.left.base).op
      (sheafifyMap (_root_.Opens.grothendieckTopology U.left)
        (whiskerLeft (openDiagram S U).op α)) =
      sheafifyMap (_root_.Opens.grothendieckTopology V.left)
        (whiskerLeft (openDiagram S V).op α) ≫ localRestrictionLift A Q f := by
  apply sheafify_hom_ext (_root_.Opens.grothendieckTopology V.left) _ _
    ((TopologicalSpace.Opens.map f.left.base).op_comp_isSheaf _ _ (localSheaf A Q U))
  simp only [← Category.assoc]
  rw [← toSheafify_naturality, Category.assoc]
  ext E
  simp only [NatTrans.comp_app, whiskerLeft_app, Category.assoc]
  rw [← Category.assoc, localRestrictionLift_fac,
    localRestrictionLift_fac, Category.assoc]
  have h := congr_app (toSheafify_naturality (_root_.Opens.grothendieckTopology U.left)
    (whiskerLeft (openDiagram S U).op α)) (op (f.left ⁻¹ᵁ E.unop))
  simp only [NatTrans.comp_app, whiskerLeft_app] at h
  erw [← h, ← Category.assoc, α.naturality, Category.assoc]
  rfl

/-- The local extension of an identity is an identity. -/
theorem localRestrictionLift_id {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) :
    localRestrictionLift A P (𝟙 U) = 𝟙 (localSheaf A P U).obj := by
  apply sheafify_hom_ext (_root_.Opens.grothendieckTopology U.left)
    _ _ (localSheaf A P U).property
  rw [Category.comp_id]
  change toSheafify _ _ ≫ sheafifyLift _ _ _ = _
  rw [toSheafify_sheafifyLift]
  ext W
  dsimp [localRestriction]
  have h : openArrow (𝟙 U) W.unop = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact morphismRestrict_id _
  rw [h]
  change P.map (𝟙 _) ≫ _ = _
  rw [P.map_id, Category.id_comp]
  rfl

/-- The prospective big-site value, a genuine object of `A`. -/
abbrev sheafificationValue {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) : A :=
  (localSheaf A P U).obj.obj (op ⊤)

/-- Restrict a sheafified section along a big-site arrow. The final map identifies
`f⁻¹(⊤)` with `⊤` by the unique inclusion of these equal opens. -/
def sheafificationRestriction {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V : Over S} (f : U ⟶ V) :
    sheafificationValue A P V ⟶ sheafificationValue A P U :=
  (localRestrictionLift A P f).app (op ⊤) ≫
    (localSheaf A P U).obj.map (homOfLE (by simp) :
      (⊤ : U.left.Opens) ⟶ f.left ⁻¹ᵁ (⊤ : V.left.Opens)).op

/-- Restriction on global sections is the top component of the local extension. -/
@[simp]
theorem sheafificationRestriction_eq {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V : Over S} (f : U ⟶ V) :
    sheafificationRestriction A P f = (localRestrictionLift A P f).app (op ⊤) := by
  change (localRestrictionLift A P f).app (op ⊤) ≫
    (localSheaf A P U).obj.map (𝟙 (op (⊤ : U.left.Opens))) = _
  erw [(localSheaf A P U).obj.map_id, Category.comp_id]


/-- Identity law for the specified restriction maps. -/
theorem sheafificationRestriction_id {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    (U : Over S) : sheafificationRestriction A P (𝟙 U) = 𝟙 _ := by
  rw [sheafificationRestriction_eq, localRestrictionLift_id]
  rfl

/-- Composition law for the specified restriction maps. -/
theorem sheafificationRestriction_comp {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V W : Over S} (f : U ⟶ V) (g : V ⟶ W) :
    sheafificationRestriction A P (f ≫ g) =
      sheafificationRestriction A P g ≫ sheafificationRestriction A P f := by
  simpa only [sheafificationRestriction_eq, NatTrans.comp_app, whiskerLeft_app,
    Functor.op_obj, Functor.comp_obj, TopologicalSpace.Opens.map_top] using
    congr_app (localRestrictionLift_comp A P f g) (op ⊤)

/-- The presheaf assembled from the small-site sheafifications on all `T/S`. -/
def sheafificationPresheaf {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) :
    (Over S)ᵒᵖ ⥤ A where
  obj U := sheafificationValue A P U.unop
  map f := sheafificationRestriction A P f.unop
  map_id U := sheafificationRestriction_id A P U.unop
  map_comp f g := sheafificationRestriction_comp A P g.unop f.unop

/-- Zariski descent for the assembled presheaf. Its restriction to the opens of
`T` is the local sheafification; Zariski covers are covers by open immersions. -/
theorem sheafificationPresheaf_isSheaf {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf S.bigZariskiTopology (sheafificationPresheaf A P) := by
  sorry


/-- The top open gives an explicit isomorphism with the original big-site object. -/
def openTopIso {S : Scheme.{u}} (U : Over S) :
    (openDiagram S U).obj ⊤ ≅ U :=
  Over.isoMk U.left.topIso (by rfl)

/-- The unit on sections: restrict to the top open, then use the small-site unit. -/
def sheafificationUnitApp {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) :
    P.obj (op U) ⟶ sheafificationValue A P U :=
  P.map (openTopIso U).hom.op ≫
    (toSheafify (_root_.Opens.grothendieckTopology U.left)
      (onOpens A P U)).app (op ⊤)

/-- Naturality of the unit in the big-site object. -/
theorem sheafificationUnitApp_naturality {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    {U V : Over S} (f : U ⟶ V) :
    P.map f.op ≫ sheafificationUnitApp A P U =
      sheafificationUnitApp A P V ≫ sheafificationRestriction A P f := by
  rw [sheafificationRestriction_eq]
  dsimp only [sheafificationUnitApp]
  rw [Category.assoc, localRestrictionLift_fac]
  simp only [← Category.assoc, ← P.map_comp]
  congr 2
  rw [← op_comp, ← op_comp]
  apply congrArg Quiver.Hom.op
  apply Over.OverMorphism.ext
  simp [openArrow, openTopIso, openDiagram]


/-- The specified big-site unit, with the small-site unit as its actual data. -/
def sheafificationUnit {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) :
    P ⟶ sheafificationPresheaf A P where
  app U := sheafificationUnitApp A P U.unop
  naturality _ _ f := sheafificationUnitApp_naturality A P f.unop

/-- The inclusion of an actual open subscheme as an arrow of the big site. -/
def openInclusion {S : Scheme.{u}} (U : Over S) (W : U.left.Opens) :
    (openDiagram S U).obj W ⟶ U := Over.homMk W.ι (by rfl)
/-- Compare sections of the local sheaf on an open with the assembled big presheaf. -/
def localComparisonApp {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    (U : Over S) (W : U.left.Opens) :
    (localSheaf A P U).obj.obj (op W) ⟶
      (sheafificationPresheaf A P).obj (op ((openDiagram S U).obj W)) :=
  (localRestrictionLift A P (openInclusion U W)).app (op W) ≫
    (localSheaf A P ((openDiagram S U).obj W)).obj.map
      (homOfLE (by exact W.ι_preimage_self.ge) :
        ⊤ ⟶ (openInclusion U W).left ⁻¹ᵁ W).op

/-- The local comparison respects inclusions of opens. -/
theorem localComparisonApp_naturality {S : Scheme.{u}}
    (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) {W W' : U.left.Opens} (i : W ⟶ W') :
    (localSheaf A P U).obj.map i.op ≫ localComparisonApp A P U W =
      localComparisonApp A P U W' ≫
        sheafificationRestriction A P ((openDiagram S U).map i) := by
  let j := openInclusion U W
  let j' := openInclusion U W'
  let q := (openDiagram S U).map i
  have hj : q ≫ j' = j := by
    apply Over.OverMorphism.ext
    exact Scheme.homOfLE_ι U.left i.le
  let a : (⊤ : ((openDiagram S U).obj W).left.Opens) ⟶ j.left ⁻¹ᵁ W' :=
    homOfLE (by
      change ⊤ ≤ W.ι ⁻¹ᵁ W'
      erw [← W.ι_preimage_self]
      exact W.ι.preimage_mono i.le)
  have hn := (localRestrictionLift A P j).naturality i.op
  change (localSheaf A P U).obj.map i.op ≫
    ((localRestrictionLift A P j).app (op W) ≫ _) = _
  erw [← Category.assoc, hn, Category.assoc]
  simp only [Functor.comp_map]
  erw [← (localSheaf A P ((openDiagram S U).obj W)).obj.map_comp]
  change (localRestrictionLift A P j).app (op W') ≫
    (localSheaf A P ((openDiagram S U).obj W)).obj.map a.op = _
  have hc := congr_app (localRestrictionLift_comp A P q j') (op W')
  let b : (⊤ : ((openDiagram S U).obj W).left.Opens) ⟶ (q ≫ j').left ⁻¹ᵁ W' :=
    homOfLE (by simpa only [hj] using a.le)
  have hpost := congrArg (fun k => k ≫
    (localSheaf A P ((openDiagram S U).obj W)).obj.map b.op) hc
  have hcongr (f g : ((openDiagram S U).obj W) ⟶ U) (h : f = g)
      (a : (⊤ : ((openDiagram S U).obj W).left.Opens) ⟶ f.left ⁻¹ᵁ W')
      (b : (⊤ : ((openDiagram S U).obj W).left.Opens) ⟶ g.left ⁻¹ᵁ W') :
      (localRestrictionLift A P f).app (op W') ≫
          (localSheaf A P ((openDiagram S U).obj W)).obj.map a.op =
        (localRestrictionLift A P g).app (op W') ≫
          (localSheaf A P ((openDiagram S U).obj W)).obj.map b.op := by
    subst g
    have hab : a = b := Subsingleton.elim _ _
    rw [hab]
  have hc' := (hcongr j (q ≫ j') hj.symm a b).trans hpost
  erw [hc']
  dsimp only [NatTrans.comp_app, whiskerLeft_app]
  erw [sheafificationRestriction_eq]
  change ((localRestrictionLift A P j').app (op W') ≫
      (localRestrictionLift A P q).app (op (j'.left ⁻¹ᵁ W'))) ≫ _ =
    ((localRestrictionLift A P j').app (op W') ≫
      (localSheaf A P ((openDiagram S U).obj W')).obj.map
        (homOfLE W'.ι_preimage_self.ge).op) ≫
          (localRestrictionLift A P q).app (op ⊤)
  let c : (⊤ : ((openDiagram S U).obj W').left.Opens) ⟶ j'.left ⁻¹ᵁ W' :=
    homOfLE W'.ι_preimage_self.ge
  have hb : b = (TopologicalSpace.Opens.map q.left.base).map c := Subsingleton.elim _ _
  have htail := (localRestrictionLift A P q).naturality c.op
  simp only [Functor.comp_map, Functor.op_map] at htail
  have ht : (localRestrictionLift A P q).app (op (j'.left ⁻¹ᵁ W')) ≫
        (localSheaf A P ((openDiagram S U).obj W)).obj.map b.op =
      (localSheaf A P ((openDiagram S U).obj W')).obj.map c.op ≫
        (localRestrictionLift A P q).app (op ⊤) := by
    simpa only [hb, Functor.comp_obj, Functor.op_obj,
      TopologicalSpace.Opens.map_top, Quiver.Hom.unop_op] using htail.symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => (localRestrictionLift A P j').app (op W') ≫ k) ht).trans
      (Category.assoc _ _ _).symm)

/-- The canonical comparison from the local sheaf to the restriction of the big presheaf. -/
def localComparison {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) :
    (localSheaf A P U).obj ⟶ onOpens A (sheafificationPresheaf A P) U where
  app E := localComparisonApp A P U E.unop
  naturality _ _ i := localComparisonApp_naturality A P U i.unop

/-- The local comparison identifies the small-site and big-site units. -/
theorem localComparison_fac {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) :
    toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U) ≫
        localComparison A P U =
      whiskerLeft (openDiagram S U).op (sheafificationUnit A P) := by
  ext E
  change (toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U)).app E ≫
    ((localRestrictionLift A P (openInclusion U E.unop)).app E ≫ _) =
      sheafificationUnitApp A P ((openDiagram S U).obj E.unop)
  erw [← Category.assoc, localRestrictionLift_fac, Category.assoc]
  dsimp only [sheafificationUnitApp]
  erw [← (toSheafify (_root_.Opens.grothendieckTopology
    ((openDiagram S U).obj E.unop).left)
    (onOpens A P ((openDiagram S U).obj E.unop))).naturality]
  change P.map _ ≫ (P.map _ ≫ _) = _
  erw [← Category.assoc, ← P.map_comp]
  congr 2
  simp only [Functor.op_map]
  erw [← op_comp]
  apply congrArg Quiver.Hom.op
  apply Over.OverMorphism.ext
  simp [openDiagram, openTopIso, openArrow, openInclusion,
    ← cancel_mono E.unop.ι, Category.assoc]

/-- At the top open the comparison is restriction along the specified top isomorphism. -/
@[simp] theorem localComparison_top {S : Scheme.{u}}
    (P : (Over S)ᵒᵖ ⥤ A) (U : Over S) :
    (localComparison A P U).app (op ⊤) =
      (sheafificationPresheaf A P).map (openTopIso U).hom.op := rfl

/-- Maps into a sheaf are determined by their composite with the specified unit. -/
theorem sheafificationUnit_hom_ext {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ A}
    (Q : Sheaf S.bigZariskiTopology A) (β γ : sheafificationPresheaf A P ⟶ Q.obj)
    (h : sheafificationUnit A P ≫ β = sheafificationUnit A P ≫ γ) : β = γ := by
  ext E
  have hlocal := sheafify_hom_ext (_root_.Opens.grothendieckTopology E.unop.left)
    (localComparison A P E.unop ≫ whiskerLeft (openDiagram S E.unop).op β)
    (localComparison A P E.unop ≫ whiskerLeft (openDiagram S E.unop).op γ)
    ((openDiagram S E.unop).op_comp_isSheaf _ _ Q) (by
      simp only [← Category.assoc, localComparison_fac, ← whiskerLeft_comp]
      erw [h])
  have ht := congr_app hlocal (op ⊤)
  simp only [NatTrans.comp_app, whiskerLeft_app, localComparison_top] at ht
  erw [β.naturality, γ.naturality] at ht
  exact (cancel_mono (Q.obj.map (openTopIso E.unop).hom.op)).mp ht

/-- The map on values induced by a presheaf morphism. -/
def sheafificationMapApp {S : Scheme.{u}} {P Q : (Over S)ᵒᵖ ⥤ A}
    (α : P ⟶ Q) (U : Over S) :
    sheafificationValue A P U ⟶ sheafificationValue A Q U :=
  (sheafifyMap (_root_.Opens.grothendieckTopology U.left)
    (whiskerLeft (openDiagram S U).op α)).app (op ⊤)

/-- Naturality of the specified map on values. -/
theorem sheafificationMapApp_naturality {S : Scheme.{u}}
    {P Q : (Over S)ᵒᵖ ⥤ A} (α : P ⟶ Q) {U V : Over S} (f : U ⟶ V) :
    sheafificationRestriction A P f ≫ sheafificationMapApp A α U =
      sheafificationMapApp A α V ≫ sheafificationRestriction A Q f := by
  simpa only [sheafificationRestriction_eq, sheafificationMapApp,
    NatTrans.comp_app, whiskerLeft_app, Functor.op_obj, Functor.comp_obj,
    TopologicalSpace.Opens.map_top] using
    congr_app (localRestrictionLift_map A α f) (op ⊤)

/-- The map of assembled presheaves induced by a presheaf morphism. -/
def sheafificationMap {S : Scheme.{u}} {P Q : (Over S)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    sheafificationPresheaf A P ⟶ sheafificationPresheaf A Q where
  app U := sheafificationMapApp A α U.unop
  naturality _ _ f := sheafificationMapApp_naturality A α f.unop

/-- The specified reflector on the big Zariski site. -/
def sheafification (S : Scheme.{u}) :
    ((Over S)ᵒᵖ ⥤ A) ⥤ Sheaf S.bigZariskiTopology A where
  obj P := ⟨sheafificationPresheaf A P, sheafificationPresheaf_isSheaf A P⟩
  map α := ⟨sheafificationMap A α⟩
  map_id P := by
    ext U
    simp [sheafificationMap, sheafificationMapApp] <;> rfl
  map_comp α β := by
    ext U
    simp [sheafificationMap, sheafificationMapApp] <;> rfl

/-- Objectwise computation of the specified reflector on the actual open site. -/
@[simp] theorem sheafification_obj_obj (S : Scheme.{u}) (P : (Over S)ᵒᵖ ⥤ A)
    (U : Over S) :
    ((sheafification A S).obj P).obj.obj (op U) =
      (localSheaf A P U).obj.obj (op ⊤) := rfl

/-- For a sheaf, the specified unit on sections is invertible. This is the
canonical map fixed above, not an existentially chosen comparison. -/
theorem sheafificationUnitApp_isIso {S : Scheme.{u}}
    (Q : Sheaf S.bigZariskiTopology A) (U : Over S) :
    IsIso (sheafificationUnitApp A Q.obj U) := by
  letI := isIso_toSheafify (_root_.Opens.grothendieckTopology U.left)
    ((openDiagram S U).op_comp_isSheaf _ _ Q)
  change IsIso (Q.obj.map (openTopIso U).hom.op ≫
    (toSheafify (_root_.Opens.grothendieckTopology U.left)
      (onOpens A Q.obj U)).app (op ⊤))
  infer_instance

/-- Universal extension on sections. The only inverse is that of the specified
unit of the target sheaf, whose invertibility is proved above. -/
def sheafificationLiftApp {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ A}
    (Q : Sheaf S.bigZariskiTopology A) (α : P ⟶ Q.obj) (U : Over S) :
    sheafificationValue A P U ⟶ Q.obj.obj (op U) := by
  letI := sheafificationUnitApp_isIso A Q U
  exact sheafificationMapApp A α U ≫ inv (sheafificationUnitApp A Q.obj U)

/-- Naturality of the specified unit in the presheaf. -/
theorem sheafificationUnitApp_naturality_presheaf {S : Scheme.{u}}
    {P Q : (Over S)ᵒᵖ ⥤ A} (α : P ⟶ Q) (U : Over S) :
    α.app (op U) ≫ sheafificationUnitApp A Q U =
      sheafificationUnitApp A P U ≫ sheafificationMapApp A α U := by
  have h := congr_app (toSheafify_naturality
    (_root_.Opens.grothendieckTopology U.left)
    (whiskerLeft (openDiagram S U).op α)) (op ⊤)
  dsimp [sheafificationUnitApp, sheafificationMapApp]
  rw [← Category.assoc, ← α.naturality, Category.assoc]
  simpa only [NatTrans.comp_app, whiskerLeft_app, Category.assoc, sheafificationValue,
    localSheaf, onOpens, CategoryTheory.sheafify, Functor.op_obj] using
      congrArg (fun k => P.map (openTopIso U).hom.op ≫ k) h

/-- Naturality of the universal extension. -/
theorem sheafificationLiftApp_naturality {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ A}
    (Q : Sheaf S.bigZariskiTopology A) (α : P ⟶ Q.obj)
    {U V : Over S} (f : U ⟶ V) :
    sheafificationRestriction A P f ≫ sheafificationLiftApp A Q α U =
      sheafificationLiftApp A Q α V ≫ Q.obj.map f.op := by
  letI := sheafificationUnitApp_isIso A Q U
  letI := sheafificationUnitApp_isIso A Q V
  dsimp [sheafificationLiftApp]
  rw [← Category.assoc, sheafificationMapApp_naturality, Category.assoc,
    Category.assoc]
  congr 1
  apply (cancel_epi (sheafificationUnitApp A Q.obj V)).mp
  rw [← Category.assoc, ← sheafificationUnitApp_naturality]
  simp

/-- The specified extension of a map to a big Zariski sheaf. -/
def sheafificationLift {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ A}
    (Q : Sheaf S.bigZariskiTopology A) (α : P ⟶ Q.obj) :
    (sheafification A S).obj P ⟶ Q :=
  ⟨{ app := fun U => sheafificationLiftApp A Q α U.unop
     naturality := fun _ _ f => sheafificationLiftApp_naturality A Q α f.unop }⟩

/-- The extension factors the original map through the specified unit. -/
theorem sheafificationUnit_lift {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ A}
    (Q : Sheaf S.bigZariskiTopology A) (α : P ⟶ Q.obj) :
    sheafificationUnit A P ≫ (sheafificationLift A Q α).hom = α := by
  ext U
  letI := sheafificationUnitApp_isIso A Q U.unop
  change sheafificationUnitApp A P U.unop ≫
    (sheafificationMapApp A α U.unop ≫ inv (sheafificationUnitApp A Q.obj U.unop)) = _
  rw [← Category.assoc, ← sheafificationUnitApp_naturality_presheaf]
  simp

/-- Uniqueness of extension through the specified unit. -/
theorem sheafificationLift_unique {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ A}
    (Q : Sheaf S.bigZariskiTopology A) (β : (sheafification A S).obj P ⟶ Q) :
    sheafificationLift A Q (sheafificationUnit A P ≫ β.hom) = β := by
  apply Sheaf.hom_ext
  apply sheafificationUnit_hom_ext A Q
  exact sheafificationUnit_lift A Q (sheafificationUnit A P ≫ β.hom)

/-- The explicit universal hom-set equivalence; neither direction is selected
from an unproved existence assertion. -/
def sheafificationHomEquiv {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ A)
    (Q : Sheaf S.bigZariskiTopology A) :
    ((sheafification A S).obj P ⟶ Q) ≃ (P ⟶ Q.obj) where
  toFun β := sheafificationUnit A P ≫ β.hom
  invFun α := sheafificationLift A Q α
  left_inv := sheafificationLift_unique A Q
  right_inv := sheafificationUnit_lift A Q

/-- Naturality of the universal equivalence in the presheaf. -/
theorem sheafificationHomEquiv_naturality_left {S : Scheme.{u}}
    {P P' : (Over S)ᵒᵖ ⥤ A} (α : P ⟶ P') (Q : Sheaf S.bigZariskiTopology A)
    (β : (sheafification A S).obj P' ⟶ Q) :
    sheafificationHomEquiv A P Q ((sheafification A S).map α ≫ β) =
      α ≫ sheafificationHomEquiv A P' Q β := by
  ext U
  change sheafificationUnitApp A P U.unop ≫
    (sheafificationMapApp A α U.unop ≫ β.hom.app U) = _
  rw [← Category.assoc, ← sheafificationUnitApp_naturality_presheaf]
  exact Category.assoc _ _ _

/-- Adjunction of the specified original-universe big Zariski reflector. -/
def sheafificationAdjunction (S : Scheme.{u}) :
    sheafification A S ⊣ sheafToPresheaf S.bigZariskiTopology A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := sheafificationHomEquiv A
      homEquiv_naturality_left_symm := by
        intro P P' Q α β
        apply (sheafificationHomEquiv A P Q).injective
        calc
          _ = α ≫ β := (sheafificationHomEquiv A P Q).apply_symm_apply _
          _ = α ≫ sheafificationHomEquiv A P' Q
              ((sheafificationHomEquiv A P' Q).symm β) :=
            congrArg (fun k => α ≫ k)
              ((sheafificationHomEquiv A P' Q).apply_symm_apply β).symm
          _ = _ := (sheafificationHomEquiv_naturality_left A α Q _).symm
      homEquiv_naturality_right := by
        intro P Q Q' β γ
        change sheafificationUnit A P ≫ (β.hom ≫ γ.hom) =
          (sheafificationUnit A P ≫ β.hom) ≫ γ.hom
        exact (Category.assoc _ _ _).symm }

/-- The adjunction unit is the specified map assembled from the small-site units. -/
@[simp] theorem sheafificationAdjunction_unit_app (S : Scheme.{u})
    (P : (Over S)ᵒᵖ ⥤ A) :
    (sheafificationAdjunction A S).unit.app P = sheafificationUnit A P := by
  change sheafificationUnit A P ≫ 𝟙 (sheafificationPresheaf A P) = _
  exact Category.comp_id _

section LocalBijectivity

variable {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
variable [∀ X : Scheme.{u}, (_root_.Opens.grothendieckTopology X).WEqualsLocallyBijective A]

/-- Small-site local injectivity of the unit gives local injectivity on the big site. -/
theorem sheafificationUnit_isLocallyInjective (S : Scheme.{u}) (P : (Over S)ᵒᵖ ⥤ A) :
    Presheaf.IsLocallyInjective S.bigZariskiTopology (sheafificationUnit A P) where
  equalizerSieve_mem {X} x y h := by
    let U := X.unop
    let a := P.map (openTopIso U).hom.op x
    let b := P.map (openTopIso U).hom.op y
    have h' :
        (toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U)).app (op ⊤) a =
        (toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U)).app (op ⊤) b := by
      simpa only [U, a, b, sheafificationUnit, sheafificationUnitApp,
        sheafificationPresheaf, sheafificationValue, localSheaf,
        CategoryTheory.sheafify, ConcreteCategory.comp_apply] using h
    have hl := Presheaf.equalizerSieve_mem (_root_.Opens.grothendieckTopology U.left)
      (toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U)) a b
      h'
    apply (GrothendieckTopology.pullback_mem_iff_of_isIso
      (J := S.bigZariskiTopology) (i := (openTopIso U).hom)).mp
    apply S.bigZariskiTopology.superset_covering ?_
      ((CoverPreserving.of_isContinuous (openDiagram S U)
        (_root_.Opens.grothendieckTopology U.left) S.bigZariskiTopology).cover_preserve hl)
    rintro V f ⟨W, g, k, hg, rfl⟩
    have hg' : P.map ((openDiagram S U).map g ≫ (openTopIso U).hom).op x =
        P.map ((openDiagram S U).map g ≫ (openTopIso U).hom).op y := by
      simpa [Presheaf.equalizerSieve_apply, a, b, onOpens] using hg
    simpa only [Presheaf.equalizerSieve_apply, Sieve.pullback_apply, Category.assoc,
      op_comp, P.map_comp, ConcreteCategory.comp_apply] using
      congrArg (P.map k.op) hg'

/-- Small-site local preimages give local preimages on the big site. -/
theorem sheafificationUnit_isLocallySurjective (S : Scheme.{u}) (P : (Over S)ᵒᵖ ⥤ A) :
    Presheaf.IsLocallySurjective S.bigZariskiTopology (sheafificationUnit A P) where
  imageSieve_mem {U} s := by
    have hl := Presheaf.imageSieve_mem (_root_.Opens.grothendieckTopology U.left)
      (toSheafify (_root_.Opens.grothendieckTopology U.left) (onOpens A P U)) s
    apply (GrothendieckTopology.pullback_mem_iff_of_isIso
      (J := S.bigZariskiTopology) (i := (openTopIso U).hom)).mp
    apply S.bigZariskiTopology.superset_covering ?_
      ((CoverPreserving.of_isContinuous (openDiagram S U)
        (_root_.Opens.grothendieckTopology U.left) S.bigZariskiTopology).cover_preserve hl)
    rintro V f ⟨W, g, k, hg, rfl⟩
    obtain ⟨t, ht⟩ := hg
    have hfac := congr_app (localComparison_fac A P U) (op W)
    have heq := ConcreteCategory.congr_hom hfac t
    simp only [NatTrans.comp_app, whiskerLeft_app, ConcreteCategory.comp_apply] at heq
    have hn := ConcreteCategory.congr_hom ((localComparison A P U).naturality g.op) s
    simp only [ConcreteCategory.comp_apply, localComparison_top] at hn
    have hW : (sheafificationUnit A P).app (op ((openDiagram S U).obj W)) t =
        (sheafificationPresheaf A P).map
          ((openDiagram S U).map g ≫ (openTopIso U).hom).op s := by
      calc
        _ = (localComparison A P U).app (op W)
            ((toSheafify (_root_.Opens.grothendieckTopology U.left)
              (onOpens A P U)).app (op W) t) := heq.symm
        _ = (localComparison A P U).app (op W)
            ((localSheaf A P U).obj.map g.op s) := congrArg _ ht
        _ = (sheafificationPresheaf A P).map ((openDiagram S U).map g).op
            ((sheafificationPresheaf A P).map (openTopIso U).hom.op s) := hn
        _ = _ := by
          simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    refine ⟨P.map k.op t, ?_⟩
    change (sheafificationUnit A P).app (op V) (P.map k.op t) = _
    rw [NatTrans.naturality_apply, hW]
    simp only [Category.assoc,
      op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
/-- The original-universe local-bijectivity criterion follows from the actual small open sites. -/
theorem wEqualsLocallyBijective_of_localSheafification (S : Scheme.{u})
    [S.bigZariskiTopology.HasSheafCompose (CategoryTheory.forget A)] :
    S.bigZariskiTopology.WEqualsLocallyBijective A := by
  letI (P : (Over S)ᵒᵖ ⥤ A) := sheafificationUnit_isLocallyInjective A S P
  letI (P : (Over S)ᵒᵖ ⥤ A) := sheafificationUnit_isLocallySurjective A S P
  letI : HasWeakSheafify S.bigZariskiTopology A := (sheafificationAdjunction A S).isRightAdjoint
  constructor
  intro P Q f
  rw [S.bigZariskiTopology.W_iff_isIso_map_of_adjunction (sheafificationAdjunction A S),
    ← Sheaf.isLocallyBijective_iff_isIso (A := A)]
  change (Presheaf.IsLocallyInjective S.bigZariskiTopology (sheafificationMap A f) ∧
    Presheaf.IsLocallySurjective S.bigZariskiTopology (sheafificationMap A f)) ↔ _
  rw [← Presheaf.isLocallyInjective_comp_iff S.bigZariskiTopology f (sheafificationUnit A Q),
    ← Presheaf.isLocallySurjective_comp_iff S.bigZariskiTopology f (sheafificationUnit A Q)]
  have hnat : f ≫ sheafificationUnit A Q =
      sheafificationUnit A P ≫ sheafificationMap A f := by
    apply NatTrans.ext
    funext E
    exact sheafificationUnitApp_naturality_presheaf A f E.unop
  rw [hnat, Presheaf.comp_isLocallyInjective_iff, Presheaf.comp_isLocallySurjective_iff]

end LocalBijectivity

end LocalSheafification

/-- Original-universe sheafification for sets on the big Zariski site. -/
abbrev typesSheafification (S : Scheme.{u}) := sheafification (Type u) S

/-- Original-universe sheafification for abelian groups on the big Zariski site. -/
abbrev addCommGrpSheafification (S : Scheme.{u}) := sheafification AddCommGrpCat.{u} S

/-- Weak sheafification here comes from the specified open-site reflector. -/
instance typesHasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify S.bigZariskiTopology (Type u) :=
  (sheafificationAdjunction (Type u) S).isRightAdjoint

/-- Weak sheafification for abelian groups comes from the same construction. -/
instance addCommGrpHasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify S.bigZariskiTopology AddCommGrpCat.{u} :=
  (sheafificationAdjunction AddCommGrpCat.{u} S).isRightAdjoint

/-- Local bijectivity detects sheafification equivalences for sets. -/
theorem typesWEqualsLocallyBijective (S : Scheme.{u}) :
    S.bigZariskiTopology.WEqualsLocallyBijective (Type u) :=
  wEqualsLocallyBijective_of_localSheafification (Type u) S

/-- Local bijectivity detects sheafification equivalences for abelian groups. -/
theorem addCommGrpWEqualsLocallyBijective (S : Scheme.{u}) :
    S.bigZariskiTopology.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_of_localSheafification AddCommGrpCat.{u} S


end Big
end Zariski
end Scheme
end AlgebraicGeometry
