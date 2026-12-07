module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import ReasLib.CategoryTheory.Sites.AbelianSheaf
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.EtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImage.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.FppfPushforward
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.Over.Derived
public import ReasLib.CategoryTheory.Sites.TopologyComparison.HigherDirectImage

/-!
# Abelian small-étale to ph comparison

The composite small-to-ph inverse image and its inverse-image squares, together with
comparison-unit invertibility, higher-direct-image vanishing, and proper direct-image
comparison for locally torsion abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PhComparison

/-- Slice morphisms in `Over S` admit ordinary pullbacks. -/
instance over_hasPullbacksAlong {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    HasPullbacksAlong f :=
  fun {_} _ => inferInstance

/-- Schemes have ordinary pullbacks along every morphism. -/
instance scheme_hasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    HasPullbacksAlong f :=
  fun {_} _ => inferInstance

/-- The identity on an iterated slice is continuous from the étale topology to the ph
topology. -/
instance comparisonOver_etale_le_ph_id_isContinuous {S : Scheme.{u}} (X : Over S) :
    Functor.IsContinuous (𝟭 (Over X))
      ((S.overGrothendieckTopology @Etale).over X) ((Scheme.bigPhSite S).over X) :=
  comparisonOver_id_isContinuous (etale_le_ph S) X

/-- The composite `smallEtalePullback f.left ⋙ piSiteFunctor X` is continuous from the small
étale topology of `Y` to the iterated étale slice of `X`. -/
instance isContinuous_smallEtalePullback_comp_piSiteFunctor
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    Functor.IsContinuous (smallEtalePullback f.left ⋙ piSiteFunctor X)
      Y.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X) :=
  Functor.isContinuous_comp (smallEtalePullback f.left) (piSiteFunctor X)
    Y.left.smallEtaleTopology X.left.smallEtaleTopology
    ((S.overGrothendieckTopology @Etale).over X)

/-- The composite `piSiteFunctor Y ⋙ Over.pullback f` is continuous from the small étale
topology of `Y` to the iterated étale slice of `X`. -/
instance isContinuous_piSiteFunctor_comp_overPullback
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    Functor.IsContinuous (piSiteFunctor Y ⋙ Over.pullback f)
      Y.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X) :=
  Functor.isContinuous_comp (piSiteFunctor Y) (Over.pullback f)
    Y.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over Y)
    ((S.overGrothendieckTopology @Etale).over X)

/-- Abelian-group-valued sheafification exists on every iterated ph slice at the
topology-comparison coefficient universe. -/
instance phSlice_hasSheafify_addCommGrp {S : Scheme.{u}} (X : Over S) :
    HasSheafify ((Scheme.bigPhSite S).over X) AddCommGrpCat.{u + 1} := AbelianSheaf.hasSheafify _

/-- Abelian sheaves on iterated ph slices have injective resolutions at the
topology-comparison coefficient universe. -/
instance phSlice_hasInjectiveResolutions {S : Scheme.{u}} (X : Over S) :
    HasInjectiveResolutions
      (Sheaf ((Scheme.bigPhSite S).over X) AddCommGrpCat.{u + 1}) := by
  infer_instance

/-- Abelian sheaves on iterated ph slices have Ext groups at the topology-comparison
coefficient universe. -/
instance phSlice_hasExt {S : Scheme.{u}} (X : Over S) :
    HasExt (Sheaf ((Scheme.bigPhSite S).over X) AddCommGrpCat.{u + 1}) := sorry

/-- Abelian-group-valued sheafification exists on the small étale site at the
topology-comparison coefficient universe. -/
instance smallEtale_hasSheafify_addCommGrp (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} := AbelianSheaf.hasSheafify _

/-- Abelian sheaves on small étale sites have injective resolutions at the
topology-comparison coefficient universe. -/
instance smallEtale_hasInjectiveResolutions (X : Scheme.{u}) :
    HasInjectiveResolutions
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  infer_instance

/-- Abelian sheaves on small étale sites have Ext groups at the topology-comparison
coefficient universe. -/
instance smallEtale_hasExt (X : Scheme.{u}) :
    HasExt (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := sorry

/-- Abelian sheaves on iterated étale slices have Ext groups at the topology-comparison
coefficient universe. -/
instance etaleSlice_hasExt {S : Scheme.{u}} (X : Over S) :
    HasExt (Sheaf ((S.overGrothendieckTopology @Etale).over X)
      AddCommGrpCat.{u + 1}) := sorry

/-- Small étale base change admits left Kan extensions on abelian presheaves at the
topology-comparison coefficient universe. -/
instance smallEtalePullback_op_hasLeftKanExtension_addCommGrp
    {X Y : Scheme.{u}} (f : X ⟶ Y) (P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (smallEtalePullback f).op.HasLeftKanExtension P := by
  letI : (smallEtalePullback f).op.HasPointwiseLeftKanExtension P :=
    fun _ => inferInstance
  infer_instance

/-- Postcomposition on iterated slices admits pointwise right Kan extensions on abelian
presheaves at the topology-comparison coefficient universe. -/
instance overMap_op_hasPointwiseRightKanExtension_addCommGrp
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (Over.map f).op.HasPointwiseRightKanExtension P := by
  intro Y
  infer_instance

/-- Inverse image `π_X⁻¹` preserves finite limits. -/
instance piInverseImage_preservesFiniteLimits {S : Scheme.{u}} (X : Over S) :
    PreservesFiniteLimits (piInverseImage X) := by
  letI : ∀ P : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (piSiteFunctor X).op.HasPointwiseLeftKanExtension P := fun _ _ => inferInstance
  letI : PreservesFiniteConnectedLimits X.iteratedSliceBackward :=
    inferInstanceAs (PreservesFiniteConnectedLimits (Over.iteratedSliceEquiv X).inverse)
  letI : PreservesFiniteConnectedLimits (piSiteFunctor X) :=
    PreservesFiniteConnectedLimits.comp
      (relocalizationFunctor (𝟙 X.left)) X.iteratedSliceBackward
  exact ((exactFunctor_iff _).mp
    (Functor.AbelianLowerShriek.exact_of_preservesFiniteConnectedLimits
      (piSiteFunctor X))).1

/-- Inverse image `π_X⁻¹` preserves finite colimits. -/
instance piInverseImage_preservesFiniteColimits {S : Scheme.{u}} (X : Over S) :
    PreservesFiniteColimits (piInverseImage X) := by
  unfold piInverseImage
  letI := ((piSiteFunctor X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    X.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X)).isLeftAdjoint
  infer_instance

/-- Inverse image `a_X⁻¹ = π_X⁻¹ ⋙ ε_X⁻¹` on abelian sheaves, from the small étale
site of `X` to the iterated ph slice. -/
def aInverseImage {S : Scheme.{u}} (X : Over S) :
    Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf ((Scheme.bigPhSite S).over X) AddCommGrpCat.{u + 1} :=
  piInverseImage X ⋙ comparisonTopologyPullbackAb (etale_le_ph S) X

/-- Inverse image `a_X⁻¹` is the composite `π_X⁻¹ ⋙ ε_X⁻¹`. -/
theorem aInverseImage_eq {S : Scheme.{u}} (X : Over S) :
    aInverseImage X =
      piInverseImage X ⋙ comparisonTopologyPullbackAb (etale_le_ph S) X := rfl

/-- The inverse image of a locally torsion small-étale sheaf lies in the comparison
coefficient class `A_X = ε_{X,*}^{-1}(A'_X)`. -/
theorem aInverseImage_mem_objectProperty {S : Scheme.{u}} {X : Over S}
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) :
    TopologyComparison.objectProperty (etale_le_ph S) (fun Y ↦ torsionPiInverseImage Y) X
      ((aInverseImage X).obj F) := by
  have hunit : IsIso
      ((comparisonTopologyAdjunction AddCommGrpCat.{u + 1} (etale_le_ph S) X).unit.app
        ((piInverseImage X).obj F)) :=
    comparisonTopology_unit_isIso_of_isSheaf _ (etale_le_ph S) X _
      (torsionPiInverseImage_isSheafPh (obj_mem_torsionPiInverseImage F hF))
  exact ⟨F, hF, ⟨@asIso _ _ _ _ _ hunit⟩⟩

/-- Direct image of abelian small-étale sheaves along a morphism of schemes. -/
abbrev smallPushforwardAb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    Y.smallEtaleTopology X.smallEtaleTopology

/-- `smallPushforwardAb` is sheaf pushforward along `smallEtalePullback`. -/
theorem smallPushforwardAb_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallPushforwardAb f =
      (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        Y.smallEtaleTopology X.smallEtaleTopology := rfl

/-- Inverse image of abelian small-étale sheaves along a morphism of schemes. -/
abbrev smallPullbackAb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (smallEtalePullback f).sheafPullback AddCommGrpCat.{u + 1}
    Y.smallEtaleTopology X.smallEtaleTopology

/-- `smallPullbackAb` is sheaf pullback along `smallEtalePullback`. -/
theorem smallPullbackAb_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallPullbackAb f =
      (smallEtalePullback f).sheafPullback AddCommGrpCat.{u + 1}
        Y.smallEtaleTopology X.smallEtaleTopology := rfl

/-- Inverse image along small étale base change preserves finite colimits. -/
instance smallPullbackAb_preservesFiniteColimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (smallPullbackAb f) :=
  ((exactFunctor_iff (smallPullbackAb f)).mp
    (smallEtaleInverseImage_exact_addCommGrp.{u, u + 1} f)).2

/-- Inverse image `a_X⁻¹` preserves finite limits. -/
instance aInverseImage_preservesFiniteLimits {S : Scheme.{u}} (X : Over S) :
    PreservesFiniteLimits (aInverseImage X) :=
  inferInstanceAs
    (PreservesFiniteLimits
      (piInverseImage X ⋙ comparisonTopologyPullbackAb (etale_le_ph S) X))

/-- Inverse image `a_X⁻¹` preserves finite colimits. -/
instance aInverseImage_preservesFiniteColimits {S : Scheme.{u}} (X : Over S) :
    PreservesFiniteColimits (aInverseImage X) :=
  inferInstanceAs
    (PreservesFiniteColimits
      (piInverseImage X ⋙ comparisonTopologyPullbackAb (etale_le_ph S) X))

/-- Direct image of abelian sheaves along postcomposition on iterated ph slices. -/
abbrev phPushforwardAb {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    Sheaf ((Scheme.bigPhSite S).over X) AddCommGrpCat.{u + 1} ⥤
      Sheaf ((Scheme.bigPhSite S).over Y) AddCommGrpCat.{u + 1} :=
  (Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
    ((Scheme.bigPhSite S).over X) ((Scheme.bigPhSite S).over Y)

/-- `phPushforwardAb` is the cocontinuous sheaf pushforward along `Over.map`. -/
theorem phPushforwardAb_eq {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    phPushforwardAb f =
      (Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        ((Scheme.bigPhSite S).over X) ((Scheme.bigPhSite S).over Y) := rfl

/-- Site-level identification of the two paths around the small-étale / iterated-étale square. -/
def smallEtalePiSiteIso {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    smallEtalePullback f.left ⋙ piSiteFunctor X ≅
      piSiteFunctor Y ⋙ Over.pullback f :=
  (Functor.associator (smallEtalePullback f.left)
      (relocalizationFunctor (𝟙 X.left)) X.iteratedSliceBackward).symm ≪≫
    Functor.isoWhiskerRight (AlgebraicGeometry.Scheme.Etale.SmallToBig.fppfSmallRelocalizationSiteIso f.left)
      X.iteratedSliceBackward ≪≫
    Functor.associator (relocalizationFunctor (𝟙 Y.left))
      (Over.pullback f.left) X.iteratedSliceBackward ≪≫
    Functor.isoWhiskerLeft (relocalizationFunctor (𝟙 Y.left))
      (conjugateIsoEquiv
        ((Over.iteratedSliceEquiv X).toAdjunction.comp (Over.mapPullbackAdj f.left))
        ((Over.mapPullbackAdj f).comp (Over.iteratedSliceEquiv Y).toAdjunction)
        (Over.iteratedSliceForwardNaturalityIso f).symm) ≪≫
    (Functor.associator (relocalizationFunctor (𝟙 Y.left))
      Y.iteratedSliceBackward (Over.pullback f)).symm

/-- Inverse-image square `π_Y⁻¹ ⋙ f_big,étale⁻¹ ≅ f_small⁻¹ ⋙ π_X⁻¹` on abelian sheaves. -/
def abelianSmallEtaleInverseImageSquare {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    piInverseImage Y ⋙
        (S.overGrothendieckTopology @Etale).overMapPullback AddCommGrpCat.{u + 1} f ≅
      smallPullbackAb f.left ⋙ piInverseImage X :=
  let adjBig :=
    (S.overGrothendieckTopology @Etale).overMapPushforwardAdjunction
      AddCommGrpCat.{u + 1} f
  let adjπY :=
    (piSiteFunctor Y).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      Y.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over Y)
  let adjπX :=
    (piSiteFunctor X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      X.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X)
  let adjSmall :=
    (smallEtalePullback f.left).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      Y.left.smallEtaleTopology X.left.smallEtaleTopology
  let adjBigCont :=
    (Over.pullback f).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      ((S.overGrothendieckTopology @Etale).over Y)
      ((S.overGrothendieckTopology @Etale).over X)
  let isoPullback :
      (S.overGrothendieckTopology @Etale).overMapPullback AddCommGrpCat.{u + 1} f ≅
        (Over.pullback f).sheafPullback AddCommGrpCat.{u + 1}
          ((S.overGrothendieckTopology @Etale).over Y)
          ((S.overGrothendieckTopology @Etale).over X) :=
    Adjunction.leftAdjointUniq adjBig adjBigCont
  Functor.isoWhiskerLeft (piInverseImage Y) isoPullback ≪≫
    Adjunction.leftAdjointCompIso adjπY adjBigCont (adjSmall.comp adjπX)
      (Functor.sheafPushforwardContinuousComp'
          (smallEtalePiSiteIso f).symm AddCommGrpCat.{u + 1}
          Y.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over Y)
          ((S.overGrothendieckTopology @Etale).over X) ≪≫
        (Functor.sheafPushforwardContinuousComp'
          (Iso.refl (smallEtalePullback f.left ⋙ piSiteFunctor X))
          AddCommGrpCat.{u + 1} Y.left.smallEtaleTopology X.left.smallEtaleTopology
          ((S.overGrothendieckTopology @Etale).over X)).symm)

/-- Inverse-image square `a_Y⁻¹ ⋙ f_big,ph⁻¹ ≅ f_small⁻¹ ⋙ a_X⁻¹` on abelian sheaves. -/
def abelianSmallPhInverseImageSquare {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    aInverseImage Y ⋙
        (Scheme.bigPhSite S).overMapPullback AddCommGrpCat.{u + 1} f ≅
      smallPullbackAb f.left ⋙ aInverseImage X :=
  (Functor.associator (piInverseImage Y) (comparisonTopologyPullbackAb (etale_le_ph S) Y)
      ((Scheme.bigPhSite S).overMapPullback AddCommGrpCat.{u + 1} f)).symm ≪≫
    Functor.isoWhiskerLeft (piInverseImage Y)
      (overMapPullbackComparisonIso (etale_le_ph S) f).symm ≪≫
    Functor.associator (piInverseImage Y)
      ((S.overGrothendieckTopology @Etale).overMapPullback AddCommGrpCat.{u + 1} f)
      (comparisonTopologyPullbackAb (etale_le_ph S) X) ≪≫
    Functor.isoWhiskerRight (abelianSmallEtaleInverseImageSquare f)
      (comparisonTopologyPullbackAb (etale_le_ph S) X) ≪≫
    Functor.associator (smallPullbackAb f.left) (piInverseImage X)
      (comparisonTopologyPullbackAb (etale_le_ph S) X)

/-- The topology-comparison unit at the inverse image of a locally torsion small-étale
sheaf is an isomorphism. -/
theorem epsilon_pushforward_aInverseImage_unit_isIso {S : Scheme.{u}} {X : Over S}
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) :
    IsIso
      ((comparisonTopologyAdjunction AddCommGrpCat.{u + 1} (etale_le_ph S) X).unit.app
        ((piInverseImage X).obj F)) := by
  exact comparisonTopology_unit_isIso_of_isSheaf _ (etale_le_ph S) X _
    (torsionPiInverseImage_isSheafPh (obj_mem_torsionPiInverseImage F hF))

/-- Positive-degree topology-comparison direct images of the small-to-ph inverse image
of a locally torsion small-étale sheaf vanish. -/
theorem epsilon_rightDerived_aInverseImage_isZero {S : Scheme.{u}} {X : Over S}
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) (i : ℕ) (hi : 0 < i) :
    IsZero
      (((comparisonTopologyPushforwardAb (etale_le_ph S) X).rightDerived i).obj
        ((aInverseImage X).obj F)) := by
  letI (Z : Over S) : HasExt.{u + 1}
      (Sheaf ((Scheme.bigPhSite S).over Z) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  exact TopologyComparison.HigherDirectImage.comparisonPushforward_isZero
    (etale_le_ph S) (situation.{u, u} S) i
    (TopologyComparison.Vanishing.localVanishing_all (situation.{u, u} S) i) X
    ((aInverseImage X).obj F) (aInverseImage_mem_objectProperty F hF) i hi le_rfl

private instance piSiteFunctor_isCocontinuous {S : Scheme.{u}} (X : Over S) :
    (piSiteFunctor X).IsCocontinuous X.left.smallEtaleTopology
      ((S.overGrothendieckTopology @Etale).over X) :=
  isCocontinuous_comp (relocalizationFunctor (𝟙 X.left)) X.iteratedSliceBackward
    X.left.smallEtaleTopology (X.left.overGrothendieckTopology @Etale)

/-- The fully faithful small-site inclusion makes the small-to-big unit invertible. -/
private theorem piInverseImage_unit_isIso {S : Scheme.{u}} (X : Over S) :
    IsIso ((piSiteFunctor X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      X.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X)).unit := by
  letI : (Over.map (𝟙 X.left)).Full := Functor.Full.of_iso (Over.mapId X.left).symm
  letI : (Over.map (𝟙 X.left)).Faithful := Functor.Faithful.of_iso (Over.mapId X.left).symm
  let h : (piSiteFunctor X).FullyFaithful :=
    ((AlgebraicGeometry.Scheme.Etale.forgetFullyFaithful X.left).comp
      (Functor.FullyFaithful.ofFullyFaithful (Over.map (𝟙 X.left)))).comp
      (Functor.FullyFaithful.ofFullyFaithful (Over.iteratedSliceEquiv X).inverse)
  letI := h.full
  letI := h.faithful
  letI : ∀ P : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (piSiteFunctor X).op.HasPointwiseRightKanExtension P := fun _ _ => inferInstance
  let adj := (piSiteFunctor X).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1}
    X.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X)
  haveI : ∀ G, IsIso (adj.counit.app G) := by
    intro G
    apply (isIso_iff_of_reflects_iso _
      (sheafToPresheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})).mp
    change IsIso (((piSiteFunctor X).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1}
      X.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X)).counit.app G).hom
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
    haveI : IsIso ((piSiteFunctor X).op.ranAdjunction AddCommGrpCat.{u + 1}).counit :=
      Functor.reflective' (piSiteFunctor X).op
    exact NatIso.isIso_app_of_isIso _ G.obj
  haveI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  exact (Adjunction.Triple.mk
    ((piSiteFunctor X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      X.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X))
    adj).isIso_unit_iff_isIso_counit.mpr inferInstance

/-- Restriction identifies a proper higher direct image in the essential image of `π⁻¹`. -/
private theorem proper_piInverseImage_higherDirectImage {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (hf : properOver S f)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) (i : ℕ) :
    IsIsomorphic
      ((piInverseImage Y).obj (((smallPushforwardAb f.left).rightDerived i).obj F))
      ((Derived.Over.pushforwardDegree (S.overGrothendieckTopology @Etale) f i).obj
        ((piInverseImage X).obj F)) := by
  let r (Z : Over S) := (piSiteFunctor Z).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    Z.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over Z)
  letI (Z : Over S) : PreservesFiniteLimits (r Z) := by
    letI := ((piSiteFunctor Z).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
      Z.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over Z)).isRightAdjoint
    infer_instance
  letI (Z : Over S) : PreservesFiniteColimits (r Z) := by
    letI : ∀ P : Z.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
        (piSiteFunctor Z).op.HasPointwiseRightKanExtension P := fun _ _ => inferInstance
    letI := ((piSiteFunctor Z).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1}
      Z.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over Z)).isLeftAdjoint
    infer_instance
  let adjX := (piSiteFunctor X).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    X.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over X)
  let adjY := (piSiteFunctor Y).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    Y.left.smallEtaleTopology ((S.overGrothendieckTopology @Etale).over Y)
  let adjSmall := (smallEtalePullback f.left).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    Y.left.smallEtaleTopology X.left.smallEtaleTopology
  let adjBig := (S.overGrothendieckTopology @Etale).overMapCocontinuousAdjunction
    AddCommGrpCat.{u + 1} f
  let big := (Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
    ((S.overGrothendieckTopology @Etale).over X)
    ((S.overGrothendieckTopology @Etale).over Y)
  let e : big ⋙ r Y ≅ r X ⋙ smallPushforwardAb f.left :=
    conjugateIsoEquiv (adjY.comp adjBig) (adjSmall.comp adjX)
      (abelianSmallEtaleInverseImageSquare f).symm
  letI : ((piSiteFunctor X).sheafPullback AddCommGrpCat.{u + 1}
      X.left.smallEtaleTopology
      ((S.overGrothendieckTopology @Etale).over X)).PreservesMonomorphisms :=
    inferInstanceAs ((piInverseImage X).PreservesMonomorphisms)
  letI : (r X).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adjX
  haveI : IsIso adjX.unit := piInverseImage_unit_isIso X
  haveI : IsIso adjY.unit := piInverseImage_unit_isIso Y
  let eR : (r Y).obj ((big.rightDerived i).obj ((piInverseImage X).obj F)) ≅
      ((smallPushforwardAb f.left).rightDerived i).obj
        ((r X).obj ((piInverseImage X).obj F)) :=
    (Functor.RightDerived.postcompObjIso big (r Y) i _).symm ≪≫
      (NatIso.rightDerived e i).app _ ≪≫
      Functor.RightDerived.precompObjIso (r X) (smallPushforwardAb f.left) i _
  obtain ⟨G, hG, ⟨eG⟩⟩ := mem_torsionPiInverseImage_iff.mp
    (torsionPiInverseImage_higherDirectImage_mem f hf i
      (obj_mem_torsionPiInverseImage F hF))
  let eSmall : G ≅ ((smallPushforwardAb f.left).rightDerived i).obj F :=
    (asIso adjY.unit).app G ≪≫ (r Y).mapIso eG ≪≫ eR ≪≫
      ((smallPushforwardAb f.left).rightDerived i).mapIso ((asIso adjX.unit).app F).symm
  exact ⟨(piInverseImage Y).mapIso eSmall.symm ≪≫ eG⟩

/-- Small-to-ph inverse image commutes, up to isomorphism, with every higher direct image
along a proper morphism in a scheme slice. -/
theorem proper_aInverseImage_higherDirectImage {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (hf : properOver S f)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) (i : ℕ) :
    IsIsomorphic
      ((aInverseImage Y).obj (((smallPushforwardAb f.left).rightDerived i).obj F))
      ((Derived.Over.pushforwardDegree (Scheme.bigPhSite S) f i).obj
        ((aInverseImage X).obj F)) := by
  letI (Z : Over S) : HasExt.{u + 1}
      (Sheaf ((Scheme.bigPhSite S).over Z) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  obtain ⟨ePi⟩ := proper_piInverseImage_higherDirectImage f hf F hF i
  obtain ⟨eEpsilon⟩ :=
    TopologyComparison.HigherDirectImage.comparison_isomorphic_cocontinuous
      (etale_le_ph S) (situation.{u, u} S) i
      (TopologyComparison.Vanishing.localVanishing_all (situation.{u, u} S) i)
      f hf ((aInverseImage X).obj F) (aInverseImage_mem_objectProperty F hF) i le_rfl
  letI := epsilon_pushforward_aInverseImage_unit_isIso F hF
  let eUnit := asIso
    ((comparisonTopologyAdjunction AddCommGrpCat.{u + 1} (etale_le_ph S) X).unit.app
      ((piInverseImage X).obj F))
  let e := ePi ≪≫
    (Derived.Over.pushforwardDegree (S.overGrothendieckTopology @Etale) f i).mapIso eUnit ≪≫
      eEpsilon
  let G := (Derived.Over.pushforwardDegree (Scheme.bigPhSite S) f i).obj
    ((aInverseImage X).obj F)
  have hG : Presheaf.IsSheaf ((Scheme.bigPhSite S).over Y)
      ((comparisonTopologyPushforwardAb (etale_le_ph S) Y).obj G).obj := by
    change Presheaf.IsSheaf ((Scheme.bigPhSite S).over Y) G.obj
    exact G.property
  exact ⟨(comparisonTopologyPullbackAb (etale_le_ph S) Y).mapIso e ≪≫
    comparisonTopologyPullbackIsoOfIsSheaf AddCommGrpCat.{u + 1}
      (etale_le_ph S) Y ((comparisonTopologyPushforwardAb (etale_le_ph S) Y).obj G) hG⟩

end AlgebraicGeometry.Scheme.PhComparison

end

end
