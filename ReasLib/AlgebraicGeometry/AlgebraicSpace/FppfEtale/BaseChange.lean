module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.MorphismProperty.CommaSites
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Square
public import ReasLib.CategoryTheory.Sites.Over.Adjunction
public import ReasLib.CategoryTheory.Sites.Over.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FppfEtale.InverseImage

/-!
# Canonical fppf/étale derived base change of algebraic spaces

The inverse-image square identifies `a_Y⁻¹ ⋙ f_big,fppf⁻¹` with
`f_small⁻¹ ⋙ a_X⁻¹` on `D⁺`. Its canonical mate is
`R f_small,* ⋙ a_Y⁻¹ ⟶ a_X⁻¹ ⋙ R f_big,fppf,*`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.FppfEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.Adjunction
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Functor (associator isoWhiskerLeft isoWhiskerRight whiskerLeft whiskerRight)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FppfEtale

variable {S : Scheme.{u}}

/-- Forgetting étale from the spaces étale site of `X` to `Over X` is continuous. -/
instance spacesEtaleForget_isContinuous (X : AlgebraicSpace S) :
    (MorphismProperty.Over.forget (@Etale S) ⊤ X).IsContinuous
      (spacesEtaleTopology X) (overEtaleTopology X) := by
  let F := MorphismProperty.Over.forget (@Etale S) ⊤ X
  letI : MorphismProperty.IsMultiplicative (@Etale S) :=
    { toContainsIdentities := ⟨fun _ ↦ inferInstance⟩
      toIsStableUnderComposition := inferInstance }
  letI : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  letI : Precoverage.HasIsos (etalePrecoverage : Precoverage (AlgebraicSpace S)) := by
    change Precoverage.HasIsos (Types.jointlySurjectivePrecoverage.comap pointsFunctor ⊓
      MorphismProperty.precoverage (@Etale S))
    infer_instance
  letI : Precoverage.IsStableUnderComposition
      (etalePrecoverage : Precoverage (AlgebraicSpace S)) := by
    change Precoverage.IsStableUnderComposition
      (Types.jointlySurjectivePrecoverage.comap pointsFunctor ⊓
        MorphismProperty.precoverage (@Etale S))
    infer_instance
  letI : Precoverage.IsStableUnderBaseChange
      (etalePrecoverage : Precoverage (AlgebraicSpace S)) :=
    { mem_coverings_of_isPullback {ι} T U f hf V g W p₁ p₂ h := by
        change (_ ∈ jointlySurjectivePrecoverage S _ ∧
          _ ∈ MorphismProperty.precoverage (@Etale S) _) at hf ⊢
        constructor
        · have hsurj :=
            (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff pointsFunctor).mp hf.1
          apply (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff pointsFunctor).mpr
          intro x
          obtain ⟨i, y, hy⟩ := hsurj (Points.map g x)
          obtain ⟨p, hp, _⟩ := Points.exists_of_map_eq (h i) x y hy.symm
          exact ⟨i, p, hp⟩
        · exact Precoverage.mem_coverings_of_isPullback f hf.2 g p₁ p₂ h }
  letI : F.LocallyCoverDense (overEtaleTopology X) :=
    MorphismProperty.locallyCoverDense_forget_of_le
      (P := @Etale S) (S := X) etalePrecoverage inf_le_right
  apply Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfFlat (overEtaleTopology X) F)
  have hle : spacesEtaleTopology X ≤ F.restrictedTopology (overEtaleTopology X) := by
    apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro U R hR
    apply Functor.mem_restrictedTopology_iff.mpr
    obtain ⟨I, _, V, f, rfl, hcover⟩ := hR
    rw [GrothendieckTopology.mem_over_iff]
    change ((Sieve.generate (Presieve.ofArrows V f)).functorPushforward F).functorPushforward
      (Over.forget X) ∈ etaleTopology U.left
    rw [← Sieve.functorPushforward_comp, ← Sieve.generate_map_eq_functorPushforward,
      Presieve.map_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    change _ ∈ precoverage (@Etale S) U.left
    constructor
    · apply (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff pointsFunctor).mpr
      intro x
      have hx : x ∈ ⋃ i, Set.range (Points.map (f i).left) := by
        rw [hcover]
        trivial
      exact Set.mem_iUnion.mp hx
    · apply (MorphismProperty.ofArrows_mem_precoverage (P := @Etale S)).mpr
      intro i
      exact @Etale.of_comp_eq S (V i).left U.left X
        (V i).hom U.hom (f i).left (V i).prop U.prop (f i).w
  exact ⟨fun hR ↦ Functor.mem_restrictedTopology_iff.mp (hle _ hR)⟩

/-- Relocalization of `𝟙 Y` composed with slice pullback along `f` is continuous. -/
instance relocalization_comp_overPullback_isContinuous {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (relocalizationFunctor (𝟙 Y) ⋙ Over.pullback f).IsContinuous
      (smallEtaleTopology Y) (overEtaleTopology X) :=
  Functor.isContinuous_comp (relocalizationFunctor (𝟙 Y)) (Over.pullback f)
    (smallEtaleTopology Y) (overEtaleTopology Y) (overEtaleTopology X)

/-- Étale base change composed with forgetting étale is continuous. -/
instance etaleBaseChange_comp_forget_isContinuous {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (etaleBaseChange f ⋙ MorphismProperty.Over.forget (@Etale S) ⊤ X).IsContinuous
      (smallEtaleTopology Y) (overEtaleTopology X) :=
  Functor.isContinuous_comp (etaleBaseChange f)
    (MorphismProperty.Over.forget (@Etale S) ⊤ X)
    (smallEtaleTopology Y) (spacesEtaleTopology X) (overEtaleTopology X)

/-- Relocalization of `𝟙 Y` followed by slice pullback along `f` identifies with étale
base change followed by forgetting étale. -/
def relocalizationPullbackIso {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    relocalizationFunctor (𝟙 Y) ⋙ Over.pullback f ≅
      etaleBaseChange f ⋙ MorphismProperty.Over.forget (@Etale S) ⊤ X :=
  associator (smallEtaleToSpaces Y)
      (MorphismProperty.Over.forget (@Etale S) ⊤ Y ⋙ Over.map (𝟙 Y))
      (Over.pullback f) ≪≫
    isoWhiskerLeft (smallEtaleToSpaces Y)
      (associator (MorphismProperty.Over.forget (@Etale S) ⊤ Y) (Over.map (𝟙 Y))
          (Over.pullback f) ≪≫
        isoWhiskerLeft (MorphismProperty.Over.forget (@Etale S) ⊤ Y)
          (isoWhiskerRight (Over.mapId Y) (Over.pullback f) ≪≫
            Functor.leftUnitor (Over.pullback f))) ≪≫
    (associator (smallEtaleToSpaces Y) (spacesEtalePullback f)
        (MorphismProperty.Over.forget (@Etale S) ⊤ X)).symm ≪≫
    isoWhiskerRight (smallEtaleInclusion_comp_spacesEtalePullback f)
      (MorphismProperty.Over.forget (@Etale S) ⊤ X)

/-- `relocalizationPullbackIso` is the composite of `Over.mapId`, the definitional
forget/pullback identification, and `smallEtaleInclusion_comp_spacesEtalePullback`. -/
theorem relocalizationPullbackIso_eq {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    relocalizationPullbackIso f =
      associator (smallEtaleToSpaces Y)
          (MorphismProperty.Over.forget (@Etale S) ⊤ Y ⋙ Over.map (𝟙 Y))
          (Over.pullback f) ≪≫
        isoWhiskerLeft (smallEtaleToSpaces Y)
          (associator (MorphismProperty.Over.forget (@Etale S) ⊤ Y) (Over.map (𝟙 Y))
              (Over.pullback f) ≪≫
            isoWhiskerLeft (MorphismProperty.Over.forget (@Etale S) ⊤ Y)
              (isoWhiskerRight (Over.mapId Y) (Over.pullback f) ≪≫
                Functor.leftUnitor (Over.pullback f))) ≪≫
        (associator (smallEtaleToSpaces Y) (spacesEtalePullback f)
            (MorphismProperty.Over.forget (@Etale S) ⊤ X)).symm ≪≫
        isoWhiskerRight (smallEtaleInclusion_comp_spacesEtalePullback f)
          (MorphismProperty.Over.forget (@Etale S) ⊤ X) := rfl

/-- Direct image along `π_X` identifies with restriction from `Over X` to the spaces étale
site followed by restriction along `smallEtaleToSpaces`. -/
def etalePiPushforwardIso (X : AlgebraicSpace S) :
    etalePiPushforward X ≅
      (MorphismProperty.Over.forget (@Etale S) ⊤ X).sheafPushforwardContinuous
          AddCommGrpCat.{u + 1} (spacesEtaleTopology X) (overEtaleTopology X) ⋙
        (smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (smallEtaleTopology X) (spacesEtaleTopology X) :=
  isoWhiskerRight
    (Functor.sheafPushforwardContinuousIso
      (isoWhiskerLeft (MorphismProperty.Over.forget (@Etale S) ⊤ X) (Over.mapId X) ≪≫
        Functor.rightUnitor (MorphismProperty.Over.forget (@Etale S) ⊤ X))
      AddCommGrpCat.{u + 1} (spacesEtaleTopology X) (overEtaleTopology X))
    ((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (smallEtaleTopology X) (spacesEtaleTopology X))

/-- `etalePiPushforwardIso` drops `Over.map (𝟙 X)` after the forgetful functor. -/
theorem etalePiPushforwardIso_eq (X : AlgebraicSpace S) :
    etalePiPushforwardIso X =
      isoWhiskerRight
        (Functor.sheafPushforwardContinuousIso
          (isoWhiskerLeft (MorphismProperty.Over.forget (@Etale S) ⊤ X) (Over.mapId X) ≪≫
            Functor.rightUnitor (MorphismProperty.Over.forget (@Etale S) ⊤ X))
          AddCommGrpCat.{u + 1} (spacesEtaleTopology X) (overEtaleTopology X))
        ((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (smallEtaleTopology X) (spacesEtaleTopology X)) := rfl


/-- Restricting an abelian sheaf on `X_spaces,étale` to `X_étale` and extending it back
is isomorphic to the identity. The forward and reverse maps are the cover-dense
extensions of the adjunction counit and of restriction of the unit. -/
def inclusionRestrictExtendIso (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology X) ⋙
      (smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology X) ≅
    𝟭 (Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :=
  let restrict :=
    (smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (smallEtaleTopology X) (spacesEtaleTopology X)
  let extend :=
    (smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
      (smallEtaleTopology X) (spacesEtaleTopology X)
  let adj :=
    (smallEtaleToSpaces X).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1}
      (smallEtaleTopology X) (spacesEtaleTopology X)
  NatIso.ofComponents
    (fun F ↦
      let i :
          (smallEtaleToSpaces X).op ⋙ ((restrict ⋙ extend).obj F).obj ≅
            (smallEtaleToSpaces X).op ⋙ F.obj :=
        { hom := (adj.counit.app (restrict.obj F)).hom
          inv := (restrict.map (adj.unit.app F)).hom
          hom_inv_id := by
            have h : adj.counit.app (restrict.obj F) ≫
                restrict.map (adj.unit.app F) = 𝟙 _ := by
              rw [← adj.inv_map_unit]
              change inv (restrict.map (adj.unit.app F)) ≫
                restrict.map (adj.unit.app F) = 𝟙 _
              exact IsIso.inv_hom_id _
            exact congrArg (sheafToPresheaf (smallEtaleTopology X)
              AddCommGrpCat.{u + 1}).map h
          inv_hom_id := by
            exact congrArg (sheafToPresheaf (smallEtaleTopology X)
              AddCommGrpCat.{u + 1}).map (adj.left_triangle_components F) }
      (fullyFaithfulSheafToPresheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}).preimageIso
        { hom := Functor.IsCoverDense.sheafHom i.hom
          inv := Functor.IsCoverDense.sheafHom i.inv
          hom_inv_id := by
            apply (Functor.IsCoverDense.restrictHomEquivHom
              (G := smallEtaleToSpaces X)).symm.injective
            change whiskerLeft (smallEtaleToSpaces X).op _ =
              whiskerLeft (smallEtaleToSpaces X).op (𝟙 _)
            erw [Functor.whiskerLeft_comp,
              Functor.IsCoverDense.sheafHom_restrict_eq (ℱ' := F) i.hom,
              Functor.IsCoverDense.sheafHom_restrict_eq
                (ℱ' := (restrict ⋙ extend).obj F) i.inv,
              Functor.whiskerLeft_id']
            exact i.hom_inv_id
          inv_hom_id := by
            apply (Functor.IsCoverDense.restrictHomEquivHom
              (G := smallEtaleToSpaces X)).symm.injective
            change whiskerLeft (smallEtaleToSpaces X).op _ =
              whiskerLeft (smallEtaleToSpaces X).op (𝟙 _)
            erw [Functor.whiskerLeft_comp,
              Functor.IsCoverDense.sheafHom_restrict_eq
                (ℱ' := (restrict ⋙ extend).obj F) i.inv,
              Functor.IsCoverDense.sheafHom_restrict_eq (ℱ' := F) i.hom,
              Functor.whiskerLeft_id']
            exact i.inv_hom_id })
    (by
      intro F G α
      apply restrict.map_injective
      apply Sheaf.hom_ext
      change whiskerLeft (smallEtaleToSpaces X).op
          ((extend.map (restrict.map α)).hom ≫ Functor.IsCoverDense.sheafHom
            (G := smallEtaleToSpaces X) (ℱ' := G)
            (adj.counit.app (restrict.obj G)).hom) =
        whiskerLeft (smallEtaleToSpaces X).op
          (Functor.IsCoverDense.sheafHom (G := smallEtaleToSpaces X) (ℱ' := F)
            (adj.counit.app (restrict.obj F)).hom ≫ α.hom)
      erw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
        Functor.IsCoverDense.sheafHom_restrict_eq (ℱ' := G),
        Functor.IsCoverDense.sheafHom_restrict_eq (ℱ' := F)]
      exact congrArg (sheafToPresheaf (smallEtaleTopology X)
        AddCommGrpCat.{u + 1}).map (adj.counit.naturality (restrict.map α)))

/-- Restricting `inclusionRestrictExtendIso` to the small étale site recovers the
adjunction counit. -/
theorem inclusionRestrictExtendIso_restrict (X : AlgebraicSpace S)
    (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :
    ((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (smallEtaleTopology X) (spacesEtaleTopology X)).map
        ((inclusionRestrictExtendIso X).hom.app F) =
      ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1}
          (smallEtaleTopology X) (spacesEtaleTopology X)).counit.app
        (((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X)).obj F) := by
  apply Sheaf.hom_ext
  change whiskerLeft (smallEtaleToSpaces X).op
    (Functor.IsCoverDense.sheafHom (G := smallEtaleToSpaces X) (ℱ' := F)
      (((smallEtaleToSpaces X).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology X)).counit.app
          (((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X)).obj F)).hom) = _
  exact Functor.IsCoverDense.sheafHom_restrict_eq (ℱ' := F) _

/-- The direct-image identification `π_{X,*} ⋙ f_small,* ≅ f_big,étale,* ⋙ π_{Y,*}`
induced by `relocalizationPullbackIso`, `etalePiPushforwardIso`, and
`inclusionRestrictExtendIso`. -/
def piPushforwardSquareIso {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    etalePiPushforward X ⋙ sheafPushforward AddCommGrpCat.{u + 1} f ≅
      etaleTopology.overMapPushforward AddCommGrpCat.{u + 1} f ⋙ etalePiPushforward Y :=
  associator (etalePiPushforward X)
      ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology X))
      ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
    isoWhiskerRight (etalePiPushforwardIso X)
      ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology X) ⋙
        (etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
    associator
      ((MorphismProperty.Over.forget (@Etale S) ⊤ X).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1} (spacesEtaleTopology X) (overEtaleTopology X))
      ((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology X))
      ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology X) ⋙
        (etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
    isoWhiskerLeft
      ((MorphismProperty.Over.forget (@Etale S) ⊤ X).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1} (spacesEtaleTopology X) (overEtaleTopology X))
      ((associator
          ((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X))
          ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X))
          ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology Y) (spacesEtaleTopology X))).symm ≪≫
        isoWhiskerRight (inclusionRestrictExtendIso X)
          ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
        Functor.leftUnitor
          ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology Y) (spacesEtaleTopology X))) ≪≫
    Functor.sheafPushforwardContinuousIso (relocalizationPullbackIso f).symm
      AddCommGrpCat.{u + 1} (smallEtaleTopology Y) (overEtaleTopology X)

/-- `piPushforwardSquareIso` is the composite of `etalePiPushforwardIso`,
`inclusionRestrictExtendIso`, and sheaf pushforward of `relocalizationPullbackIso`. -/
theorem piPushforwardSquareIso_eq {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    piPushforwardSquareIso f =
      associator (etalePiPushforward X)
          ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X))
          ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
        isoWhiskerRight (etalePiPushforwardIso X)
          ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X) ⋙
            (etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
              (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
        associator
          ((MorphismProperty.Over.forget (@Etale S) ⊤ X).sheafPushforwardContinuous
            AddCommGrpCat.{u + 1} (spacesEtaleTopology X) (overEtaleTopology X))
          ((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X))
          ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (smallEtaleTopology X) (spacesEtaleTopology X) ⋙
            (etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
              (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
        isoWhiskerLeft
          ((MorphismProperty.Over.forget (@Etale S) ⊤ X).sheafPushforwardContinuous
            AddCommGrpCat.{u + 1} (spacesEtaleTopology X) (overEtaleTopology X))
          ((associator
              ((smallEtaleToSpaces X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
                (smallEtaleTopology X) (spacesEtaleTopology X))
              ((smallEtaleToSpaces X).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
                (smallEtaleTopology X) (spacesEtaleTopology X))
              ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
                (smallEtaleTopology Y) (spacesEtaleTopology X))).symm ≪≫
            isoWhiskerRight (inclusionRestrictExtendIso X)
              ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
                (smallEtaleTopology Y) (spacesEtaleTopology X)) ≪≫
            Functor.leftUnitor
              ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
                (smallEtaleTopology Y) (spacesEtaleTopology X))) ≪≫
        Functor.sheafPushforwardContinuousIso (relocalizationPullbackIso f).symm
          AddCommGrpCat.{u + 1} (smallEtaleTopology Y) (overEtaleTopology X) := rfl

/-- The sheaf-level inverse-image square `π_Y⁻¹ ⋙ f_big,étale⁻¹ ≅ f_small⁻¹ ⋙ π_X⁻¹`,
conjugate to `piPushforwardSquareIso` along the small-pushforward and slice-pushforward
adjunctions. -/
def piInverseImageSquareIso {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    etalePiInverseImage Y ⋙ etaleTopology.overMapPullback AddCommGrpCat.{u + 1} f ≅
      sheafInverseImage AddCommGrpCat.{u + 1} f ⋙ etalePiInverseImage X :=
  (conjugateIsoEquiv
      (Adjunction.comp (sheafPushforwardAdjunction f) (etalePiAdjunction X))
      (Adjunction.comp (etalePiAdjunction Y)
        (etaleTopology.overMapPushforwardAdjunction AddCommGrpCat.{u + 1} f))).symm
    (piPushforwardSquareIso f)

/-- `piInverseImageSquareIso` is the conjugate of `piPushforwardSquareIso`. -/
theorem piInverseImageSquareIso_eq {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    piInverseImageSquareIso f =
      (conjugateIsoEquiv
          (Adjunction.comp (sheafPushforwardAdjunction f) (etalePiAdjunction X))
          (Adjunction.comp (etalePiAdjunction Y)
            (etaleTopology.overMapPushforwardAdjunction AddCommGrpCat.{u + 1} f))).symm
        (piPushforwardSquareIso f) := rfl

/-- The sheaf-level inverse-image comparison
`π_Y⁻¹ ⋙ f_big,étale⁻¹ ⟶ f_small⁻¹ ⋙ π_X⁻¹`. -/
abbrev piInverseImageSquare {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    etalePiInverseImage Y ⋙ etaleTopology.overMapPullback AddCommGrpCat.{u + 1} f ⟶
      sheafInverseImage AddCommGrpCat.{u + 1} f ⋙ etalePiInverseImage X :=
  (piInverseImageSquareIso f).hom

/-- `piInverseImageSquare` is the forward map of `piInverseImageSquareIso`. -/
theorem piInverseImageSquare_eq {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    piInverseImageSquare f = (piInverseImageSquareIso f).hom := rfl


/-- The bounded-below inverse-image square
`π_Y⁻¹ ⋙ f_big,étale⁻¹ ≅ f_small⁻¹ ⋙ π_X⁻¹` on `D⁺`. -/
def piDerivedSquareIso {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    piInverseImagePlus Y ⋙ Derived.Over.Plus.pullback etaleTopology f ≅
      smallInverseImagePlus f ⋙ piInverseImagePlus X :=
  ExactFunctor.Derived.Plus.squareIso
    (etalePiExact Y) (etaleTopology.overMapPullbackExact f)
    (smallInverseExact f) (etalePiExact X)
    ((exactFunctor _ _).isoMk (piInverseImageSquareIso f))

/-- The bounded-below inverse-image square
`a_Y⁻¹ ⋙ f_big,fppf⁻¹ ≅ f_small⁻¹ ⋙ a_X⁻¹` on `D⁺`. -/
def inverseImageSquareIso {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    aInverseAbPlus Y ⋙ Derived.Over.Plus.pullback (fppfTopology S) f ≅
      smallInverseImagePlus f ⋙ aInverseAbPlus X :=
  associator (piInverseImagePlus Y) (Derived.Plus.pullback etale_le_fppf Y)
      (Derived.Over.Plus.pullback (fppfTopology S) f) ≪≫
    isoWhiskerLeft (piInverseImagePlus Y)
      (Derived.Plus.overMapPullbackComparisonIso etale_le_fppf f).symm ≪≫
    (associator (piInverseImagePlus Y) (Derived.Over.Plus.pullback etaleTopology f)
      (Derived.Plus.pullback etale_le_fppf X)).symm ≪≫
    isoWhiskerRight (piDerivedSquareIso f) (Derived.Plus.pullback etale_le_fppf X) ≪≫
    associator (smallInverseImagePlus f) (piInverseImagePlus X)
      (Derived.Plus.pullback etale_le_fppf X)

/-- The canonical derived base-change transformation
`R f_small,* ⋙ a_Y⁻¹ ⟶ a_X⁻¹ ⋙ R f_big,fppf,*`. -/
def derivedBaseChange {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Adjunction.Derived.Plus.right (sheafPushforward AddCommGrpCat.{u + 1} f) ⋙
        aInverseAbPlus Y ⟶
      aInverseAbPlus X ⋙ Derived.Over.Plus.pushforward (fppfTopology S) f :=
  DerivedBaseChange.map
    (Adjunction.Derived.Plus.adjunction (smallInverseExact f)
      (sheafPushforward AddCommGrpCat.{u + 1} f) (sheafPushforwardAdjunction f))
    (Derived.Over.Plus.adjunction (fppfTopology S) f) (inverseImageSquareIso f)

/-- `derivedBaseChange` is the mate of `inverseImageSquareIso`. -/
theorem derivedBaseChange_eq {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    derivedBaseChange f =
      DerivedBaseChange.map
        (Adjunction.Derived.Plus.adjunction (smallInverseExact f)
          (sheafPushforward AddCommGrpCat.{u + 1} f) (sheafPushforwardAdjunction f))
        (Derived.Over.Plus.adjunction (fppfTopology S) f) (inverseImageSquareIso f) := rfl

/-- The component of canonical derived base change at `K ∈ D⁺(X_étale)`. -/
abbrev derivedBaseChangeApp {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    (aInverseAbPlus Y).obj
        ((Adjunction.Derived.Plus.right (sheafPushforward AddCommGrpCat.{u + 1} f)).obj K) ⟶
      (Derived.Over.Plus.pushforward (fppfTopology S) f).obj ((aInverseAbPlus X).obj K) :=
  (derivedBaseChange f).app K

/-- `derivedBaseChangeApp` is the component of `derivedBaseChange`. -/
theorem derivedBaseChangeApp_eq {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    derivedBaseChangeApp f K = (derivedBaseChange f).app K := rfl

end AlgebraicGeometry.AlgebraicSpace.FppfEtale

end

end
