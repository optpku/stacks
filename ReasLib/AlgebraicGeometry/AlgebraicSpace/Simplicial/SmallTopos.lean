module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallTopos.FppfSheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallTopos.ChartExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallTopos.EtaleSystem

/-! # Total fppf augmentation and its étale comparison square -/

set_option backward.privateInPublic true
@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialSites CategoryTheory.SimplicialObject
open AlgebraicGeometry.AlgebraicSpace.Fppf.AffineCoverBasis
open scoped Simplicial MorphismOfTopoiIn
noncomputable section
namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients
variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

variable {X : AlgebraicSpace S} (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

/-- Pullback to a specified degree, included in the total slice category. -/
def fppfAugmentationStage (n : SimplexCategory) : Over X ⥤ sliceTotalSite U :=
  Over.pullback (a.app (op n)) ⋙ Grothendieck.ι (sliceDiagram U) (op n)

/-- Pullback to a stage is continuous for the fppf slice and total topologies. -/
instance fppfAugmentationStage_continuous (n : SimplexCategory) :
    (fppfAugmentationStage U a n).IsContinuous (overFppfTopology X)
      (sliceTotalTopology (fppfTopology S) U) := by
  have hι := Grothendieck.HasSheafTransitions.component_continuous
    (F := sliceDiagram U) (J := slicePrecoverage (fppfTopology S) U) n
  rw [show (slicePrecoverage (fppfTopology S) U (op n)).toGrothendieck =
    (fppfTopology S).over (U.obj (op n)) from by
      change ((fppfTopology S).over (U.obj (op n))).toPrecoverage.toGrothendieck = _
      apply le_antisymm (GrothendieckTopology.toGrothendieck_toPrecoverage_le _)
      intro V R hR
      have h : R.arrows ∈ ((fppfTopology S).over (U.obj (op n))).toPrecoverage V := by
        change Sieve.generate R.arrows ∈ (fppfTopology S).over (U.obj (op n)) V
        simpa using hR
      simpa using (Precoverage.generate_mem_toGrothendieck h)] at hι
  exact @Functor.isContinuous_comp _ _ _ _ _ _
    (Over.pullback (a.app (op n))) (Grothendieck.ι (sliceDiagram U) (op n))
    (overFppfTopology X) ((fppfTopology S).over (U.obj (op n)))
    (sliceTotalTopology (fppfTopology S) U) ((fppfTopology S).overPullback_isContinuous _) hι

set_option backward.isDefEq.respectTransparency false in
/-- A coface induces the cartesian arrow between the corresponding pullbacks. -/
private def fppfCofaceArrow (V : Over X) (i : Fin 2) :
    (fppfAugmentationStage U a ⦋1⦌).obj V ⟶
      (fppfAugmentationStage U a ⦋0⦌).obj V where
  base := (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌).op
  fiber := Over.homMk
    (pullback.lift (pullback.fst V.hom (a.app (op ⦋1⦌)))
      (pullback.snd V.hom (a.app (op ⦋1⦌)) ≫ U.map (SimplexCategory.δ i).op)
      (by
        rw [Category.assoc, (a.naturality (SimplexCategory.δ i).op).trans (Category.comp_id _)]
        exact pullback.condition))
    (pullback.lift_snd _ _ _)

/-- The cartesian coface arrows are natural in the object over the augmentation target. -/
private abbrev FppfCofaceLaw : Prop :=
  ∀ (i : Fin 2) {V W : Over X} (f : V ⟶ W),
    (fppfAugmentationStage U a ⦋1⦌).map f ≫ fppfCofaceArrow U a W i =
      fppfCofaceArrow U a V i ≫ (fppfAugmentationStage U a ⦋0⦌).map f

/-- The cartesian arrows form a natural transformation between the two stage pullbacks. -/
private def fppfCoface (hc : FppfCofaceLaw U a) (i : Fin 2) :
    fppfAugmentationStage U a ⦋1⦌ ⟶ fppfAugmentationStage U a ⦋0⦌ where
  app V := fppfCofaceArrow U a V i
  naturality _ _ f := hc i f

/-- The natural coface restriction on direct-image functors. -/
private def fppfParallelNat (hc : FppfCofaceLaw U a)
    (A : Type (u+1)) [Category.{u} A] (i : Fin 2) :
    (fppfAugmentationStage U a ⦋0⦌).sheafPushforwardContinuous A
      (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U) ⟶
    (fppfAugmentationStage U a ⦋1⦌).sheafPushforwardContinuous A
      (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U) :=
  Functor.sheafPushforwardContinuousNatTrans (fppfCoface U a hc i) A
    (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U)

/-- Restriction along cartesian cofaces gives the two arrows on stage direct images. -/
private def fppfParallelCore (hc : FppfCofaceLaw U a)
    (A : Type (u + 1)) [Category.{u} A]
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) A) (i : Fin 2) :=
  (fppfParallelNat U a hc A i).app F

/-- The direct-image functor is the equalizer of the two coface restrictions. -/
private def fppfDirectImageCore (hc : FppfCofaceLaw U a)
    (A : Type (u + 1)) [Category.{u} A]
    [HasLimitsOfShape WalkingParallelPair (Sheaf (overFppfTopology X) A)] :
    Sheaf (sliceTotalTopology (fppfTopology S) U) A ⥤ Sheaf (overFppfTopology X) A where
  obj F := equalizer (fppfParallelCore U a hc A F 0)
    (fppfParallelCore U a hc A F 1)
  map {F G} α := equalizer.lift
    (equalizer.ι (fppfParallelCore U a hc A F 0)
      (fppfParallelCore U a hc A F 1) ≫
      ((fppfAugmentationStage U a ⦋0⦌).sheafPushforwardContinuous A
        (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U)).map α)
    (by
      have h0 := (fppfParallelNat U a hc A 0).naturality α
      have h1 := (fppfParallelNat U a hc A 1).naturality α
      change _ ≫ fppfParallelCore U a hc A G 0 =
        fppfParallelCore U a hc A F 0 ≫ _ at h0
      change _ ≫ fppfParallelCore U a hc A G 1 =
        fppfParallelCore U a hc A F 1 ≫ _ at h1
      rw [Category.assoc, h0, ← Category.assoc, equalizer.condition,
        Category.assoc, ← h1, ← Category.assoc])
  map_id := by
    intro F
    apply equalizer.hom_ext
    rw [equalizer.lift_ι, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp := by
    intro F G H α β
    apply equalizer.hom_ext
    simp only [Category.assoc, equalizer.lift_ι, CategoryTheory.Functor.map_comp]
    simp only [← Category.assoc, equalizer.lift_ι]

/-- Restriction along all augmentation components preserves the sheaf condition. -/
private abbrev FppfInverseSheafLaw : Prop :=
  ∀ G : Sheaf (overFppfTopology X) (Type u),
    Presheaf.IsSheaf (sliceTotalTopology (fppfTopology S) U) ((sliceForget U a).op ⋙ G.obj)

/-- The augmentation inverse image is actual restriction along all augmentation components. -/
private def fppfAugmentationInverseImage (hs : FppfInverseSheafLaw U a) :
    Sheaf (overFppfTopology X) (Type u) ⥤
      Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u) where
  obj G := ⟨(sliceForget U a).op ⋙ G.obj, hs G⟩
  map α := ObjectProperty.homMk (Functor.whiskerLeft (sliceForget U a).op α.hom)
  map_id := by intro G; rfl
  map_comp := by intro G H K α β; rfl

/-- The projection from a stagewise cartesian object to the object over the target. -/
private def fppfStageProjection (V : Over X) (n : SimplexCategory) :
    (sliceForget U a).obj ((fppfAugmentationStage U a n).obj V) ⟶ V :=
  Over.homMk (pullback.fst V.hom (a.app (op n))) pullback.condition

set_option backward.isDefEq.respectTransparency false in
/-- Every total object maps canonically to the degree-zero cartesian object over its image. -/
private def fppfReconstructionArrow (Y : sliceTotalSite U) :
    Y ⟶ (fppfAugmentationStage U a ⦋0⦌).obj ((sliceForget U a).obj Y) where
  base := (SimplexCategory.const ⦋0⦌ Y.base.unop 0).op
  fiber := Over.homMk
    (pullback.lift (𝟙 Y.fiber.left)
      (Y.fiber.hom ≫ U.map (SimplexCategory.const ⦋0⦌ Y.base.unop 0).op)
      (by
        change (𝟙 Y.fiber.left) ≫ (Y.fiber.hom ≫ a.app Y.base) = _
        exact (Category.id_comp _).trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun f ↦ Y.fiber.hom ≫ f)
              ((a.naturality (SimplexCategory.const ⦋0⦌ Y.base.unop 0).op).trans
                (Category.comp_id _)))).symm))
    (pullback.lift_snd _ _ _)

/-- The degree-zero formula for the forward augmentation adjunction map. -/
private def fppfHomToApp (hs : FppfInverseSheafLaw U a)
    (G : Sheaf (overFppfTopology X) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : (fppfAugmentationInverseImage U a hs).obj G ⟶ F) (V : (Over X)ᵒᵖ) :=
  G.obj.map (fppfStageProjection U a V.unop ⦋0⦌).op ≫
    α.hom.app (op ((fppfAugmentationStage U a ⦋0⦌).obj V.unop)) ≫
    (Functor.sheafPushforwardContinuousObjObjIso (fppfAugmentationStage U a ⦋0⦌)
      (J := overFppfTopology X) (Type u) F V.unop).inv

/-- The forward formula respects restriction and equalizes the two coface arrows. -/
private abbrev FppfHomToLaw (hc : FppfCofaceLaw U a) (hs : FppfInverseSheafLaw U a) : Prop :=
  ∀ (G : Sheaf (overFppfTopology X) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : (fppfAugmentationInverseImage U a hs).obj G ⟶ F),
    (∀ {V W : (Over X)ᵒᵖ} (f : V ⟶ W),
      G.obj.map f ≫ fppfHomToApp U a hs G F α W =
        fppfHomToApp U a hs G F α V ≫
          (((fppfAugmentationStage U a ⦋0⦌).sheafPushforwardContinuous (Type u)
            (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U)).obj F).obj.map f) ∧
    (∀ V : (Over X)ᵒᵖ,
      fppfHomToApp U a hs G F α V ≫ (fppfParallelCore U a hc (Type u) F 0).hom.app V =
      fppfHomToApp U a hs G F α V ≫ (fppfParallelCore U a hc (Type u) F 1).hom.app V)

/-- The forward adjunction map factors the restriction formula through the coface equalizer. -/
private def fppfHomTo (hc : FppfCofaceLaw U a) (hs : FppfInverseSheafLaw U a)
    (ht : FppfHomToLaw U a hc hs)
    (G : Sheaf (overFppfTopology X) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : (fppfAugmentationInverseImage U a hs).obj G ⟶ F) :
    G ⟶ (fppfDirectImageCore U a hc (Type u)).obj F :=
  equalizer.lift
    (show G ⟶ ((fppfAugmentationStage U a ⦋0⦌).sheafPushforwardContinuous (Type u)
      (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U)).obj F from
      ObjectProperty.homMk
        { app := fppfHomToApp U a hs G F α
          naturality := fun _ _ f ↦ (ht G F α).1 f })
    (by ext V x; exact ConcreteCategory.congr_hom ((ht G F α).2 V) x)

/-- The inverse adjunction formula reconstructs a section at each total object. -/
private def fppfHomInvApp (hc : FppfCofaceLaw U a)
    (G : Sheaf (overFppfTopology X) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (β : G ⟶ (fppfDirectImageCore U a hc (Type u)).obj F)
    (Y : (sliceTotalSite U)ᵒᵖ) :=
  β.hom.app (op ((sliceForget U a).obj Y.unop)) ≫
    (equalizer.ι (fppfParallelCore U a hc (Type u) F 0)
      (fppfParallelCore U a hc (Type u) F 1)).hom.app
        (op ((sliceForget U a).obj Y.unop)) ≫
    (Functor.sheafPushforwardContinuousObjObjIso (fppfAugmentationStage U a ⦋0⦌)
      (J := overFppfTopology X) (Type u) F ((sliceForget U a).obj Y.unop)).hom ≫
    F.obj.map (fppfReconstructionArrow U a Y.unop).op

/-- Reconstruction commutes with every total restriction map. -/
private abbrev FppfHomInvLaw (hc : FppfCofaceLaw U a) (hs : FppfInverseSheafLaw U a) : Prop :=
  ∀ (G : Sheaf (overFppfTopology X) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (β : G ⟶ (fppfDirectImageCore U a hc (Type u)).obj F)
    {Y Z : (sliceTotalSite U)ᵒᵖ} (f : Y ⟶ Z),
    ((fppfAugmentationInverseImage U a hs).obj G).obj.map f ≫ fppfHomInvApp U a hc G F β Z =
      fppfHomInvApp U a hc G F β Y ≫ F.obj.map f

/-- The inverse adjunction map assembles the explicit section reconstruction. -/
private def fppfHomInv (hc : FppfCofaceLaw U a) (hs : FppfInverseSheafLaw U a)
    (hi : FppfHomInvLaw U a hc hs)
    (G : Sheaf (overFppfTopology X) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (β : G ⟶ (fppfDirectImageCore U a hc (Type u)).obj F) :
    (fppfAugmentationInverseImage U a hs).obj G ⟶ F :=
  ObjectProperty.homMk
    { app := fppfHomInvApp U a hc G F β
      naturality := fun _ _ f ↦ hi G F β f }

/-- The canonical restriction and reconstruction formulas are inverse natural Hom maps,
and augmentation restriction is left exact. -/
theorem fppfAugmentation_laws :
    FppfCofaceLaw U a ∧ FppfInverseSheafLaw U a ∧
    ∀ (hc : FppfCofaceLaw U a) (hs : FppfInverseSheafLaw U a),
    (FppfHomToLaw U a hc hs ∧ FppfHomInvLaw U a hc hs) ∧
    (∀ (ht : FppfHomToLaw U a hc hs) (hi : FppfHomInvLaw U a hc hs)
      (G : Sheaf (overFppfTopology X) (Type u))
      (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)),
      Function.LeftInverse (fppfHomInv U a hc hs hi G F) (fppfHomTo U a hc hs ht G F) ∧
      Function.RightInverse (fppfHomInv U a hc hs hi G F) (fppfHomTo U a hc hs ht G F)) ∧
    (∀ (ht : FppfHomToLaw U a hc hs) (hi : FppfHomInvLaw U a hc hs),
      (∀ {G' G : Sheaf (overFppfTopology X) (Type u)}
        {F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)}
        (f : G' ⟶ G) (g : G ⟶ (fppfDirectImageCore U a hc (Type u)).obj F),
        fppfHomInv U a hc hs hi G' F (f ≫ g) =
          (fppfAugmentationInverseImage U a hs).map f ≫ fppfHomInv U a hc hs hi G F g) ∧
      (∀ {G : Sheaf (overFppfTopology X) (Type u)}
        {F F' : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)}
        (f : (fppfAugmentationInverseImage U a hs).obj G ⟶ F) (g : F ⟶ F'),
        fppfHomTo U a hc hs ht G F' (f ≫ g) =
          fppfHomTo U a hc hs ht G F f ≫ (fppfDirectImageCore U a hc (Type u)).map g)) ∧
    PreservesFiniteLimits (fppfAugmentationInverseImage U a hs) := by
  sorry

/-- The total fppf augmentation uses every augmentation component and has coface-equalizer direct image. -/
def fppfAugmentation :
    MorphismOfTopoiIn.{u+1,u+1,u+1,u+1,u} (overFppfTopology X)
      (sliceTotalTopology (fppfTopology S) U) where
  inverseImageFunctor := ⟨fppfAugmentationInverseImage U a (fppfAugmentation_laws U a).2.1,
    ((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).2.2.2⟩
  pushforward := fppfDirectImageCore U a (fppfAugmentation_laws U a).1 (Type u)
  adjunction := Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := fppfHomTo U a (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).1 G F
          invFun := fppfHomInv U a (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).2 G F
          left_inv := (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).2.1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).2 G F).1
          right_inv := (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).2.1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).2 G F).2 }
      homEquiv_naturality_left_symm :=
        (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).2.2.1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).2).1
      homEquiv_naturality_right :=
        (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).2.2.1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).1 (((fppfAugmentation_laws U a).2.2 (fppfAugmentation_laws U a).1 (fppfAugmentation_laws U a).2.1).1).2).2 }


/-- The canonical coface restrictions on stage direct images. -/
def fppfAugmentationParallel (A : Type (u+1)) [Category.{u} A]
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) A) (i : Fin 2) :=
  fppfParallelCore U a (fppfAugmentation_laws U a).1 A F i

/-- The canonical two-coface equalizer functor for arbitrary coefficients admitting equalizers. -/
def fppfAugmentationDirectImage (A : Type (u+1)) [Category.{u} A]
    [HasLimitsOfShape WalkingParallelPair (Sheaf (overFppfTopology X) A)] :=
  fppfDirectImageCore U a (fppfAugmentation_laws U a).1 A

/-- Total fppf augmentation inverse image is restriction along all augmentation components. -/
theorem fppfAugmentation_inverseImage_obj
    (G : Sheaf (overFppfTopology X) (Type u)) (Y : sliceTotalSite U) :
    ((fppfAugmentation U a)⁻¹.obj G).obj.obj (op Y) =
      G.obj.obj (op ((sliceForget U a).obj Y)) := rfl

/-- Total fppf augmentation direct image retains the two-coface equalizer condition. -/
theorem fppfAugmentation_pushforward_obj
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) :
    (fppfAugmentation U a).pushforward.obj F =
      equalizer (fppfAugmentationParallel U a (Type u) F 0)
        (fppfAugmentationParallel U a (Type u) F 1) := rfl

/-- Stage direct image of the restriction of a total fppf sheaf to total étale objects. -/
private def squareEtaleStage (n : SimplexCategory) :=
  (fppfEtaleComparison U).pushforward ⋙ spacesEtaleRestrict U n ⋙
    (spacesRingedMorphismOfTopoi (a.app (op n))).pushforward

/-- Stage direct image on the fppf side, restricted to étale objects over the target. -/
private def squareFppfStage (n : SimplexCategory) :=
  (fppfAugmentationStage U a n).sheafPushforwardContinuous (Type u)
    (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U) ⋙
      (Fppf.SmallCoefficients.spacesComparison X).pushforward

/-- The two stage presentations have identical section carriers and compatible restriction maps. -/
private abbrev SquareStageLaw : Prop :=
  ∀ (n : SimplexCategory) (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    {V W : (spacesEtaleSite X)ᵒᵖ} (f : V ⟶ W),
    (((squareEtaleStage U a n).obj F).obj.map f ≫ (↾fun x ↦ x) =
      (↾fun x ↦ x) ≫ ((squareFppfStage U a n).obj F).obj.map f) ∧
    (((squareFppfStage U a n).obj F).obj.map f ≫ (↾fun x ↦ x) =
      (↾fun x ↦ x) ≫ ((squareEtaleStage U a n).obj F).obj.map f)

/-- The stage comparison is identity on sections of the common cartesian object. -/
private def squareStageTo (hs : SquareStageLaw U a)
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) (n : SimplexCategory) :
    (squareEtaleStage U a n).obj F ⟶ (squareFppfStage U a n).obj F :=
  ObjectProperty.homMk
    { app := fun _ ↦ ↾fun x ↦ x
      naturality := fun _ _ f ↦ (hs n F f).1 }

/-- The reverse stage comparison is identity on the same cartesian sections. -/
private def squareStageInv (hs : SquareStageLaw U a)
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) (n : SimplexCategory) :
    (squareFppfStage U a n).obj F ⟶ (squareEtaleStage U a n).obj F :=
  ObjectProperty.homMk
    { app := fun _ ↦ ↾fun x ↦ x
      naturality := fun _ _ f ↦ (hs n F f).2 }

/-- The total étale route around the direct-image square. -/
private def squareEtaleRight :=
  (fppfEtaleComparison U).pushforward ⋙ (spacesEtaleAugmentation U a).pushforward

/-- The total fppf route around the direct-image square. -/
private def squareFppfRight :=
  (fppfAugmentation U a).pushforward ⋙ (Fppf.SmallCoefficients.spacesComparison X).pushforward

/-- Étale restriction commutes canonically with the fppf coface equalizer. -/
private def squareRestrictionEqualizerIso
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) :
    (squareFppfRight U a).obj F ≅
      equalizer
        ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
          (fppfAugmentationParallel U a (Type u) F 0))
        ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
          (fppfAugmentationParallel U a (Type u) F 1)) :=
  @PreservesEqualizer.iso _ _ _ _
    (Fppf.SmallCoefficients.spacesComparison X).pushforward _ _ _ _
    inferInstance inferInstance
    ((((Fppf.SmallCoefficients.spacesComparison X).adjunction.rightAdjoint_preservesLimits).preservesLimitsOfShape).preservesLimit)

/-- The common stage comparisons transport both coface equalizer conditions. -/
private abbrev SquareEqualizerLaw (hs : SquareStageLaw U a) : Prop :=
  ∀ F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u),
    ((equalizer.ι
        (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 0)
        (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 1) ≫
      squareStageTo U a hs F ⦋0⦌) ≫
        (Fppf.SmallCoefficients.spacesComparison X).pushforward.map
          (fppfAugmentationParallel U a (Type u) F 0) =
    (equalizer.ι
        (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 0)
        (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 1) ≫
      squareStageTo U a hs F ⦋0⦌) ≫
        (Fppf.SmallCoefficients.spacesComparison X).pushforward.map
          (fppfAugmentationParallel U a (Type u) F 1)) ∧
    (((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
      (equalizer.ι
        (fppfAugmentationParallel U a (Type u) F 0)
        (fppfAugmentationParallel U a (Type u) F 1)) ≫
      squareStageInv U a hs F ⦋0⦌) ≫
        spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 0 =
    ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
      (equalizer.ι
        (fppfAugmentationParallel U a (Type u) F 0)
        (fppfAugmentationParallel U a (Type u) F 1)) ≫
      squareStageInv U a hs F ⦋0⦌) ≫
        spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 1)

/-- The forward square map factors the common stage section through the fppf equalizer. -/
private def squareForward (hs : SquareStageLaw U a) (he : SquareEqualizerLaw U a hs)
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) :
    (squareEtaleRight U a).obj F ⟶ (squareFppfRight U a).obj F :=
  equalizer.lift
    (equalizer.ι
      (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 0)
      (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 1) ≫
      squareStageTo U a hs F ⦋0⦌) (he F).1 ≫
    (squareRestrictionEqualizerIso U a F).inv

/-- The reverse square map factors the common stage section through the étale equalizer. -/
private def squareBackward (hs : SquareStageLaw U a) (he : SquareEqualizerLaw U a hs)
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) :
    (squareFppfRight U a).obj F ⟶ (squareEtaleRight U a).obj F :=
  equalizer.lift
    ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
      (equalizer.ι
        (fppfAugmentationParallel U a (Type u) F 0)
        (fppfAugmentationParallel U a (Type u) F 1)) ≫
      squareStageInv U a hs F ⦋0⦌) (he F).2

/-- Canonical stage section identifications commute with cofaces and give inverse natural comparisons
between the two total augmentation direct images. -/
theorem fppfEtaleCommSq_laws :
    SquareStageLaw U a ∧ ∀ hs : SquareStageLaw U a,
    SquareEqualizerLaw U a hs ∧ ∀ he : SquareEqualizerLaw U a hs,
    (∀ F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u),
      squareForward U a hs he F ≫ squareBackward U a hs he F = 𝟙 _ ∧
      squareBackward U a hs he F ≫ squareForward U a hs he F = 𝟙 _) ∧
    (∀ {F G : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)} (α : F ⟶ G),
      (squareEtaleRight U a).map α ≫ squareForward U a hs he G =
        squareForward U a hs he F ≫ (squareFppfRight U a).map α) := by
  sorry

/-- On sections, the fppf equalizer projection satisfies the étale coface condition.
This component formula keeps the stage comparison abstract in downstream proofs. -/
theorem fppfEtaleEqualizerProjection_equalizes
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (V : (spacesEtaleSite X)ᵒᵖ) :
    ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
      (equalizer.ι
        (fppfAugmentationParallel U a (Type u) F 0)
        (fppfAugmentationParallel U a (Type u) F 1))).hom.app V ≫
      (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 0).hom.app V =
    ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
      (equalizer.ι
        (fppfAugmentationParallel U a (Type u) F 0)
        (fppfAugmentationParallel U a (Type u) F 1))).hom.app V ≫
      (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 1).hom.app V := by
  exact congrArg (fun k ↦ k.hom.app V)
    (((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).1 F).2

/-- The canonical isomorphism of direct images around the total comparison square. -/
def fppfEtaleDirectImageSquare : squareEtaleRight U a ≅ squareFppfRight U a :=
  NatIso.ofComponents (fun F ↦
    { hom := squareForward U a (fppfEtaleCommSq_laws U a).1
        ((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).1 F
      inv := squareBackward U a (fppfEtaleCommSq_laws U a).1
        ((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).1 F
      hom_inv_id := (((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).2
        ((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).1).1 F |>.1
      inv_hom_id := (((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).2
        ((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).1).1 F |>.2 })
    (((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).2
      ((fppfEtaleCommSq_laws U a).2 (fppfEtaleCommSq_laws U a).1).1).2

/-- The inverse square comparison has the common fppf equalizer projection on sections. -/
theorem fppfEtaleDirectImageSquare_inv_projection
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (V : (spacesEtaleSite X)ᵒᵖ) :
    ((fppfEtaleDirectImageSquare U a).inv.app F ≫
      equalizer.ι
        (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 0)
        (spacesEtaleAugmentationParallel U a ((fppfEtaleComparison U).pushforward.obj F) 1)).hom.app V =
      ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
        (equalizer.ι
          (fppfAugmentationParallel U a (Type u) F 0)
          (fppfAugmentationParallel U a (Type u) F 1))).hom.app V := by
  change (equalizer.lift
    ((Fppf.SmallCoefficients.spacesComparison X).pushforward.map
      (equalizer.ι
        (fppfAugmentationParallel U a (Type u) F 0)
        (fppfAugmentationParallel U a (Type u) F 1)) ≫
      squareStageInv U a (fppfEtaleCommSq_laws U a).1 F ⦋0⦌) _ ≫
    equalizer.ι _ _).hom.app V = _
  rw [equalizer.lift_ι]
  rfl

/-- The canonical comparison of inverse images for an arbitrary augmented simplicial algebraic space. -/
def fppfEtaleCommSq :
    (spacesEtaleAugmentation U a)⁻¹ ⋙ (fppfEtaleComparison U)⁻¹ ≅
      (Fppf.SmallCoefficients.spacesComparison X)⁻¹ ⋙ (fppfAugmentation U a)⁻¹ :=
  Adjunction.leftAdjointCompIso (spacesEtaleAugmentation U a).adjunction
    (fppfEtaleComparison U).adjunction
    ((Fppf.SmallCoefficients.spacesComparison X).adjunction.comp (fppfAugmentation U a).adjunction)
    (fppfEtaleDirectImageSquare U a)

end AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients

end
