module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Indiscrete.Derived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Ordinary sheaf tensor and the transported cell model

For arbitrary unbounded sheaf complexes, evaluate on the top open, take the specified module
cell replacement, and generate sheaf complexes. Their tensor below is the ordinary sheaf tensor
with direct-sum totalization. The comparison uses the actual tensorator of top-open generation,
not a new name for the transported bifunctor. The augmentation square records the structure map
to the ordinary tensor of the original sheaf complexes.

The augmented replacement exhibits this model as a left derived functor of the actual
homotopy tensor source. The final comparison lands in its canonical `Bifunctor.functor`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace

noncomputable section

universe u d₁ d₂

namespace SheafOfModules.Indiscrete.DerivedTensorBridge

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}} [IndiscreteTopology X] [Nonempty X]
variable (O : TopCat.Sheaf CommRingCat.{u} X)

/-- The actual category of module sheaves, with the ringed-site tensor structure. -/
abbrev Layers := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)

/-- The top-open coefficient ring. -/
abbrev TopRing := (TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X))

/-- The actual top-open equivalence, with coefficient universe fixed to `u`. -/
abbrev baseEquivalence : ModuleCat.{u} (TopRing O) ≌ Layers O :=
  equivalence (TopCat.Sheaf.ringSheafOfComm O)

-- Pin the existing canonical instances to `O`: recovering a commutative sheaf from its
-- underlying ring sheaf is not a typeclass unification rule.
local instance generationMonoidal : (baseEquivalence O).functor.Monoidal :=
  ofTopFunctorMonoidal O

local instance generationAdditive : (baseEquivalence O).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

local instance evaluationAdditive : (baseEquivalence O).inverse.Additive :=
  (baseEquivalence O).inverse_additive

local instance layerMonoidalPreadditive : MonoidalPreadditive (Layers O) :=
  SheafOfModules.RingedSite.monoidalPreadditive (O := O)

local instance layerHasTensor (A B : GradedObject ℤ (Layers O)) :
    GradedObject.HasTensor A B :=
  SheafOfModules.RingedSite.IntGraded.hasTensor (O := O) A B

local instance layerHasGoodTensorLeft (A B C : GradedObject ℤ (Layers O)) :
    GradedObject.HasGoodTensor₁₂Tensor A B C :=
  RingedSite.CochainComplex.IntGraded.hasGoodTensor₁₂Tensor O A B C

local instance layerHasGoodTensorRight (A B C : GradedObject ℤ (Layers O)) :
    GradedObject.HasGoodTensorTensor₂₃ A B C :=
  RingedSite.CochainComplex.IntGraded.hasGoodTensorTensor₂₃ O A B C

local instance layerHasTensorFour (A B C D : GradedObject ℤ (Layers O)) :
    GradedObject.HasTensor₄ObjExt A B C D :=
  RingedSite.CochainComplex.IntGraded.hasTensor₄ObjExt O A B C D

local instance layerTensorLeftEmpty (A : Layers O) :
    PreservesColimit (Functor.empty.{0} (Layers O)) ((curriedTensor (Layers O)).obj A) :=
  Functor.preservesInitialObject_of_preservesZeroMorphisms _

local instance layerTensorRightEmpty (A : Layers O) :
    PreservesColimit (Functor.empty.{0} (Layers O)) ((curriedTensor (Layers O)).flip.obj A) :=
  Functor.preservesInitialObject_of_preservesZeroMorphisms _

/-- Top-open evaluation applied termwise. -/
abbrev topComplex : CochainComplex (Layers O) ℤ ⥤
    CochainComplex (ModuleCat.{u} (TopRing O)) ℤ :=
  (baseEquivalence O).inverse.mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- Generation from the top open applied termwise. -/
abbrev generateComplex : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ ⥤
    CochainComplex (Layers O) ℤ :=
  (baseEquivalence O).functor.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The specified replacement on sheaf complexes; no resolution is chosen from existence. -/
def replacementFunctor : CochainComplex (Layers O) ℤ ⥤ CochainComplex (Layers O) ℤ :=
  topComplex O ⋙ ModuleCat.CellReplacement.functor (TopRing O) ⋙ generateComplex O

/-- The generated module cell replacement of an arbitrary sheaf complex. -/
abbrev replacement (G : CochainComplex (Layers O) ℤ) := (replacementFunctor O).obj G

/-- The actual augmentation: the image of the module cell augmentation, followed by the
termwise counit of the indiscrete equivalence. -/
def augmentation (G : CochainComplex (Layers O) ℤ) : replacement O G ⟶ G :=
  (generateComplex O).map (ModuleCat.CellReplacement.augmentation ((topComplex O).obj G)) ≫
    (((baseEquivalence O).mapHomologicalComplex
      (ComplexShape.up ℤ)).counitIso.app G).hom

set_option maxHeartbeats 1000000 in
/-- The generated cell complex is K-flat for the actual sheaf tensor totalization. -/
theorem replacement_isKFlat (G : CochainComplex (Layers O) ℤ) :
    (replacement O G).IsKFlat := by
  rw [CochainComplex.isKFlat_iff]
  intro M _ hM n
  have htop : ((topComplex O).obj M).Acyclic := by
    intro i
    exact (hM i).map (baseEquivalence O).inverse
  have hmod : ((topComplex O).obj M ⊗
      ModuleCat.CellReplacement.replacement ((topComplex O).obj G)).Acyclic :=
    ModuleCat.DerivedTensorCellModel.replacement_isKFlat ((topComplex O).obj G) htop
  have hgen : ((generateComplex O).obj
      ((topComplex O).obj M ⊗ ModuleCat.CellReplacement.replacement
        ((topComplex O).obj G))).Acyclic := by
    intro i
    exact (hmod i).map (baseEquivalence O).functor
  letI := Functor.Cochain.tensorComparison_isIso_of_preservesColimits
    (baseEquivalence O).functor ((topComplex O).obj M)
    (ModuleCat.CellReplacement.replacement ((topComplex O).obj G))
  let e := (asIso (Functor.Cochain.tensorComparison
      (baseEquivalence O).functor ((topComplex O).obj M)
      (ModuleCat.CellReplacement.replacement ((topComplex O).obj G)))).symm ≪≫
    (MonoidalCategory.tensor (CochainComplex (Layers O) ℤ)).mapIso
      ((((baseEquivalence O).mapHomologicalComplex
        (ComplexShape.up ℤ)).counitIso.app M).prod (Iso.refl (replacement O G)))
  exact (hgen n).of_iso e

/-- The specified sheaf augmentation is a quasi-isomorphism. -/
theorem augmentation_quasiIso (G : CochainComplex (Layers O) ℤ) :
    QuasiIso (augmentation O G) := by
  letI := ModuleCat.CellReplacement.augmentation_quasiIso_base ((topComplex O).obj G)
  have hmap : QuasiIso ((generateComplex O).map
      (ModuleCat.CellReplacement.augmentation ((topComplex O).obj G))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ (baseEquivalence O).functor
  dsimp only [augmentation]
  exact quasiIso_comp _ _ (hφ := hmap)

/-- Ordinary sheaf tensor of the two specified replacements, with unbounded totalization. -/
def ordinaryReplacementTensor :
    CochainComplex (Layers O) ℤ × CochainComplex (Layers O) ℤ ⥤
      CochainComplex (Layers O) ℤ :=
  (replacementFunctor O).prod (replacementFunctor O) ⋙
    MonoidalCategory.tensor (CochainComplex (Layers O) ℤ)

/-- The ordinary totalized augmentation in both variables. -/
def tensorAugmentation (G H : CochainComplex (Layers O) ℤ) :
    (ordinaryReplacementTensor O).obj (G, H) ⟶ G ⊗ H :=
  augmentation O G ⊗ₘ augmentation O H

/-- The actual tensor-total comparison is invertible: top-open generation is an equivalence
and hence preserves the coproducts in every total degree. This only inverts this specified map. -/
theorem tensorComparison_isIso
    (K L : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ) :
    IsIso (Functor.Cochain.tensorComparison
      (baseEquivalence O).functor K L) := by
  exact Functor.Cochain.tensorComparison_isIso_of_preservesColimits _ K L

/-- The totalization of the actual top-open tensorator. The inverse is the unique inverse of
the specified comparison, rather than a choice of a tensor model. -/
def ordinaryTensorIso (K L : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ) :
    (generateComplex O).obj K ⊗ (generateComplex O).obj L ≅
      (generateComplex O).obj (K ⊗ L) := by
  letI := tensorComparison_isIso O K L
  exact asIso (Functor.Cochain.tensorComparison
    (baseEquivalence O).functor K L)

/-- On each direct-sum summand the comparison is the given base-category tensorator.
This pins down the ordinary sheaf tensor used by the bridge. -/
theorem ordinaryTensorIso_hom_summand
    (K L : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ)
    (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj ((generateComplex O).obj K)
        ((generateComplex O).obj L) p q n h ≫ (ordinaryTensorIso O K L).hom.f n =
      Functor.LaxMonoidal.μ (baseEquivalence O).functor (K.X p) (L.X q) ≫
        (baseEquivalence O).functor.map
          (HomologicalComplex.ιTensorObj K L p q n h) := by
  exact Functor.Cochain.ι_tensorComparison _ K L p q n h

/-- Naturality of the inverse of the specified totalized tensorator. -/
theorem ordinaryTensorIso_inv_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (ordinaryTensorIso O K L).inv ≫
        ((generateComplex O).map f ⊗ₘ (generateComplex O).map g) =
      (generateComplex O).map (f ⊗ₘ g) ≫ (ordinaryTensorIso O K' L').inv := by
  have h :
      ((generateComplex O).map f ⊗ₘ (generateComplex O).map g) ≫
          (ordinaryTensorIso O K' L').hom =
        (ordinaryTensorIso O K L).hom ≫ (generateComplex O).map (f ⊗ₘ g) :=
    Functor.Cochain.tensorComparison_naturality (baseEquivalence O).functor f g
  have hh := congrArg
    (fun t ↦ (ordinaryTensorIso O K L).inv ≫ t ≫ (ordinaryTensorIso O K' L').inv) h
  with_unfolding_all
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
      using hh

variable [HasDerivedCategory.{d₁} (ModuleCat.{u} (TopRing O))]
variable [HasDerivedCategory.{d₂} (Layers O)]

/-- The derived equivalence unit agrees with the termwise unit under the specified
localization comparisons. This is the representative calculation used by the counit bridge. -/
theorem derivedUnit_on_representatives
    (K : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).unitIso.hom.app
        (DerivedCategory.Q.obj K) ≫
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.map
        ((baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app K) ≫
      (baseEquivalence O).inverse.mapDerivedCategoryFactors.hom.app
        ((generateComplex O).obj K) =
    DerivedCategory.Q.map
      (((baseEquivalence O).mapHomologicalComplex
        (ComplexShape.up ℤ)).unitIso.hom.app K) := by
  simp only [derivedEquivalence, Equivalence.mapDerivedCategory,
    Equivalence.MapDerivedCategory.unitIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, ExactFunctor.MapDerivedCategory.mapIso.hom_app]
  rw [ExactFunctor.MapDerivedCategory.idFunctorIso_inv_app_Q,
    ExactFunctor.MapDerivedCategory.map_app_Q,
    ExactFunctor.MapDerivedCategory.compFunctorIso_hom_app_Q]
  with_unfolding_all
    simp [ExactFunctor.MapDerivedCategory.compFactors,
      ExactFunctor.MapDerivedCategory.idFactors, Category.assoc,
      Equivalence.mapHomologicalComplex, baseEquivalence, generateComplex,
      Equivalence.MapDerivedCategory.inverse, Equivalence.MapDerivedCategory.forwardExact,
      Equivalence.MapDerivedCategory.inverseExact, ← Functor.map_comp]
  rw (config := { transparency := .all })
    [← (ExactFunctor.of (baseEquivalence O).inverse).mapDerivedCategory.map_comp_assoc]
  simp only [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]
  have hcomp :
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl ((baseEquivalence O).functor ⋙ (baseEquivalence O).inverse))
        (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := by
    ext n
    rfl
  rw (config := { transparency := .all }) [hcomp]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Iso.inv_hom_id_app_assoc]
  rw (config := { transparency := .all })
    [Category.id_comp, Category.comp_id, ← DerivedCategory.Q.map_comp]
  rfl


/-- The native localization comparison from the transported cell value on arbitrary sheaf
representatives to the image of the module replacement tensor. -/
def cellValueIso (G H : CochainComplex (Layers O) ℤ) :
    (transportedCellTensor O).obj (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≅
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj
        (DerivedCategory.Q.obj
          (ModuleCat.CellReplacement.replacement ((topComplex O).obj G) ⊗
            ModuleCat.CellReplacement.replacement ((topComplex O).obj H))) :=
  (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.mapIso
    ((ModuleCat.DerivedTensorCellModel.derived (TopRing O)).mapIso
      (((baseEquivalence O).inverse.mapDerivedCategoryFactors.app G).prod
        ((baseEquivalence O).inverse.mapDerivedCategoryFactors.app H)) ≪≫
      (ModuleCat.DerivedTensorCellModel.fac (TopRing O)).app
        ((topComplex O).obj G, (topComplex O).obj H))

/-- Concrete comparison with the actual ordinary sheaf tensor of cell replacements.
All three factors are specified: cell localization, generation on derived representatives,
and the totalized sheaf tensorator. -/
def ordinaryReplacementTensorIso (G H : CochainComplex (Layers O) ℤ) :
    (transportedCellTensor O).obj (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≅
      DerivedCategory.Q.obj ((ordinaryReplacementTensor O).obj (G, H)) :=
  cellValueIso O G H ≪≫
    (baseEquivalence O).functor.mapDerivedCategoryFactors.app
      (ModuleCat.CellReplacement.replacement ((topComplex O).obj G) ⊗
        ModuleCat.CellReplacement.replacement ((topComplex O).obj H)) ≪≫
    DerivedCategory.Q.mapIso
      (ordinaryTensorIso O
        (ModuleCat.CellReplacement.replacement ((topComplex O).obj G))
        (ModuleCat.CellReplacement.replacement ((topComplex O).obj H))).symm

/-- The existing transported bifunctor computes the ordinary tensor of these actual sheaf
replacements. The extra factor is the already specified canonical-to-cell comparison. -/
def transportedTensorOrdinaryIso (G H : CochainComplex (Layers O) ℤ) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≅
      DerivedCategory.Q.obj ((ordinaryReplacementTensor O).obj (G, H)) :=
  (transportedCellTensorIso O).app (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≪≫
    ordinaryReplacementTensorIso O G H

/-- The resulting structure map to the actual ordinary tensor of the original sheaf complexes. -/
def ordinaryTensorCounit (G H : CochainComplex (Layers O) ℤ) :
    (transportedCellTensor O).obj (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ⟶
      DerivedCategory.Q.obj (G ⊗ H) :=
  (ordinaryReplacementTensorIso O G H).hom ≫ DerivedCategory.Q.map (tensorAugmentation O G H)

/-- The same structure map expressed using the module cell counit and the termwise sheaf
counit. It is defined independently of `ordinaryReplacementTensorIso`. -/
def transportedAugmentationCounit (G H : CochainComplex (Layers O) ℤ) :
    (transportedCellTensor O).obj (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ⟶
      DerivedCategory.Q.obj (G ⊗ H) :=
  (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
    ((ModuleCat.DerivedTensorCellModel.derived (TopRing O)).map
      (Prod.mkHom
        ((baseEquivalence O).inverse.mapDerivedCategoryFactors.hom.app G)
        ((baseEquivalence O).inverse.mapDerivedCategoryFactors.hom.app H)) ≫
      (ModuleCat.DerivedTensorCellModel.cochainCounit (TopRing O)).app
        ((topComplex O).obj G, (topComplex O).obj H)) ≫
    (baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app
      ((topComplex O).obj G ⊗ (topComplex O).obj H) ≫
    DerivedCategory.Q.map
      ((ordinaryTensorIso O ((topComplex O).obj G) ((topComplex O).obj H)).inv ≫
        ((((baseEquivalence O).mapHomologicalComplex
          (ComplexShape.up ℤ)).counitIso.app G).hom ⊗ₘ
          (((baseEquivalence O).mapHomologicalComplex
            (ComplexShape.up ℤ)).counitIso.app H).hom))

/-- The comparison preserves the derived structure map: the ordinary totalized augmentation
agrees with the transported module cell augmentation. This is an equality of the two explicitly
constructed morphisms, not an assumed identification with an arbitrary derived model. -/
def AugmentationCompatible : Prop :=
  ∀ G H : CochainComplex (Layers O) ℤ,
    (ordinaryReplacementTensorIso O G H).hom ≫
        DerivedCategory.Q.map (tensorAugmentation O G H) = transportedAugmentationCounit O G H

/-- Compatibility of the specified structure maps for all unbounded representatives. -/
theorem augmentationCompatible : AugmentationCompatible O := by
  intro G H
  let K := (topComplex O).obj G
  let L := (topComplex O).obj H
  let P := ModuleCat.CellReplacement.replacement K
  let S := ModuleCat.CellReplacement.replacement L
  let εK := ModuleCat.CellReplacement.augmentation K
  let εL := ModuleCat.CellReplacement.augmentation L
  let cG := (((baseEquivalence O).mapHomologicalComplex
    (ComplexShape.up ℤ)).counitIso.app G).hom
  let cH := (((baseEquivalence O).mapHomologicalComplex
    (ComplexShape.up ℤ)).counitIso.app H).hom
  have htensor :
      (ordinaryTensorIso O P S).inv ≫
          (((generateComplex O).map εK ≫ cG) ⊗ₘ
            ((generateComplex O).map εL ≫ cH)) =
        (generateComplex O).map (εK ⊗ₘ εL) ≫
          ((ordinaryTensorIso O K L).inv ≫ (cG ⊗ₘ cH)) := by
    rw [← tensorHom_comp_tensorHom, ← Category.assoc,
      ordinaryTensorIso_inv_naturality, Category.assoc]
  have hρ := (baseEquivalence O).functor.mapDerivedCategoryFactors.hom.naturality_assoc
    (εK ⊗ₘ εL)
    (DerivedCategory.Q.map ((ordinaryTensorIso O K L).inv ≫ (cG ⊗ₘ cH)))
  dsimp only [Functor.comp_map] at hρ
  simp only [ordinaryReplacementTensorIso, cellValueIso, transportedAugmentationCounit,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    ModuleCat.DerivedTensorCellModel.cochainCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.comp_map, Category.assoc]
  change _ ≫ _ ≫ DerivedCategory.Q.map (ordinaryTensorIso O P S).inv ≫
      DerivedCategory.Q.map (((generateComplex O).map εK ≫ cG) ⊗ₘ
        ((generateComplex O).map εL ≫ cH)) = _
  rw [← DerivedCategory.Q.map_comp, htensor, DerivedCategory.Q.map_comp]
  simp only [Functor.map_comp, Category.assoc] at hρ ⊢
  rw [← hρ]
  with_unfolding_all rfl


/-- The bridge from the original transported interface has the same specified augmentation. -/
theorem transportedTensorOrdinaryIso_augmentation (G H : CochainComplex (Layers O) ℤ) :
    (transportedTensorOrdinaryIso O G H).hom ≫
        DerivedCategory.Q.map (tensorAugmentation O G H) =
      (transportedCellTensorIso O).hom.app (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≫
        transportedAugmentationCounit O G H := by
  change ((_ ≫ (ordinaryReplacementTensorIso O G H).hom) ≫ _) = _
  rw [Category.assoc, augmentationCompatible O G H]
  rfl

/-- Compatibility with the original transported counit on generated representatives.
The source changes representatives using the exact-derived comparison in each input; the target
changes representatives using that comparison and the inverse of the actual total tensorator. -/
def TransportedCounitCompatible : Prop :=
  ∀ K L : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ,
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom
          ((baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app K)
          ((baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app L)) ≫
      (transportedTensorOrdinaryIso O
        ((generateComplex O).obj K) ((generateComplex O).obj L)).hom ≫
      DerivedCategory.Q.map (tensorAugmentation O
        ((generateComplex O).obj K) ((generateComplex O).obj L)) =
    transportedDerivedTensor_counit (TopCat.Sheaf.ringSheafOfComm O) K L ≫
      (baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app (K ⊗ L) ≫
      DerivedCategory.Q.map (ordinaryTensorIso O K L).inv

/-- The bridge preserves the structure map of the pre-existing transported interface. -/
theorem transportedCounitCompatible : TransportedCounitCompatible O := by
  intro K L
  let E := derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)
  let Q := DerivedCategory.Q (C := Layers O)
  let Q₀ := DerivedCategory.Q (C := ModuleCat.{u} (TopRing O))
  let D := ModuleCat.DerivedTensorCellModel.derived (TopRing O)
  let ρ := (baseEquivalence O).functor.mapDerivedCategoryFactors.hom
  let σ := (baseEquivalence O).inverse.mapDerivedCategoryFactors.hom
  let η := ((baseEquivalence O).mapHomologicalComplex (ComplexShape.up ℤ)).unitIso.hom
  let c := ((baseEquivalence O).mapHomologicalComplex (ComplexShape.up ℤ)).counitIso.hom
  let i := Prod.mkHom (ρ.app K) (ρ.app L)
  let u := Prod.mkHom (E.unitIso.inv.app (Q₀.obj K)) (E.unitIso.inv.app (Q₀.obj L))
  have hη (A : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ) :
      E.inverse.map (ρ.app A) ≫ σ.app ((generateComplex O).obj A) =
        E.unitIso.inv.app (Q₀.obj A) ≫ Q₀.map (η.app A) := by
    apply (cancel_epi (E.unitIso.hom.app (Q₀.obj A))).mp
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using
      derivedUnit_on_representatives O A
  have hin :
      Prod.mkHom (E.inverse.map (ρ.app K)) (E.inverse.map (ρ.app L)) ≫
        Prod.mkHom (σ.app ((generateComplex O).obj K))
          (σ.app ((generateComplex O).obj L)) =
      u ≫ Prod.mkHom (Q₀.map (η.app K)) (Q₀.map (η.app L)) :=
    Prod.ext (hη K) (hη L)
  have htriangle (A : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ) :
      (generateComplex O).map (η.app A) ≫ c.app ((generateComplex O).obj A) =
        𝟙 ((generateComplex O).obj A) := by
    exact ((baseEquivalence O).mapHomologicalComplex
      (ComplexShape.up ℤ)).functor_unitIso_comp A
  have htail :
      (generateComplex O).map (η.app K ⊗ₘ η.app L) ≫
          ((ordinaryTensorIso O ((topComplex O).obj ((generateComplex O).obj K))
            ((topComplex O).obj ((generateComplex O).obj L))).inv ≫
              (c.app ((generateComplex O).obj K) ⊗ₘ
                c.app ((generateComplex O).obj L))) = (ordinaryTensorIso O K L).inv := by
    rw (config := { transparency := .all })
      [← Category.assoc, ← ordinaryTensorIso_inv_naturality, Category.assoc,
        tensorHom_comp_tensorHom]
    rw (config := { transparency := .all })
      [htriangle K, htriangle L, id_tensorHom_id, Category.comp_id]
    rfl
  have hn := (ModuleCat.DerivedTensorCellModel.cochainCounit (TopRing O)).naturality
    (Prod.mkHom (η.app K) (η.app L))
  change D.map (Prod.mkHom (Q₀.map (η.app K)) (Q₀.map (η.app L))) ≫ _ =
    (ModuleCat.DerivedTensorCellModel.cochainCounit (TopRing O)).app (K, L) ≫
      Q₀.map (η.app K ⊗ₘ η.app L) at hn
  have hρ := ρ.naturality_assoc (η.app K ⊗ₘ η.app L)
    (Q.map ((ordinaryTensorIso O
      ((topComplex O).obj ((generateComplex O).obj K))
      ((topComplex O).obj ((generateComplex O).obj L))).inv ≫
        (c.app ((generateComplex O).obj K) ⊗ₘ c.app ((generateComplex O).obj L))))
  dsimp only [Functor.comp_map] at hρ
  have hcore :
      (transportedCellTensor O).map i ≫
          transportedAugmentationCounit O ((generateComplex O).obj K)
            ((generateComplex O).obj L) =
      E.functor.map (D.map u ≫
        (ModuleCat.DerivedTensorCellModel.cochainCounit (TopRing O)).app (K, L)) ≫
        ρ.app (K ⊗ L) ≫ Q.map (ordinaryTensorIso O K L).inv := by
    change E.functor.map (D.map (Prod.mkHom
        (E.inverse.map (ρ.app K)) (E.inverse.map (ρ.app L)))) ≫
      E.functor.map (D.map (Prod.mkHom (σ.app ((generateComplex O).obj K))
        (σ.app ((generateComplex O).obj L))) ≫ _) ≫ _ ≫ _ = _
    rw (config := { transparency := .all })
      [← E.functor.map_comp_assoc, ← D.map_comp_assoc, hin, D.map_comp,
        Category.assoc, hn]
    simp only [Functor.map_comp, Category.assoc] at hρ ⊢
    rw (config := { transparency := .all }) [hρ, ← Q.map_comp, ← Q.map_comp, htail]
    rfl
  change (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map i ≫
    (transportedTensorOrdinaryIso O ((generateComplex O).obj K)
      ((generateComplex O).obj L)).hom ≫ _ = _
  rw (config := { transparency := .all }) [transportedTensorOrdinaryIso_augmentation,
    (transportedCellTensorIso O).hom.naturality_assoc i, hcore,
    ← transportedCellCalculationCounit_eq O K L]
  simp only [transportedCellCalculationCounit, transportedCellCalculationIso,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    DerivedCategory.DerivedTensor.Presentation.transportedModelInputIso,
    ModuleCat.DerivedTensorCellModel.cochainCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.map_comp, Category.assoc,
    Iso.prod, Iso.symm_hom, Iso.app_inv, E, D, Q, Q₀, ρ, u]
  with_unfolding_all rfl


/-- Both-variable naturality of the concrete representative-level bridge. -/
theorem ordinaryReplacementTensorIso_naturality
    {G G' H H' : CochainComplex (Layers O) ℤ} (f : G ⟶ G') (g : H ⟶ H') :
    (transportedCellTensor O).map (Prod.mkHom (DerivedCategory.Q.map f) (DerivedCategory.Q.map g)) ≫
        (ordinaryReplacementTensorIso O G' H').hom =
      (ordinaryReplacementTensorIso O G H).hom ≫
        DerivedCategory.Q.map ((ordinaryReplacementTensor O).map (Prod.mkHom f g)) := by
  let E := derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)
  let Q := DerivedCategory.Q (C := Layers O)
  let T := topComplex O ⋙ ModuleCat.CellReplacement.functor (TopRing O)
  let a : Q.prod Q ⋙ E.inverse.prod E.inverse ≅
      (topComplex O ⋙ DerivedCategory.Q).prod (topComplex O ⋙ DerivedCategory.Q) :=
    NatIso.prod (baseEquivalence O).inverse.mapDerivedCategoryFactors
      (baseEquivalence O).inverse.mapDerivedCategoryFactors
  let μ : (generateComplex O).prod (generateComplex O) ⋙
      MonoidalCategory.tensor (CochainComplex (Layers O) ℤ) ≅
      MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} (TopRing O)) ℤ) ⋙
        generateComplex O :=
    NatIso.ofComponents (fun p ↦ ordinaryTensorIso O p.1 p.2)
      (fun f ↦ Functor.Cochain.tensorComparison_natural (baseEquivalence O).functor f.1 f.2)
  let τ : Q.prod Q ⋙ transportedCellTensor O ≅ ordinaryReplacementTensor O ⋙ Q :=
    Functor.isoWhiskerRight a (ModuleCat.DerivedTensorCellModel.derived (TopRing O) ⋙
      E.functor) ≪≫
    Functor.isoWhiskerLeft ((topComplex O).prod (topComplex O))
      (Functor.isoWhiskerRight (ModuleCat.DerivedTensorCellModel.fac (TopRing O)) E.functor) ≪≫
    Functor.isoWhiskerLeft (T.prod T ⋙
      MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} (TopRing O)) ℤ))
      (baseEquivalence O).functor.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerLeft (T.prod T) (Functor.isoWhiskerRight μ.symm Q)
  with_unfolding_all
    simpa [τ, a, μ, E, Q, T, ordinaryReplacementTensorIso, cellValueIso,
      NatTrans.prod, CategoryTheory.Functor.prod, CategoryTheory.Functor.comp,
      MonoidalCategory.tensor,
      ModuleCat.CellReplacement.functor, Functor.map_comp, Category.assoc] using
        τ.hom.naturality (Prod.mkHom f g)


/-- The augmentation as a natural transformation, with the specified termwise counit. -/
def augmentationNatTrans : replacementFunctor O ⟶ 𝟭 _ :=
  Functor.whiskerRight
      (Functor.whiskerLeft (topComplex O)
        (ModuleCat.CellReplacement.augmentationNatTrans (TopRing O))) (generateComplex O) ≫
    ((baseEquivalence O).mapHomologicalComplex (ComplexShape.up ℤ)).counitIso.hom

/-- The two-variable replacement comparison, using the actual ordinary tensor totalization. -/
def ordinaryReplacementTensorNatIso :
    (DerivedCategory.Q (C := Layers O)).prod DerivedCategory.Q ⋙ transportedCellTensor O ≅
      (replacementFunctor O).prod (replacementFunctor O) ⋙
        tensor (CochainComplex (Layers O) ℤ) ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun A ↦ ordinaryReplacementTensorIso O A.1 A.2)
    (fun f ↦ ordinaryReplacementTensorIso_naturality O f.1 f.2)

/-- On replacement objects, tensoring the augmentations is a quasi-isomorphism.
Both factors are K-flat; no boundedness hypothesis is used. -/
theorem tensorAugmentation_replacement_quasiIso (G H : CochainComplex (Layers O) ℤ) :
    QuasiIso (tensorAugmentation O (replacement O G) (replacement O H)) := by
  letI := augmentation_quasiIso O (replacement O G)
  letI := augmentation_quasiIso O (replacement O H)
  haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_left
    (replacement_isKFlat O (replacement O H)) (augmentation O (replacement O G))
  haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_fixedLeft
    (replacement_isKFlat O G) (augmentation O (replacement O H))
  have h : tensorAugmentation O (replacement O G) (replacement O H) =
      (augmentation O (replacement O G) ⊗ₘ 𝟙 (replacement O (replacement O H))) ≫
        (𝟙 (replacement O G) ⊗ₘ augmentation O (replacement O H)) := by
    rw [tensorAugmentation, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [h]
  infer_instance

/-- The actual sheaf tensor source has the displayed transported cell model as a left derived
model. Its functor and counit are constructed from the replacement, not selected from existence. -/
def ordinaryTensorModel :
    Functor.LeftDerived.Model
      (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := Layers O))
      (DerivedCategory.DerivedTensor.Bifunctor.localization (C := Layers O))
      (DerivedCategory.DerivedTensor.Bifunctor.qis (C := Layers O)) :=
  DerivedCategory.DerivedTensor.Bifunctor.replacementModel
    ((replacementFunctor O).prod (replacementFunctor O))
    ((augmentationNatTrans O).prod (augmentationNatTrans O))
    (fun A ↦ ⟨augmentation_quasiIso O A.1, augmentation_quasiIso O A.2⟩)
    (transportedCellTensor O) (ordinaryReplacementTensorNatIso O)
    (fun A ↦ (Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso (Layers O) (ComplexShape.up ℤ))
      (tensorAugmentation O (replacement O A.1) (replacement O A.2))
      (tensorAugmentation_replacement_quasiIso O A.1 A.2)).isIso_hom)

/-- Existence is a consequence of the explicit augmented model of the actual source. -/
theorem layerHasDerivedTensor :
    DerivedCategory.DerivedTensor.Bifunctor.Has (C := Layers O) := by
  letI := (ordinaryTensorModel O).isLeftDerived
  exact Functor.HasLeftDerivedFunctor.mk' (LF := (ordinaryTensorModel O).functor)
    (α := (ordinaryTensorModel O).counit)

local instance layerHasDerivedTensorInstance :
    DerivedCategory.DerivedTensor.Bifunctor.Has (C := Layers O) := layerHasDerivedTensor O

/-- The model structure map is the ordinary tensor augmentation on all representatives. -/
theorem ordinaryTensorModel_counit (G H : CochainComplex (Layers O) ℤ) :
    (transportedCellTensor O).map
        ((DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
          (C := Layers O)).inv.app (G, H)) ≫
      (ordinaryTensorModel O).counit.app
        ((HomotopyCategory.quotient (Layers O) (ComplexShape.up ℤ)).obj G,
          (HomotopyCategory.quotient (Layers O) (ComplexShape.up ℤ)).obj H) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso G H).hom =
    ordinaryTensorCounit O G H :=
  DerivedCategory.DerivedTensor.Bifunctor.replacementModel_counit_app _ _ _ _ _ _ G H

/-- The canonical owner's counit pulled back to complexes, with the ordinary tensor target. -/
def canonicalComplexCounit :
    (DerivedCategory.Q (C := Layers O)).prod DerivedCategory.Q ⋙
        DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O) ⟶
      tensor (CochainComplex (Layers O) ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerRight
      (DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso (C := Layers O)).inv
      (DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O)) ≫
    Functor.whiskerLeft
      (DerivedCategory.DerivedTensor.Bifunctor.complexQuotient (C := Layers O))
      (DerivedCategory.DerivedTensor.Bifunctor.counit (C := Layers O)) ≫
    (DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso (C := Layers O)).hom

/-- On complexes this is the canonical counit with inputs presented by `Q`. -/
@[simp]
theorem canonicalComplexCounit_app (G H : CochainComplex (Layers O) ℤ) :
    (canonicalComplexCounit O).app (G, H) =
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ G H := by
  simp only [canonicalComplexCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso_app]
  rfl

/-- The forward map from the canonical owner to the cell model is explicit: invert the two
specified localized augmentations, apply the canonical counit at the replacements, and reverse
the ordinary replacement comparison. Localization descends this formula to all derived objects. -/
def canonicalToCell :
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O) ⟶ transportedCellTensor O :=
  Functor.LeftDerived.Deformation.extensionLift
    ((DerivedCategory.Q (C := Layers O)).prod DerivedCategory.Q)
    ((HomologicalComplex.quasiIso (Layers O) (ComplexShape.up ℤ)).prod
      (HomologicalComplex.quasiIso (Layers O) (ComplexShape.up ℤ)))
    ((replacementFunctor O).prod (replacementFunctor O))
    ((augmentationNatTrans O).prod (augmentationNatTrans O))
    (fun A ↦ ⟨augmentation_quasiIso O A.1, augmentation_quasiIso O A.2⟩)
    (tensor (CochainComplex (Layers O) ℤ) ⋙ DerivedCategory.Q)
    (transportedCellTensor O) (ordinaryReplacementTensorNatIso O)
    (DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O))
    (canonicalComplexCounit O)

/-- The canonical counit is preserved by the explicitly constructed comparison. -/
theorem canonicalToCell_counit (G H : CochainComplex (Layers O) ℤ) :
    (canonicalToCell O).app (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≫
        ordinaryTensorCounit O G H =
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ G H := by
  have h := NatTrans.congr_app
    (Functor.LeftDerived.Deformation.extensionLift_fac
      ((DerivedCategory.Q (C := Layers O)).prod DerivedCategory.Q)
      ((HomologicalComplex.quasiIso (Layers O) (ComplexShape.up ℤ)).prod
        (HomologicalComplex.quasiIso (Layers O) (ComplexShape.up ℤ)))
      ((replacementFunctor O).prod (replacementFunctor O))
      ((augmentationNatTrans O).prod (augmentationNatTrans O))
      (fun A ↦ ⟨augmentation_quasiIso O A.1, augmentation_quasiIso O A.2⟩)
      (tensor (CochainComplex (Layers O) ℤ) ⋙ DerivedCategory.Q)
      (transportedCellTensor O) (ordinaryReplacementTensorNatIso O)
      (DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O))
      (canonicalComplexCounit O)) (G, H)
  change (canonicalToCell O).app (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≫
    ((ordinaryReplacementTensorIso O G H).hom ≫
      DerivedCategory.Q.map (tensorAugmentation O G H) ≫ 𝟙 _) =
    (canonicalComplexCounit O).app (G, H) at h
  simpa only [ordinaryTensorCounit, Category.assoc, Category.comp_id,
    canonicalComplexCounit_app] using h


/-- The specified augmentation-based comparison is invertible by the universal property of
the actual tensor source. This proves invertibility of a fixed map, without selecting a model. -/
theorem canonicalToCell_isIso : IsIso (canonicalToCell O) := by
  let M := ordinaryTensorModel O
  let C := DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O)
  let ε := DerivedCategory.DerivedTensor.Bifunctor.counit (C := Layers O)
  let W := DerivedCategory.DerivedTensor.Bifunctor.qis (C := Layers O)
  letI := M.isLeftDerived
  have hfac : Functor.whiskerLeft
      (DerivedCategory.DerivedTensor.Bifunctor.localization (C := Layers O))
      (canonicalToCell O) ≫ M.counit = ε := by
    apply Localization.natTrans_ext
      (DerivedCategory.DerivedTensor.Bifunctor.complexQuotient (C := Layers O))
      ((HomologicalComplex.homotopyEquivalences (Layers O) (ComplexShape.up ℤ)).prod
        (HomologicalComplex.homotopyEquivalences (Layers O) (ComplexShape.up ℤ)))
    intro A
    let e := (DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
      (C := Layers O)).app A
    let j := DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso A.1 A.2
    change (canonicalToCell O).app _ ≫ M.counit.app _ = ε.app _
    apply (cancel_mono j.hom).mp
    apply (cancel_epi (C.map e.inv)).mp
    calc
      _ = (canonicalToCell O).app (DerivedCategory.Q.obj A.1, DerivedCategory.Q.obj A.2) ≫
          (transportedCellTensor O).map e.inv ≫ M.counit.app _ ≫ j.hom := by
        have hn := (canonicalToCell O).naturality_assoc e.inv
          (M.counit.app
            (DerivedCategory.DerivedTensor.Bifunctor.complexQuotient.obj A) ≫ j.hom)
        dsimp only [C, Functor.prod, Functor.comp] at hn ⊢
        simpa only [Category.assoc] using hn
      _ = (canonicalToCell O).app (DerivedCategory.Q.obj A.1, DerivedCategory.Q.obj A.2) ≫
          ordinaryTensorCounit O A.1 A.2 := by
        exact congrArg (fun f ↦ (canonicalToCell O).app
          (DerivedCategory.Q.obj A.1, DerivedCategory.Q.obj A.2) ≫ f)
          (ordinaryTensorModel_counit O A.1 A.2)
      _ = _ := canonicalToCell_counit O A.1 A.2
  have hc : canonicalToCell O = M.functor.leftDerivedLift M.counit W C ε := by
    apply Functor.leftDerived_ext M.functor M.counit W
    rw [hfac, Functor.leftDerived_fac]
  rw [hc]
  exact (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    M.functor M.counit W C ε).mp inferInstance

/-- The specified comparison between the cell model and the actual canonical sheaf bifunctor. -/
def cellCanonicalNatIso : transportedCellTensor O ≅
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O) := by
  letI := canonicalToCell_isIso O
  exact (asIso (canonicalToCell O)).symm

/-- Comparison of the transported module canonical tensor with the actual sheaf canonical
owner, on arbitrary unbounded derived objects. -/
def transportedCanonicalNatIso :
    transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O) ≅
      DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O) :=
  transportedCellTensorIso O ≪≫ cellCanonicalNatIso O

/-- Both-variable naturality on arbitrary derived morphisms. -/
theorem transportedCanonicalNatIso_naturality
    {G G' H H' : DerivedCategory (Layers O)} (f : G ⟶ G') (g : H ⟶ H') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map (Prod.mkHom f g) ≫
        (transportedCanonicalNatIso O).hom.app (G', H') =
      (transportedCanonicalNatIso O).hom.app (G, H) ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map (Prod.mkHom f g) :=
  (transportedCanonicalNatIso O).hom.naturality (Prod.mkHom f g)

/-- Public counit compatibility with the actual ordinary sheaf tensor source. -/
theorem transportedCanonicalNatIso_counit (G H : CochainComplex (Layers O) ℤ) :
    (transportedCanonicalNatIso O).hom.app (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H) ≫
        DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ G H =
      (transportedTensorOrdinaryIso O G H).hom ≫
        DerivedCategory.Q.map (tensorAugmentation O G H) := by
  rw [← canonicalToCell_counit O G H]
  change (_ ≫ (cellCanonicalNatIso O).hom.app _) ≫
    ((canonicalToCell O).app _ ≫ _) = _
  have h := (cellCanonicalNatIso O).hom_inv_id_app
    (DerivedCategory.Q.obj G, DerivedCategory.Q.obj H)
  change (cellCanonicalNatIso O).hom.app _ ≫ (canonicalToCell O).app _ = 𝟙 _ at h
  simp only [Category.assoc, ← Category.assoc ((cellCanonicalNatIso O).hom.app _),
    h, Category.id_comp]
  simp only [ordinaryTensorCounit, transportedTensorOrdinaryIso, Iso.trans_hom,
    Iso.app_hom, Category.assoc]

/-- The requested comparison on two arbitrary unbounded module-derived objects. -/
def derivedTensorNatIso :
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (TopRing O)) ⋙
        (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor ≅
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.prod
          (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor ⋙
        DerivedCategory.DerivedTensor.Bifunctor.functor (C := Layers O) :=
  let E := derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)
  let a : E.functor.prod E.functor ⋙ E.inverse.prod E.inverse ≅ 𝟭 _ :=
    NatIso.prod E.unitIso.symm E.unitIso.symm
  (Functor.isoWhiskerRight a
    (DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (TopRing O)) ⋙
      E.functor)).symm ≪≫
    Functor.isoWhiskerLeft (E.functor.prod E.functor) (transportedCanonicalNatIso O)

/-- Counit compatibility of the final comparison on arbitrary module complexes, after
identifying the two inputs and the ordinary output with their generated sheaf representatives. -/
theorem derivedTensorNatIso_counit
    (K L : CochainComplex (ModuleCat.{u} (TopRing O)) ℤ) :
    (derivedTensorNatIso O).hom.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
      DerivedCategory.DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom
          ((baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app K)
          ((baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app L)) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
        ((generateComplex O).obj K) ((generateComplex O).obj L) =
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
        (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L) ≫
      (baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app (K ⊗ L) ≫
      DerivedCategory.Q.map (ordinaryTensorIso O K L).inv := by
  let E := derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)
  let T := transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)
  let i := DerivedCategory.DerivedTensor.Presentation.transportedModelInputIso E
    (DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (TopRing O)))
    (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
  let a := Prod.mkHom
    ((baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app K)
    ((baseEquivalence O).functor.mapDerivedCategoryFactors.hom.app L)
  have hn := (transportedCanonicalNatIso O).hom.naturality_assoc a
    (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
      ((generateComplex O).obj K) ((generateComplex O).obj L))
  have hh := congrArg (fun f ↦ i.inv ≫ f) hn.symm
  have hbridge := congrArg (fun f ↦ i.inv ≫ T.map a ≫ f)
    (transportedCanonicalNatIso_counit O ((generateComplex O).obj K)
      ((generateComplex O).obj L))
  have htrans := congrArg (fun f ↦ i.inv ≫ f) (transportedCounitCompatible O K L)
  change (i.inv ≫ (transportedCanonicalNatIso O).hom.app _) ≫ _ ≫ _ = _
  simp only [Category.assoc] at hh hbridge htrans ⊢
  refine hh.trans (hbridge.trans (htrans.trans ?_))
  change i.inv ≫ (i.hom ≫ E.functor.map
    (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L)) ≫ _ ≫ _ = _
  simp only [← Category.assoc, i.inv_hom_id, Category.id_comp]
  rfl

/-- The objectwise isomorphism has the actual sheaf canonical bifunctor as its target. -/
def derivedTensorIso (K L : DerivedCategory (ModuleCat.{u} (TopRing O))) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj
        (DerivedCategory.DerivedTensor.Bifunctor.obj K L) ≅
      DerivedCategory.DerivedTensor.Bifunctor.obj
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj K)
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj L) :=
  (derivedTensorNatIso O).app (K, L)

/-- Simultaneous naturality of the final comparison, with no representative restriction. -/
theorem derivedTensorIso_naturality
    {K K' L L' : DerivedCategory (ModuleCat.{u} (TopRing O))}
    (f : K ⟶ K') (g : L ⟶ L') :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
        (DerivedCategory.DerivedTensor.Bifunctor.functor.map (Prod.mkHom f g)) ≫
        (derivedTensorIso O K' L').hom =
      (derivedTensorIso O K L).hom ≫
        DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom
            ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map f)
            ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map g)) :=
  (derivedTensorNatIso O).hom.naturality (Prod.mkHom f g)

end SheafOfModules.Indiscrete.DerivedTensorBridge
