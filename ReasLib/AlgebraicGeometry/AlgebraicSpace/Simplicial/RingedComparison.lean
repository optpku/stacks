module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallTopos
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.RingedComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square

/-! # The total fppf–étale square of ringed topoi -/

set_option backward.privateInPublic true

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialObject
open RingedSite RingedSite.ToposHom CategoryTheory.Sheaf.InternalRing
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.Fppf
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

/-- Total étale restriction commutes with forgetting the ring coefficients. -/
def toSliceTotal_forgetIso :
    (toSliceTotal U).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U) ⋙
      sheafCompose (spacesEtaleTotalTopology U) (forget RingCat.{u}) ≅
    sheafCompose (sliceTotalTopology (fppfTopology S) U) (forget RingCat.{u}) ⋙
      (SmallCoefficients.fppfEtaleComparison U).pushforward :=
  eqToIso (Functor.sheafPushforwardContinuous.compSheafCompose (toSliceTotal U)
    (forget RingCat.{u}) (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U))

/-- The total horizontal section comparison is identity on the common global-section ring. -/
private def totalComparisonSection (Y : (SpacesEtale U)ᵒᵖ) :
    (etaleTotalStructureSheaf U).obj.obj Y ⟶
      (((toSliceTotal U).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U)).obj
          (fppfTotalStructureSheaf U)).obj.obj Y :=
  (Functor.sheafPushforwardContinuousObjObjIso (toSliceTotal U)
    (J := spacesEtaleTotalTopology U) RingCat.{u} (fppfTotalStructureSheaf U) Y.unop).inv

/-- The common total section rings have compatible restriction maps. -/
theorem fppfEtaleRingedComparison_structureSheafMap_naturality
    {Y Z : (SpacesEtale U)ᵒᵖ} (f : Y ⟶ Z) :
    (etaleTotalStructureSheaf U).obj.map f ≫ totalComparisonSection U Z =
      totalComparisonSection U Y ≫
        (((toSliceTotal U).sheafPushforwardContinuous RingCat.{u}
          (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U)).obj
            (fppfTotalStructureSheaf U)).obj.map f := sorry

/-- The direct structure map is identity on the common section rings in every degree. -/
def fppfEtaleRingedComparison_structureSheafMap :
    (etaleTotalRingedSite U).structureSheaf ⟶
      ((toSliceTotal U).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U)).obj
          (fppfTotalRingedSite U).structureSheaf :=
  ObjectProperty.homMk
    { app := totalComparisonSection U
      naturality := fun _ _ f ↦ fppfEtaleRingedComparison_structureSheafMap_naturality U f }

/-- The canonical total section comparison preserves internal ring operations. -/
theorem fppfEtaleRingedComparison_isRingCompatible :
    @Direct.IsRingCompatible (fppfTotalRingedSite U) (etaleTotalRingedSite U) _ _
      (SmallCoefficients.fppfEtaleComparison U)
      ((toSliceTotal U).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U))
      (toSliceTotal_forgetIso U) (fppfEtaleRingedComparison_structureSheafMap U) := sorry

/-- The canonical comparison from the total fppf ringed topos to the total étale ringed topos. -/
def fppfEtaleRingedComparison : ToposHom (fppfTotalRingedSite U) (etaleTotalRingedSite U) :=
  @ofDirectImage (fppfTotalRingedSite U) (etaleTotalRingedSite U) _ _
    (SmallCoefficients.fppfEtaleComparison U)
    ((toSliceTotal U).sheafPushforwardContinuous RingCat.{u}
      (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U))
    (toSliceTotal_forgetIso U) (fppfEtaleRingedComparison_structureSheafMap U)
    (fppfEtaleRingedComparison_isRingCompatible U)

/-- The underlying total comparison is the small-coefficient geometric morphism. -/
theorem fppfEtaleRingedComparison_toTopos :
    (fppfEtaleRingedComparison U).toTopos = SmallCoefficients.fppfEtaleComparison U := rfl

/-- The direct image of the total comparison is restriction along the total inclusion. -/
theorem fppfEtaleRingedComparison_pushforward :
    (fppfEtaleRingedComparison U).toTopos.pushforward =
      (toSliceTotal U).sheafPushforwardContinuous (Type u)
        (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U) := rfl

/-- Compatibility of a direct-image map of underlying structure sheaves with their internal rings. -/
private abbrev UnderlyingRingCompatible
    (A B : RingedSite.{u+1,u+1,u})
    [A.siteTopology.HasSheafCompose (forget RingCat.{u})]
    [B.siteTopology.HasSheafCompose (forget RingCat.{u})]
    (f : MorphismOfTopoiIn.{u+1,u+1,u+1,u+1,u} B.siteTopology A.siteTopology)
    (α : RingedSite.Hom.underlyingStructureSheaf B ⟶
      f.pushforward.obj (RingedSite.Hom.underlyingStructureSheaf A)) : Prop :=
  @IsRingHom (Sheaf B.siteTopology (Type u)) _ _
    (RingObjects.carrier B.siteTopology (toInternal.obj B.structureSheaf))
    (RingObjects.carrier B.siteTopology (f.internalRingDirectImage.obj (toInternal.obj A.structureSheaf)))
    (RingObjects.ringObj B.siteTopology (toInternal.obj B.structureSheaf)).toAddGrpObj.toAddMonObj
    (RingObjects.ringObj B.siteTopology
      (f.internalRingDirectImage.obj (toInternal.obj A.structureSheaf))).toAddGrpObj.toAddMonObj
    (RingObjects.ringObj B.siteTopology (toInternal.obj B.structureSheaf)).toMonObj
    (RingObjects.ringObj B.siteTopology
      (f.internalRingDirectImage.obj (toInternal.obj A.structureSheaf))).toMonObj α

/-- Taking the internal-ring adjoint of a compatible direct structure map gives a ringed-topos map. -/
private def ringedOfUnderlying
    (A B : RingedSite.{u+1,u+1,u})
    [A.siteTopology.HasSheafCompose (forget RingCat.{u})]
    [B.siteTopology.HasSheafCompose (forget RingCat.{u})]
    (f : MorphismOfTopoiIn.{u+1,u+1,u+1,u+1,u} B.siteTopology A.siteTopology)
    (α : RingedSite.Hom.underlyingStructureSheaf B ⟶
      f.pushforward.obj (RingedSite.Hom.underlyingStructureSheaf A))
    (h : UnderlyingRingCompatible A B f α) : ToposHom A B where
  toTopos := f
  structureMap := fromInternal.map ((f.internalRingAdjunction.homEquiv _ _).symm
    (@RingObjCat.Hom.mk (Sheaf B.siteTopology (Type u)) _ _ (sheafBraidedCategory B.siteTopology)
      (toInternal.obj B.structureSheaf)
      (f.internalRingDirectImage.obj (toInternal.obj A.structureSheaf)) α h)) ≫
    toFromIso.hom.app A.structureSheaf

variable {X : AlgebraicSpace S} (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

/-- Projection of the degree-zero cartesian object to its object over the augmentation target. -/
private def augmentationPullbackFst (V : Over X) :
    pullback V.hom (a.app (op ⦋0⦌)) ⟶ V.left := pullback.fst _ _

/-- The degree-zero stage of augmentation direct image of the underlying fppf structure sheaf. -/
private def fppfStructureZero :=
  ((SmallCoefficients.fppfAugmentationStage U a ⦋0⦌).sheafPushforwardContinuous (Type u)
    (overFppfTopology X) (sliceTotalTopology (fppfTopology S) U)).obj
      (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U))

/-- A section is pulled back along the cartesian projection in degree zero. -/
private def fppfStructureZeroApp (V : (Over X)ᵒᵖ) :
    (RingedSite.Hom.underlyingStructureSheaf (overFppfRingedSite X)).obj.obj V ⟶
      (fppfStructureZero U a).obj.obj V :=
  (↾fun x ↦ ((forget₂ CommRingCat RingCat).map
    (Etale.Atlas.globalSectionsRingMap (augmentationPullbackFst U a V.unop))) x) ≫
  (Functor.sheafPushforwardContinuousObjObjIso (SmallCoefficients.fppfAugmentationStage U a ⦋0⦌)
    (J := overFppfTopology X) (Type u)
    (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) V.unop).inv

/-- The two restrictions of a pulled-back global section to degree one coincide. -/
theorem fppfAugmentationRinged_structureSheafMap_equalizes (V : (Over X)ᵒᵖ) :
    fppfStructureZeroApp U a V ≫
      (SmallCoefficients.fppfAugmentationParallel U a (Type u)
        (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) 0).hom.app V =
    fppfStructureZeroApp U a V ≫
      (SmallCoefficients.fppfAugmentationParallel U a (Type u)
        (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) 1).hom.app V := sorry

/-- Cartesian projection on global sections is natural in the object over the target. -/
theorem fppfAugmentationRinged_structureSheafMap_naturality
    {V W : (Over X)ᵒᵖ} (f : V ⟶ W) :
    (RingedSite.Hom.underlyingStructureSheaf (overFppfRingedSite X)).obj.map f ≫
      fppfStructureZeroApp U a W =
    fppfStructureZeroApp U a V ≫ (fppfStructureZero U a).obj.map f := sorry

/-- The degree-zero cartesian pullback on sections. -/
private def fppfStructureZeroMap :
    RingedSite.Hom.underlyingStructureSheaf (overFppfRingedSite X) ⟶ fppfStructureZero U a :=
  ObjectProperty.homMk
    { app := fppfStructureZeroApp U a
      naturality := fun _ _ f ↦ fppfAugmentationRinged_structureSheafMap_naturality U a f }

/-- Pullback of global sections along all augmentation stages, factored through the coface equalizer. -/
def fppfAugmentationRinged_structureSheafMap :
    RingedSite.Hom.underlyingStructureSheaf (overFppfRingedSite X) ⟶
      (SmallCoefficients.fppfAugmentation U a).pushforward.obj
        (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) :=
  equalizer.lift (fppfStructureZeroMap U a) (by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    exact fppfAugmentationRinged_structureSheafMap_equalizes U a V)

/-- Cartesian pullback on sections is a homomorphism of the canonical internal rings. -/
theorem fppfAugmentationRinged_isRingCompatible :
    UnderlyingRingCompatible (fppfTotalRingedSite U) (overFppfRingedSite X)
      (SmallCoefficients.fppfAugmentation U a) (fppfAugmentationRinged_structureSheafMap U a) := sorry

/-- The total fppf augmentation as a morphism of ringed topoi. -/
def fppfAugmentationRinged : ToposHom (fppfTotalRingedSite U) (overFppfRingedSite X) :=
  ringedOfUnderlying _ _ (SmallCoefficients.fppfAugmentation U a)
    (fppfAugmentationRinged_structureSheafMap U a) (fppfAugmentationRinged_isRingCompatible U a)

/-- The underlying fppf augmentation is the genuine all-stage geometric morphism. -/
theorem fppfAugmentationRinged_toTopos :
    (fppfAugmentationRinged U a).toTopos = SmallCoefficients.fppfAugmentation U a := rfl

/-- The cartesian pullback in degree zero has the expected underlying algebraic space. -/
private theorem augmentationFunctor_obj_left (V : spacesEtaleSite X) :
    ((augmentationFunctor U a).obj V).obj.left = pullback V.hom (a.app (op ⦋0⦌)) := rfl

/-- The canonical ring map from an étale object's structure sections to its degree-zero cartesian pullback. -/
private def augmentationDegreeZeroSection (V : (spacesEtaleSite X)ᵒᵖ) :
    (spacesStructureSheaf X).obj.obj V ⟶
      (((augmentationFunctor U a).sheafPushforwardContinuous RingCat.{u}
        (spacesEtaleTopology X) (spacesEtaleTotalTopology U)).obj
          (etaleTotalStructureSheaf U)).obj.obj V :=
  Etale.Big.spacesStructureToGamma V.unop ≫
    (Etale.Big.gammaGlobalSectionsIso V.unop.left).hom ≫
    (forget₂ CommRingCat RingCat).map
      (Etale.Atlas.globalSectionsRingMap
        (augmentationPullbackFst U a ((spacesEtaleToBig X).obj V.unop))) ≫
    (Functor.sheafPushforwardContinuousObjObjIso (augmentationFunctor U a)
      (J := spacesEtaleTopology X) RingCat.{u} (etaleTotalStructureSheaf U) V.unop).inv

/-- The degree-zero direct image of the total étale structure sheaf along the augmentation. -/
private def etaleStructureZero :=
  (spacesRingedMorphismOfTopoi (a.app (op ⦋0⦌))).pushforward.obj
    ((SmallCoefficients.spacesEtaleRestrict U ⦋0⦌).obj
      (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)))

/-- The canonical degree-zero section map, with type coefficients. -/
private def etaleStructureZeroApp (V : (spacesEtaleSite X)ᵒᵖ) :
    (RingedSite.Hom.underlyingStructureSheaf (spacesRingedSite X)).obj.obj V ⟶
      (etaleStructureZero U a).obj.obj V :=
  ↾fun x ↦ (augmentationDegreeZeroSection U a V) x

/-- Both total structure sheaves use the same global sections on étale objects. -/
theorem etaleTotalUnderlyingStructureSheaf_eq :
    RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U) =
      (SmallCoefficients.fppfEtaleComparison U).pushforward.obj
        (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) := rfl

/-- The étale section formula is the restriction of the fppf cartesian section formula. -/
private theorem etaleStructureZeroApp_eq (V : (spacesEtaleSite X)ᵒᵖ) :
    etaleStructureZeroApp U a V =
      ((sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (Fppf.spacesRingedComparison_structureSheafMap X)).hom.app V ≫
      (((Fppf.SmallCoefficients.spacesComparison X).pushforward).map
        (fppfStructureZeroMap U a)).hom.app V := rfl

private theorem equalizes_comp_of_factorization
    {C : Type*} [Category C] {A B D E T : C}
    {c : A ⟶ B} {b : B ⟶ D} {q : D ⟶ E} {p : B ⟶ E} {f g : E ⟶ T}
    (hp : b ≫ q = p) (h : q ≫ f = q ≫ g) :
    (c ≫ p) ≫ f = (c ≫ p) ≫ g := by
  rw [← hp]
  simpa only [Category.assoc] using congrArg (fun k ↦ c ≫ b ≫ k) h

/-- The canonical section map satisfies the two-coface descent condition. -/
theorem structureZero_equalizes
    (V : (spacesEtaleSite X)ᵒᵖ) :
    etaleStructureZeroApp U a V ≫
      (SmallCoefficients.spacesEtaleAugmentationParallel U a
        (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) 0).hom.app V =
    etaleStructureZeroApp U a V ≫
      (SmallCoefficients.spacesEtaleAugmentationParallel U a
        (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) 1).hom.app V := by
  let r := (Fppf.SmallCoefficients.spacesComparison X).pushforward
  let F := RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)
  let q := equalizer.ι
    (SmallCoefficients.fppfAugmentationParallel U a (Type u) F 0)
    (SmallCoefficients.fppfAugmentationParallel U a (Type u) F 1)
  have hq : fppfAugmentationRinged_structureSheafMap U a ≫ q =
      fppfStructureZeroMap U a := equalizer.lift_ι _ _
  have hp : (r.map (fppfAugmentationRinged_structureSheafMap U a)).hom.app V ≫
      (r.map q).hom.app V = (r.map (fppfStructureZeroMap U a)).hom.app V := by
    exact congrArg (fun k ↦ k.hom.app V)
      ((r.map_comp _ _).symm.trans (congrArg r.map hq))
  -- Transport cofaces before composing, keeping their stage comparisons abstract.
  have hc (F G : Sheaf (spacesEtaleTotalTopology U) (Type u)) (hFG : F = G)
      (i : Fin 2) :
      HEq ((SmallCoefficients.spacesEtaleAugmentationParallel U a F i).hom.app V)
        ((SmallCoefficients.spacesEtaleAugmentationParallel U a G i).hom.app V) := by
    cases hFG
    rfl
  rw [etaleStructureZeroApp_eq,
    eq_of_heq (hc _ _ (etaleTotalUnderlyingStructureSheaf_eq U) 0),
    eq_of_heq (hc _ _ (etaleTotalUnderlyingStructureSheaf_eq U) 1)]
  refine equalizes_comp_of_factorization hp ?_
  exact SmallCoefficients.fppfEtaleEqualizerProjection_equalizes U a
    (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) V

/-- Compatibility name for the all-stage degree-zero equalizer certificate. -/
theorem spacesEtaleAugmentationRinged_totalStructureSheafMap_equalizes
    (V : (spacesEtaleSite X)ᵒᵖ) :
    etaleStructureZeroApp U a V ≫
      (SmallCoefficients.spacesEtaleAugmentationParallel U a
        (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) 0).hom.app V =
    etaleStructureZeroApp U a V ≫
      (SmallCoefficients.spacesEtaleAugmentationParallel U a
        (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) 1).hom.app V :=
  structureZero_equalizes U a V

/-- The canonical degree-zero section map is natural as a map to stage direct image. -/
theorem structureZero_naturality
    {V W : (spacesEtaleSite X)ᵒᵖ} (f : V ⟶ W) :
    (RingedSite.Hom.underlyingStructureSheaf (spacesRingedSite X)).obj.map f ≫
      etaleStructureZeroApp U a W =
    etaleStructureZeroApp U a V ≫ (etaleStructureZero U a).obj.map f := by
  let c := (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
    (Fppf.spacesRingedComparison_structureSheafMap X)
  let p := ((spacesEtaleToBig X).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology X) (overFppfTopology X)).map (fppfStructureZeroMap U a)
  have hs : (etaleStructureZero U a).obj.map f =
      (((spacesEtaleToBig X).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology X) (overFppfTopology X)).obj (fppfStructureZero U a)).obj.map f := by
    ext x
    exact congrArg (fun k ↦ k x)
      ((SmallCoefficients.fppfEtaleCommSq_laws U a).1 ⦋0⦌
        (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) f).1
  rw [hs]
  exact (c ≫ p).hom.naturality f

/-- Compatibility name for the all-stage degree-zero naturality certificate. -/
theorem spacesEtaleAugmentationRinged_totalStructureSheafMap_naturality
    {V W : (spacesEtaleSite X)ᵒᵖ} (f : V ⟶ W) :
    (RingedSite.Hom.underlyingStructureSheaf (spacesRingedSite X)).obj.map f ≫
      etaleStructureZeroApp U a W =
    etaleStructureZeroApp U a V ≫ (etaleStructureZero U a).obj.map f :=
  structureZero_naturality U a f

/-- The degree-zero section map into the stage direct image. -/
private def etaleStructureZeroMap :
    RingedSite.Hom.underlyingStructureSheaf (spacesRingedSite X) ⟶ etaleStructureZero U a :=
  ObjectProperty.homMk
    { app := etaleStructureZeroApp U a
      naturality := fun _ _ f ↦ structureZero_naturality U a f }

/-- The total étale augmentation structure map is the canonical section pullback in the coface equalizer. -/
def spacesEtaleAugmentationRinged_totalStructureSheafMap :
    RingedSite.Hom.underlyingStructureSheaf (spacesRingedSite X) ⟶
      (SmallCoefficients.spacesEtaleAugmentation U a).pushforward.obj
        (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) :=
  equalizer.lift (etaleStructureZeroMap U a)
    (by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext V
      exact structureZero_equalizes U a V)

/-- The direct-image structure map of the all-stage étale augmentation. -/
def spacesEtaleAugmentationRinged_structureSheafMap :
    RingedSite.Hom.underlyingStructureSheaf (spacesRingedSite X) ⟶
      (SmallCoefficients.spacesEtaleAugmentation U a).pushforward.obj
        (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) :=
  spacesEtaleAugmentationRinged_totalStructureSheafMap U a

/-- The total étale section map is the fppf section map transported around the canonical square. -/
theorem spacesEtaleAugmentationRinged_totalStructureSheafMap_eq_comparison :
    spacesEtaleAugmentationRinged_totalStructureSheafMap U a =
      (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
          (Fppf.spacesRingedComparison_structureSheafMap X) ≫
        (Fppf.SmallCoefficients.spacesComparison X).pushforward.map
          (fppfAugmentationRinged_structureSheafMap U a) ≫
        (SmallCoefficients.fppfEtaleDirectImageSquare U a).inv.app
          (RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)) := by
  let r := (Fppf.SmallCoefficients.spacesComparison X).pushforward
  let F := RingedSite.Hom.underlyingStructureSheaf (fppfTotalRingedSite U)
  let q := equalizer.ι
    (SmallCoefficients.fppfAugmentationParallel U a (Type u) F 0)
    (SmallCoefficients.fppfAugmentationParallel U a (Type u) F 1)
  let c := (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
    (Fppf.spacesRingedComparison_structureSheafMap X)
  have hq : fppfAugmentationRinged_structureSheafMap U a ≫ q =
      fppfStructureZeroMap U a := equalizer.lift_ι _ _
  have hp : r.map (fppfAugmentationRinged_structureSheafMap U a) ≫ r.map q =
      r.map (fppfStructureZeroMap U a) :=
    (r.map_comp _ _).symm.trans (congrArg r.map hq)
  apply equalizer.hom_ext
  change equalizer.lift (etaleStructureZeroMap U a) _ ≫ _ = _
  refine (equalizer.lift_ι (etaleStructureZeroMap U a) _).trans ?_
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  change etaleStructureZeroApp U a V =
    c.hom.app V ≫ (r.map (fppfAugmentationRinged_structureSheafMap U a)).hom.app V ≫
      ((SmallCoefficients.fppfEtaleDirectImageSquare U a).inv.app F ≫
        equalizer.ι
          (SmallCoefficients.spacesEtaleAugmentationParallel U a
            ((SmallCoefficients.fppfEtaleComparison U).pushforward.obj F) 0)
          (SmallCoefficients.spacesEtaleAugmentationParallel U a
            ((SmallCoefficients.fppfEtaleComparison U).pushforward.obj F) 1)).hom.app V
  erw [SmallCoefficients.fppfEtaleDirectImageSquare_inv_projection, etaleStructureZeroApp_eq]
  exact congrArg (fun k ↦ c.hom.app V ≫ k.hom.app V) hp.symm

/-- The total étale section pullback preserves the canonical internal ring operations. -/
theorem directStructureMap_isRingCompatible :
    UnderlyingRingCompatible (etaleTotalRingedSite U) (spacesRingedSite X)
      (SmallCoefficients.spacesEtaleAugmentation U a)
      (spacesEtaleAugmentationRinged_totalStructureSheafMap U a) := sorry

/-- Compatibility name for the all-stage direct structure-map certificate. -/
theorem spacesEtaleAugmentationRinged_isRingCompatible :
    UnderlyingRingCompatible (etaleTotalRingedSite U) (spacesRingedSite X)
      (SmallCoefficients.spacesEtaleAugmentation U a)
      (spacesEtaleAugmentationRinged_totalStructureSheafMap U a) :=
  directStructureMap_isRingCompatible U a

/-- The genuine total étale augmentation, with its canonical structure-sheaf map. -/
def spacesEtaleAugmentationRinged : ToposHom (etaleTotalRingedSite U) (spacesRingedSite X) :=
  ringedOfUnderlying _ _ (SmallCoefficients.spacesEtaleAugmentation U a)
    (spacesEtaleAugmentationRinged_totalStructureSheafMap U a)
    (directStructureMap_isRingCompatible U a)

/-- The underlying étale augmentation has the canonical inverse image in every degree. -/
theorem spacesEtaleAugmentationRinged_toTopos :
    (spacesEtaleAugmentationRinged U a).toTopos = SmallCoefficients.spacesEtaleAugmentation U a := rfl

/-- The degree-zero component of the total structure map is the cartesian pullback of sections. -/
theorem spacesEtaleAugmentationRinged_structureMap_restrict :
    spacesEtaleAugmentationRinged_totalStructureSheafMap U a ≫
      equalizer.ι
        (SmallCoefficients.spacesEtaleAugmentationParallel U a
          (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) 0)
        (SmallCoefficients.spacesEtaleAugmentationParallel U a
          (RingedSite.Hom.underlyingStructureSheaf (etaleTotalRingedSite U)) 1) =
      etaleStructureZeroMap U a := by
  exact equalizer.lift_ι _ _

/-- The underlying comparison of direct images around the canonical ringed square. -/
def fppfEtaleRingedCommSq_homIso :
    (ToposHom.comp (fppfEtaleRingedComparison U) (spacesEtaleAugmentationRinged U a)).toTopos.pushforward ≅
      (ToposHom.comp (fppfAugmentationRinged U a) (Fppf.spacesRingedComparison X)).toTopos.pushforward :=
  SmallCoefficients.fppfEtaleDirectImageSquare U a

/-- The canonical direct-image comparison respects the two composite structure-sheaf maps. -/
theorem fppfEtaleRingedCommSq_comm :
    (ToposHom.comp (fppfEtaleRingedComparison U) (spacesEtaleAugmentationRinged U a)).directStructureMap ≫
      (MorphismOfTopoiIn.ringDirectImageNatTrans (fppfEtaleRingedCommSq_homIso U a).hom).app
        (fppfTotalRingedSite U).structureSheaf =
      (ToposHom.comp (fppfAugmentationRinged U a) (Fppf.spacesRingedComparison X)).directStructureMap := sorry

/-- The canonical total fppf and étale augmentations form a commutative square of ringed topoi. -/
def fppfEtaleRingedCommSq :
    ToposHom.CommSquare (fppfTotalRingedSite U) (etaleTotalRingedSite U)
      (overFppfRingedSite X) (spacesRingedSite X) where
  upper := fppfEtaleRingedComparison U
  left := fppfAugmentationRinged U a
  right := spacesEtaleAugmentationRinged U a
  lower := Fppf.spacesRingedComparison X
  cell := { homIso := fppfEtaleRingedCommSq_homIso U a
            comm := fppfEtaleRingedCommSq_comm U a }

/-- The upper edge is the canonical total comparison. -/
theorem fppfEtaleRingedCommSq_upper :
    (fppfEtaleRingedCommSq U a).upper = fppfEtaleRingedComparison U := rfl

/-- The left edge is the genuine total fppf augmentation. -/
theorem fppfEtaleRingedCommSq_left :
    (fppfEtaleRingedCommSq U a).left = fppfAugmentationRinged U a := rfl

/-- The right edge is the genuine total étale augmentation. -/
theorem fppfEtaleRingedCommSq_right :
    (fppfEtaleRingedCommSq U a).right = spacesEtaleAugmentationRinged U a := rfl

/-- The lower edge is the canonical comparison over the target of the augmentation. -/
theorem fppfEtaleRingedCommSq_lower :
    (fppfEtaleRingedCommSq U a).lower = Fppf.spacesRingedComparison X := rfl

/-- In every degree the total inclusion is the canonical inclusion of the spaces-étale site. -/
theorem toSliceTotal_comp_includeStage (n : SimplexCategoryᵒᵖ) :
    SpacesEtale.includeStage (U := U) n ⋙ toSliceTotal U =
      spacesEtaleToBig (U.obj n) ⋙ Grothendieck.ι (sliceDiagram U) n := sorry

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
