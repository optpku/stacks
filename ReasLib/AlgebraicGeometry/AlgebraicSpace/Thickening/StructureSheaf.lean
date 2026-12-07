module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom

/-!
# Spaces-étale structure sheaves of thickenings

A thickening `i : X ⟶ X'` lets `𝒪_{X'}` be viewed as the inverse image sheaf
`i_{spaces,étale}⁻¹ 𝒪_{X'}` on `X_spaces,étale`. Morphisms of thickenings are
compared with this inverse-image form of `(f')^♯`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening

variable {S : Scheme.{u}}

/-- Continuous type-valued pushforward along `spacesEtalePullback` of a composite
identifies with the composite of the pushforwards. -/
def spacesEtalePushforwardCompIso {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X) ⋙
      (spacesEtalePullback g).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology Y) ≅
      (spacesEtalePullback (f ≫ g)).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology X) :=
  Functor.sheafPushforwardContinuousComp' (spacesEtalePullbackComp f g).symm (Type u)
    (spacesEtaleTopology Z) (spacesEtaleTopology Y) (spacesEtaleTopology X)

/-- `spacesEtalePushforwardCompIso` is `sheafPushforwardContinuousComp'` of
`spacesEtalePullbackComp`. -/
theorem spacesEtalePushforwardCompIso_eq {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    spacesEtalePushforwardCompIso f g =
      Functor.sheafPushforwardContinuousComp' (spacesEtalePullbackComp f g).symm (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology Y) (spacesEtaleTopology X) :=
  rfl

/-- Inverse images of `spacesRingedToposHom` along a composite and along the corresponding
composite of topos morphisms. -/
def inverseImageCompIso {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesRingedToposHom (f ≫ g)).toTopos.inverseImage ≅
      (MorphismOfTopoiIn.comp (spacesRingedToposHom g).toTopos
        (spacesRingedToposHom f).toTopos).inverseImage :=
  Adjunction.leftAdjointUniq
    (spacesRingedToposHom (f ≫ g)).toTopos.adjunction
    (((spacesRingedToposHom g).toTopos.adjunction.comp
        (spacesRingedToposHom f).toTopos.adjunction).ofNatIsoRight
      (spacesEtalePushforwardCompIso f g))

/-- Ring-valued inverse image along a composite morphism of algebraic spaces identifies with
the composite of the ring-valued inverse images. -/
def ringInverseImageCompAssocIso {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesRingedToposHom (f ≫ g)).toTopos.ringInverseImage ≅
      (spacesRingedToposHom g).toTopos.ringInverseImage ⋙
        (spacesRingedToposHom f).toTopos.ringInverseImage :=
  MorphismOfTopoiIn.ringInverseImageNatIso
      (f := (spacesRingedToposHom (f ≫ g)).toTopos)
      (g := MorphismOfTopoiIn.comp
        (spacesRingedToposHom g).toTopos
        (spacesRingedToposHom f).toTopos)
      (inverseImageCompIso f g) ≪≫
    MorphismOfTopoiIn.ringInverseImageCompIso
      (spacesRingedToposHom g).toTopos
      (spacesRingedToposHom f).toTopos

private theorem compComparison_forget_fromInternal {X : AlgebraicSpace S}
    {R T : Sheaf.InternalRing.RingObjects (spacesEtaleTopology X)} (φ : R ⟶ T) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (Sheaf.InternalRing.fromInternal.map φ) =
      (Sheaf.InternalRing.RingObjects.forget (spacesEtaleTopology X)).map φ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem compComparison_forget {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        ((ringInverseImageCompAssocIso f g).hom.app (spacesStructureSheaf Z)) =
      (inverseImageCompIso f g).hom.app
        ((sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).obj
          (spacesStructureSheaf Z)) := by
  simp [ringInverseImageCompAssocIso, MorphismOfTopoiIn.ringInverseImageNatIso,
    MorphismOfTopoiIn.internalRingInverseImageNatIso,
    MorphismOfTopoiIn.ringInverseImageCompIso,
    MorphismOfTopoiIn.internalRingInverseImageCompIso,
    Functor.mapRingOfFiniteProductsCompIso, Functor.mapRingBraidedIso,
    Functor.mapRingCompIso, Functor.mapRingOfFiniteProductsNatIso,
    Functor.mapRingNatIso, LeftExactAdjunction.compInverseImageIso,
    compComparison_forget_fromInternal, Sheaf.InternalRing.RingObjects.forget,
    Sheaf.InternalRing.toInternalForgetIso, Sheaf.InternalRing.fromInternalForgetIso,
    MorphismOfTopoiIn.internalRingInverseImageForgetIso,
    Functor.mapRingOfFiniteProductsForgetIso, Functor.mapRingNatTrans,
    Functor.MapRing.natApp, Functor.MapRing.compAppIso, Functor.MapRing.compHom,
    Sheaf.InternalRing.fromToIso, Sheaf.InternalRing.Comparison.fromToAppIso,
    Sheaf.InternalRing.Comparison.fromToInv,
    MorphismOfTopoiIn.ringInverseImage, MorphismOfTopoiIn.internalRingInverseImage,
    Functor.mapRingOfFiniteProducts, Functor.mapRing, Functor.mapRingMap,
    CategoryTheory.Functor.map_id]
  all_goals dsimp only [Sheaf.InternalRing.RingObjects.hom]
  all_goals
    repeat first
    | erw [CategoryTheory.Functor.map_id]
    | erw [Category.id_comp]
    | erw [Category.comp_id]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in

private theorem leftAdjointUniq_hom_comp
    {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R)
    {A : C} {B : D} (m : L'.obj A ⟶ B) :
    (a.homEquiv A B) ((Adjunction.leftAdjointUniq a b).hom.app A ≫ m) =
      (b.homEquiv A B) m := by
  change a.unit.app A ≫ R.map ((Adjunction.leftAdjointUniq a b).hom.app A ≫ m) =
    b.unit.app A ≫ R.map m
  erw [R.map_comp, ← Category.assoc,
    Adjunction.unit_leftAdjointUniq_hom_app a b A]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual inverse-image structure maps compose through the specified canonical
comparison, obtained by transporting the small-site calculation and taking mates. -/
theorem ringInverseImageCompAssocIso_structureMap {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ringInverseImageCompAssocIso f g).hom.app (spacesStructureSheaf Z) ≫
        (spacesRingedToposHom f).toTopos.ringInverseImage.map
          (spacesRingedToposHom g).structureMap ≫
        (spacesRingedToposHom f).structureMap =
      (spacesRingedToposHom (f ≫ g)).structureMap := by
  let U := sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})
  apply U.map_injective
  erw [U.map_comp ((ringInverseImageCompAssocIso f g).hom.app (spacesStructureSheaf Z))
    ((spacesRingedToposHom f).toTopos.ringInverseImage.map
      (spacesRingedToposHom g).structureMap ≫ (spacesRingedToposHom f).structureMap)]
  erw [U.map_comp ((spacesRingedToposHom f).toTopos.ringInverseImage.map
    (spacesRingedToposHom g).structureMap) (spacesRingedToposHom f).structureMap,
    compComparison_forget f g]
  change (inverseImageCompIso f g).hom.app _ ≫
      (spacesEtaleTypeInverseImage f).map
        ((sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
          (spacesRingedToposHom g).structureMap) ≫
      (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).map
        (spacesRingedToposHom f).structureMap = _
  erw [spacesRingedToposHom_structureMap_underlying g,
    spacesRingedToposHom_structureMap_underlying f,
    spacesRingedToposHom_structureMap_underlying (f ≫ g)]
  apply ((spacesEtaleTypeAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  let OX := (sheafCompose (spacesEtaleTopology X) (forget RingCat.{u})).obj
    (spacesStructureSheaf X)
  let OY := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).obj
    (spacesStructureSheaf Y)
  let OZ := (sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).obj
    (spacesStructureSheaf Z)
  let af := spacesEtaleTypeAdjunction f
  let ag := spacesEtaleTypeAdjunction g
  let δ := spacesEtalePushforwardCompIso f g
  let sf := (sheafCompose (spacesEtaleTopology Y) (forget RingCat.{u})).map
    (spacesStructureSheafMap f)
  let sg := (sheafCompose (spacesEtaleTopology Z) (forget RingCat.{u})).map
    (spacesStructureSheafMap g)
  let mf := (af.homEquiv OY OX).symm sf
  let mg := (ag.homEquiv OZ OY).symm sg
  let m := (spacesEtaleTypeInverseImage f).map mg ≫ mf
  change ((spacesEtaleTypeAdjunction (f ≫ g)).homEquiv OZ OX)
    ((Adjunction.leftAdjointUniq (spacesEtaleTypeAdjunction (f ≫ g))
      ((ag.comp af).ofNatIsoRight δ)).hom.app OZ ≫ m) = _
  erw [leftAdjointUniq_hom_comp (spacesEtaleTypeAdjunction (f ≫ g))
    ((ag.comp af).ofNatIsoRight δ) m]
  erw [Adjunction.homEquiv_ofNatIsoRight_apply (ag.comp af) δ m]
  erw [Adjunction.comp_homEquiv ag af]
  change (ag.homEquiv OZ _)
    ((af.homEquiv _ OX) ((spacesEtaleTypeInverseImage f).map mg ≫ mf)) ≫
      δ.hom.app OX = _
  erw [af.homEquiv_naturality_left mg mf,
    Equiv.apply_symm_apply (af.homEquiv OY OX) sf,
    ag.homEquiv_naturality_right mg sf,
    Equiv.apply_symm_apply (ag.homEquiv OZ OY) sg]
  exact spacesStructureSheafMap_comp_underlying f g

/-- Equal morphisms of algebraic spaces induce equal ring-valued inverse-image functors. -/
def ringInverseImageCongr {X Y : AlgebraicSpace S} {a b : X ⟶ Y} (h : a = b) :
    (spacesRingedToposHom a).toTopos.ringInverseImage ≅
      (spacesRingedToposHom b).toTopos.ringInverseImage :=
  eqToIso (congrArg (fun t : X ⟶ Y ↦ (spacesRingedToposHom t).toTopos.ringInverseImage) h)

set_option backward.isDefEq.respectTransparency false in
/-- Equality transport preserves the actual inverse-image structure map. -/
theorem ringInverseImageCongr_structureMap {X Y : AlgebraicSpace S} {a b : X ⟶ Y}
    (h : a = b) :
    (ringInverseImageCongr h).hom.app (spacesStructureSheaf Y) ≫
        (spacesRingedToposHom b).structureMap = (spacesRingedToposHom a).structureMap := by
  cases h
  exact Category.id_comp _

/-- The sheaf `i_{spaces,étale}⁻¹ 𝒪_{X'}` on `X_spaces,étale`. -/
def closedStructureSheaf {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    Sheaf (spacesEtaleTopology X) RingCat.{u} :=
  (spacesRingedToposHom i).toTopos.ringInverseImage.obj (spacesStructureSheaf X')

/-- `closedStructureSheaf i` is ring-valued inverse image of `spacesStructureSheaf X'`. -/
theorem closedStructureSheaf_eq {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    closedStructureSheaf i =
      (spacesRingedToposHom i).toTopos.ringInverseImage.obj (spacesStructureSheaf X') :=
  rfl

/-- The structure map `i^♯ : i_{spaces,étale}⁻¹ 𝒪_{X'} ⟶ 𝒪_X` on `X_spaces,étale`. -/
def closedStructureSheaf_structureMap {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    closedStructureSheaf i ⟶ spacesStructureSheaf X :=
  (spacesRingedToposHom i).structureMap

/-- `closedStructureSheaf_structureMap i` is the inverse-image structure map of
`spacesRingedToposHom i`. -/
theorem closedStructureSheaf_structureMap_eq {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    closedStructureSheaf_structureMap i = (spacesRingedToposHom i).structureMap :=
  rfl

/-- The sheaf `f_{spaces,étale}⁻¹ 𝒪_{Y'}` on `X_spaces,étale`, obtained by inverse image of
`closedStructureSheaf iY`. -/
def inverseImageClosedStructureSheaf {X Y Y' : AlgebraicSpace S}
    (f : X ⟶ Y) (iY : Y ⟶ Y') :
    Sheaf (spacesEtaleTopology X) RingCat.{u} :=
  (spacesRingedToposHom f).toTopos.ringInverseImage.obj (closedStructureSheaf iY)

/-- `inverseImageClosedStructureSheaf f iY` is ring-valued inverse image of
`closedStructureSheaf iY`. -/
theorem inverseImageClosedStructureSheaf_eq {X Y Y' : AlgebraicSpace S}
    (f : X ⟶ Y) (iY : Y ⟶ Y') :
    inverseImageClosedStructureSheaf f iY =
      (spacesRingedToposHom f).toTopos.ringInverseImage.obj (closedStructureSheaf iY) :=
  rfl

/-- The inverse image `s^{-1} 𝒪_B` of the structure sheaf of `B` along a structure morphism
`s : X ⟶ B`, as a sheaf of rings on `X_spaces,étale`. -/
def inverseImageBaseSheaf {B X : AlgebraicSpace S} (s : X ⟶ B) :
    Sheaf (spacesEtaleTopology X) RingCat.{u} :=
  (spacesRingedToposHom s).toTopos.ringInverseImage.obj (spacesStructureSheaf B)

/-- `inverseImageBaseSheaf s` is ring-valued inverse image of `spacesStructureSheaf B`. -/
theorem inverseImageBaseSheaf_eq {B X : AlgebraicSpace S} (s : X ⟶ B) :
    inverseImageBaseSheaf s =
      (spacesRingedToposHom s).toTopos.ringInverseImage.obj (spacesStructureSheaf B) :=
  rfl

/-- The `𝒪_B`-algebra structure map `sX^{-1} 𝒪_B ⟶ i^{-1} 𝒪_{X'}` of a thickening over `B`. -/
def closedAlgebraMap {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (sX : X ⟶ B) (sX' : X' ⟶ B) (hX : i ≫ sX' = sX) :
    inverseImageBaseSheaf sX ⟶ closedStructureSheaf i :=
  (ringInverseImageCongr hX.symm).hom.app (spacesStructureSheaf B) ≫
    (ringInverseImageCompAssocIso i sX').hom.app (spacesStructureSheaf B) ≫
    (spacesRingedToposHom i).toTopos.ringInverseImage.map
      (spacesRingedToposHom sX').structureMap

/-- `closedAlgebraMap` is the transport of `i^{-1}((sX')^♯)` along the composite identification
`sX^{-1} ≅ i^{-1} (sX')^{-1}`. -/
theorem closedAlgebraMap_eq {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (sX : X ⟶ B) (sX' : X' ⟶ B) (hX : i ≫ sX' = sX) :
    closedAlgebraMap i sX sX' hX =
      (ringInverseImageCongr hX.symm).hom.app (spacesStructureSheaf B) ≫
        (ringInverseImageCompAssocIso i sX').hom.app (spacesStructureSheaf B) ≫
        (spacesRingedToposHom i).toTopos.ringInverseImage.map
          (spacesRingedToposHom sX').structureMap :=
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The specified base algebra map followed by reduction is the actual structure map. -/
theorem closedAlgebraMap_comp_structureMap {B X X' : AlgebraicSpace S}
    (i : X ⟶ X') (sX : X ⟶ B) (sX' : X' ⟶ B) (hX : i ≫ sX' = sX) :
    closedAlgebraMap i sX sX' hX ≫ closedStructureSheaf_structureMap i =
      (spacesRingedToposHom sX).structureMap := by
  rw [closedAlgebraMap_eq i sX sX' hX, closedStructureSheaf_structureMap_eq i]
  simp only [Category.assoc]
  rw [ringInverseImageCompAssocIso_structureMap i sX',
    ringInverseImageCongr_structureMap hX.symm]
  all_goals rfl

/-- The `𝒪_B`-algebra structure map `sX^{-1} 𝒪_B ⟶ f^{-1} 𝒪_{Y'}` obtained by inverse image of
`closedAlgebraMap iY` along `f`. -/
def inverseImageClosedAlgebraMap {B X Y Y' : AlgebraicSpace S}
    (sX : X ⟶ B) (sY : Y ⟶ B) (sY' : Y' ⟶ B)
    (f : X ⟶ Y) (iY : Y ⟶ Y') (hY : iY ≫ sY' = sY) (hf : f ≫ sY = sX) :
    inverseImageBaseSheaf sX ⟶ inverseImageClosedStructureSheaf f iY :=
  (ringInverseImageCongr hf.symm).hom.app (spacesStructureSheaf B) ≫
    (ringInverseImageCompAssocIso f sY).hom.app (spacesStructureSheaf B) ≫
    (spacesRingedToposHom f).toTopos.ringInverseImage.map
      (closedAlgebraMap iY sY sY' hY)

/-- `inverseImageClosedAlgebraMap` is the transport of `f^{-1}(closedAlgebraMap iY)` along
`sX^{-1} ≅ f^{-1} sY^{-1}`. -/
theorem inverseImageClosedAlgebraMap_eq {B X Y Y' : AlgebraicSpace S}
    (sX : X ⟶ B) (sY : Y ⟶ B) (sY' : Y' ⟶ B)
    (f : X ⟶ Y) (iY : Y ⟶ Y') (hY : iY ≫ sY' = sY) (hf : f ≫ sY = sX) :
    inverseImageClosedAlgebraMap sX sY sY' f iY hY hf =
      (ringInverseImageCongr hf.symm).hom.app (spacesStructureSheaf B) ≫
        (ringInverseImageCompAssocIso f sY).hom.app (spacesStructureSheaf B) ≫
        (spacesRingedToposHom f).toTopos.ringInverseImage.map
          (closedAlgebraMap iY sY sY' hY) :=
  sorry

/-- The inverse-image form of `(f')^♯`, transported to a map
`f_{spaces,étale}⁻¹ 𝒪_{Y'} ⟶ 𝒪_{X'}` on `X_spaces,étale`. -/
def structureMap_transported {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (f : X ⟶ Y) (f' : X' ⟶ Y')
    (h_comm : iX ≫ f' = f ≫ iY) :
    inverseImageClosedStructureSheaf f iY ⟶ closedStructureSheaf iX :=
  (ringInverseImageCompAssocIso f iY).inv.app (spacesStructureSheaf Y') ≫
    (ringInverseImageCongr h_comm.symm).hom.app (spacesStructureSheaf Y') ≫
    (ringInverseImageCompAssocIso iX f').hom.app (spacesStructureSheaf Y') ≫
    (spacesRingedToposHom iX).toTopos.ringInverseImage.map
      (spacesRingedToposHom f').structureMap

/-- `structureMap_transported` is `iX^{-1}((f')^♯)` after identifying
`f^{-1} iY^{-1} ≅ (iX ≫ f')^{-1} ≅ iX^{-1} (f')^{-1}`. -/
theorem structureMap_transported_eq {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (f : X ⟶ Y) (f' : X' ⟶ Y')
    (h_comm : iX ≫ f' = f ≫ iY) :
    structureMap_transported iX iY f f' h_comm =
      (ringInverseImageCompAssocIso f iY).inv.app (spacesStructureSheaf Y') ≫
        (ringInverseImageCongr h_comm.symm).hom.app (spacesStructureSheaf Y') ≫
        (ringInverseImageCompAssocIso iX f').hom.app (spacesStructureSheaf Y') ≫
        (spacesRingedToposHom iX).toTopos.ringInverseImage.map
          (spacesRingedToposHom f').structureMap :=
  sorry

/-- The transported structure map for the identity filling of a thickening.  The
commuting proof is an explicit equality of the two composites, so this abbreviation
does not choose any auxiliary isomorphism. -/
def structureMap_transported_id {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) :
    inverseImageClosedStructureSheaf (𝟙 X) i ⟶ closedStructureSheaf i :=
  structureMap_transported i i (𝟙 X) (𝟙 X') h

/-- The identity-filling transported map is definitionally the displayed composite;
this app-level form is the computation interface used by section calculations. -/
theorem structureMap_transported_id_app {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) (U : (spacesEtaleSite X)ᵒᵖ)
    (x : (inverseImageClosedStructureSheaf (𝟙 X) i).obj.obj U) :
    (structureMap_transported_id i h).hom.app U x =
      (((spacesRingedToposHom i).toTopos.ringInverseImage.map
          (spacesRingedToposHom (𝟙 X')).structureMap).hom.app U
        (((ringInverseImageCompAssocIso i (𝟙 X')).hom.app
            (spacesStructureSheaf X')).hom.app U
          (((ringInverseImageCongr h.symm).hom.app
              (spacesStructureSheaf X')).hom.app U
            (((ringInverseImageCompAssocIso (𝟙 X) i).inv.app
                (spacesStructureSheaf X')).hom.app U x)))) := by
  rfl

/-- The actual identity-filling structure map is invertible after transporting through
the canonical inverse-image comparisons.  This is a named property certificate, so
the inverse below is obtained from a specified morphism rather than an anonymous
existence choice. -/
theorem structureMap_transported_id_isIso {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) :
    IsIso (structureMap_transported_id i h) := by
  letI : IsIso ((spacesRingedToposHom (𝟙 X')).structureMap) :=
    spacesRingedToposHom_id_structureMap_isIso X'
  haveI : IsIso ((ringInverseImageCompAssocIso (𝟙 X) i).inv.app
      (spacesStructureSheaf X')) := by infer_instance
  haveI : IsIso ((ringInverseImageCongr h.symm).hom.app
      (spacesStructureSheaf X')) := by infer_instance
  haveI : IsIso ((ringInverseImageCompAssocIso i (𝟙 X')).hom.app
      (spacesStructureSheaf X')) := by infer_instance
  haveI : IsIso ((spacesRingedToposHom i).toTopos.ringInverseImage.map
      (spacesRingedToposHom (𝟙 X')).structureMap) := by infer_instance
  let ha : IsIso ((ringInverseImageCompAssocIso (𝟙 X) i).inv.app
      (spacesStructureSheaf X')) := inferInstance
  let hb : IsIso ((ringInverseImageCongr h.symm).hom.app
      (spacesStructureSheaf X')) := inferInstance
  let hc : IsIso ((ringInverseImageCompAssocIso i (𝟙 X')).hom.app
      (spacesStructureSheaf X')) := inferInstance
  let hd : IsIso ((spacesRingedToposHom i).toTopos.ringInverseImage.map
      (spacesRingedToposHom (𝟙 X')).structureMap) := inferInstance
  change IsIso ((ringInverseImageCompAssocIso (𝟙 X) i).inv.app
      (spacesStructureSheaf X') ≫
    (ringInverseImageCongr h.symm).hom.app (spacesStructureSheaf X') ≫
    (ringInverseImageCompAssocIso i (𝟙 X')).hom.app (spacesStructureSheaf X') ≫
    (spacesRingedToposHom i).toTopos.ringInverseImage.map
      (spacesRingedToposHom (𝟙 X')).structureMap)
  exact IsIso.comp_isIso' ha (IsIso.comp_isIso' hb (IsIso.comp_isIso' hc hd))

/-- The inverse of the identity-filling transported map, obtained from its named
canonical isomorphism certificate. -/
def structureMap_transported_id_inv {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) :
    closedStructureSheaf i ⟶ inverseImageClosedStructureSheaf (𝟙 X) i :=
  @CategoryTheory.inv _ _ _ _ (structureMap_transported_id i h)
    (structureMap_transported_id_isIso i h)

/-- Sectionwise formula for the inverse of the identity-filling transported map. -/
theorem structureMap_transported_id_inv_app {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) (U : (spacesEtaleSite X)ᵒᵖ)
    (x : (closedStructureSheaf i).obj.obj U) :
    (structureMap_transported_id_inv i h).hom.app U x =
      (@CategoryTheory.inv _ _ _ _ (structureMap_transported_id i h)
        (structureMap_transported_id_isIso i h)).hom.app U x := by
  rfl

/-- The additive map underlying the closed structure map.  Kernels are taken after
forgetting ring structure, as in the reduction construction. -/
def closedStructureSheaf_structureMap_additive {X X' : AlgebraicSpace S} (i : X ⟶ X') :
    (sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (closedStructureSheaf i) ⟶
      (sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (spacesStructureSheaf X) :=
  (sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).map
    (closedStructureSheaf_structureMap i)

/-- The additive identity-filling map used by the reduction kernel. -/
def structureMap_transported_id_additive {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) :
    (sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (inverseImageClosedStructureSheaf (𝟙 X) i) ⟶
      (sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (closedStructureSheaf i) :=
  (sheafCompose (spacesEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).map
    (structureMap_transported_id i h)

/-- The kernel of the additive structure map after the identity filling is canonically
the kernel of the actual closed structure map.  This is the categorical bridge used by
the additive reduction: it is `kernelIsIsoComp` for the specified transported map. -/
def closedStructureSheaf_reductionKernelIso {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) :
    kernel (structureMap_transported_id_additive i h ≫
      closedStructureSheaf_structureMap_additive i) ≅
      kernel (closedStructureSheaf_structureMap_additive i) := by
  letI := structureMap_transported_id_isIso i h
  letI : IsIso (structureMap_transported_id_additive i h) := by
    dsimp [structureMap_transported_id_additive]
    infer_instance
  exact kernelIsIsoComp (structureMap_transported_id_additive i h)
    (closedStructureSheaf_structureMap_additive i)

theorem closedStructureSheaf_reductionKernelIso_hom_comp_ι
    {X X' : AlgebraicSpace S} (i : X ⟶ X')
    (h : i ≫ 𝟙 X' = 𝟙 X ≫ i) :
    (closedStructureSheaf_reductionKernelIso i h).hom ≫
        kernel.ι (closedStructureSheaf_structureMap_additive i) =
      kernel.ι (structureMap_transported_id_additive i h ≫
        closedStructureSheaf_structureMap_additive i) ≫
        structureMap_transported_id_additive i h := by
  letI := structureMap_transported_id_isIso i h
  letI : IsIso (structureMap_transported_id_additive i h) := by
    dsimp [structureMap_transported_id_additive]
    infer_instance
  dsimp [closedStructureSheaf_reductionKernelIso, kernelIsIsoComp]
  exact kernel.lift_ι _ _ _

/-- The commutative square: `α` followed by `iX^♯` equals `f^{-1}(iY^♯)` followed by
`f^♯`. -/
def structureMap_commutes {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (f : X ⟶ Y)
    (α : inverseImageClosedStructureSheaf f iY ⟶ closedStructureSheaf iX) : Prop :=
  α ≫ closedStructureSheaf_structureMap iX =
    (spacesRingedToposHom f).toTopos.ringInverseImage.map
      (closedStructureSheaf_structureMap iY) ≫
    (spacesRingedToposHom f).structureMap

/-- `structureMap_commutes` is the equality of the two paths around the structure-sheaf
square. -/
theorem structureMap_commutes_iff {X X' Y Y' : AlgebraicSpace S}
    (iX : X ⟶ X') (iY : Y ⟶ Y') (f : X ⟶ Y)
    (α : inverseImageClosedStructureSheaf f iY ⟶ closedStructureSheaf iX) :
    structureMap_commutes iX iY f α ↔
      α ≫ closedStructureSheaf_structureMap iX =
        (spacesRingedToposHom f).toTopos.ringInverseImage.map
          (closedStructureSheaf_structureMap iY) ≫
        (spacesRingedToposHom f).structureMap :=
  Iff.rfl

/-- The map `α` is a morphism of `sX^{-1} 𝒪_B`-algebras. -/
def isAlgebraOverBase {B X X' Y Y' : AlgebraicSpace S}
    (sX : X ⟶ B) (sX' : X' ⟶ B) (sY : Y ⟶ B) (sY' : Y' ⟶ B)
    (iX : X ⟶ X') (iY : Y ⟶ Y') (f : X ⟶ Y)
    (hX : iX ≫ sX' = sX) (hY : iY ≫ sY' = sY) (hf : f ≫ sY = sX)
    (α : inverseImageClosedStructureSheaf f iY ⟶ closedStructureSheaf iX) : Prop :=
  inverseImageClosedAlgebraMap sX sY sY' f iY hY hf ≫ α =
    closedAlgebraMap iX sX sX' hX

/-- `isAlgebraOverBase` is the triangle equality for the two maps from `sX^{-1} 𝒪_B`. -/
theorem isAlgebraOverBase_iff {B X X' Y Y' : AlgebraicSpace S}
    (sX : X ⟶ B) (sX' : X' ⟶ B) (sY : Y ⟶ B) (sY' : Y' ⟶ B)
    (iX : X ⟶ X') (iY : Y ⟶ Y') (f : X ⟶ Y)
    (hX : iX ≫ sX' = sX) (hY : iY ≫ sY' = sY) (hf : f ≫ sY = sX)
    (α : inverseImageClosedStructureSheaf f iY ⟶ closedStructureSheaf iX) :
    isAlgebraOverBase sX sX' sY sY' iX iY f hX hY hf α ↔
      inverseImageClosedAlgebraMap sX sY sY' f iY hY hf ≫ α =
        closedAlgebraMap iX sX sX' hX :=
  Iff.rfl

end AlgebraicGeometry.AlgebraicSpace.Thickening
