module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary

/-!
# Functoriality of small étale ringed topoi of algebraic spaces

The canonical morphism of small étale ringed topoi respects composition and identities.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

namespace EtaleTopos

set_option backward.isDefEq.respectTransparency false in
def directImageChartIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (U : smallEtaleSite Y) :
      (etaleBaseChange f).obj U ≅ (spacesEtalePullback f).obj
        ((smallEtaleToSpaces Y).obj U) :=
    { hom := MorphismProperty.Over.homMk
        (pullback.lift (f := U.hom) (g := f)
          (etaleBaseChangeSnd f U) (etaleBaseChangeHom f U) (by
            exact (pullback.condition (f := homFunctor f) (g := homFunctor U.hom)).symm)) (by
          exact pullback.lift_snd _ _ _)
      inv := MorphismProperty.Over.homMk
        (pullback.lift (f := homFunctor f) (g := homFunctor U.hom)
          (homFunctor (pullback.snd U.hom f))
          (homFunctor (pullback.fst U.hom f)) (by
            exact (pullback.condition (f := U.hom) (g := f)).symm)) (by
          change (pullback.lift (f := homFunctor f) (g := homFunctor U.hom) _ _ _) ≫
            pullback.fst (homFunctor f) (homFunctor U.hom) = _
          exact pullback.lift_fst _ _ _)
      hom_inv_id := by
        apply MorphismProperty.Over.Hom.ext
        change homFunctor (pullback.lift (f := U.hom) (g := f)
            (etaleBaseChangeSnd f U) (etaleBaseChangeHom f U) _) ≫
          pullback.lift (f := homFunctor f) (g := homFunctor U.hom) _ _ _ = 𝟙 _
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
          change (pullback.lift (f := U.hom) (g := f) _ _ _) ≫ pullback.snd U.hom f = _
          exact pullback.lift_snd _ _ _
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          change (pullback.lift (f := U.hom) (g := f) _ _ _) ≫ pullback.fst U.hom f = _
          exact pullback.lift_fst _ _ _
      inv_hom_id := by
        apply MorphismProperty.Over.Hom.ext
        change _ ≫ (pullback.lift (f := U.hom) (g := f) _ _ _) = 𝟙 _
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
          change (pullback.lift (f := homFunctor f) (g := homFunctor U.hom) _ _ _) ≫
            pullback.snd (homFunctor f) (homFunctor U.hom) = _
          exact pullback.lift_snd _ _ _
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          change (pullback.lift (f := homFunctor f) (g := homFunctor U.hom) _ _ _) ≫
            pullback.fst (homFunctor f) (homFunctor U.hom) = _
          exact pullback.lift_fst _ _ _ }

set_option backward.isDefEq.respectTransparency false in
def directImageCompositeIso {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (V : smallEtaleSite Z) :
      (etaleBaseChange (f ≫ g)).obj V ≅
        (spacesEtalePullback f).obj ((etaleBaseChange g).obj V) :=
    { hom := MorphismProperty.Over.homMk
        (pullback.lift (f := ((etaleBaseChange g).obj V).hom) (g := f)
          (pullback.lift (f := homFunctor g) (g := homFunctor V.hom)
            (etaleBaseChangeFst (f ≫ g) V ≫ homFunctor f)
            (etaleBaseChangeSnd (f ≫ g) V) (by
              exact pullback.condition (f := homFunctor (f ≫ g)) (g := homFunctor V.hom)))
          (etaleBaseChangeHom (f ≫ g) V) (by
            change (pullback.lift (f := homFunctor g) (g := homFunctor V.hom) _ _ _) ≫
              pullback.fst (homFunctor g) (homFunctor V.hom) = _
            exact pullback.lift_fst _ _ _)) (by
          exact pullback.lift_snd _ _ _)
      inv := MorphismProperty.Over.homMk
        (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom)
          (homFunctor (pullback.snd ((etaleBaseChange g).obj V).hom f))
          (homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f) ≫
            etaleBaseChangeSnd g V) (by
            calc
              _ = homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f) ≫
                  etaleBaseChangeHom g V ≫ g := by
                change pullback.snd ((etaleBaseChange g).obj V).hom f ≫ (f ≫ g) =
                  pullback.fst ((etaleBaseChange g).obj V).hom f ≫ (etaleBaseChangeHom g V ≫ g)
                exact (pullback.condition_assoc (f := ((etaleBaseChange g).obj V).hom)
                  (g := f) g).symm
              _ = _ := by
                change _ ≫ pullback.fst (homFunctor g) (homFunctor V.hom) ≫ homFunctor g =
                  _ ≫ pullback.snd (homFunctor g) (homFunctor V.hom) ≫ homFunctor V.hom
                rw [pullback.condition])) (by
          change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
            pullback.fst (homFunctor (f ≫ g)) (homFunctor V.hom) = _
          exact pullback.lift_fst _ _ _)
      hom_inv_id := by
        apply MorphismProperty.Over.Hom.ext
        change homFunctor (pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
            (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) ≫
          pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _ = 𝟙 _
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
          change (pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
              (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) ≫
            pullback.snd ((etaleBaseChange g).obj V).hom f = _
          exact pullback.lift_snd _ _ _
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          rw [← Category.assoc]
          change homFunctor ((pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
              (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) ≫
              pullback.fst ((etaleBaseChange g).obj V).hom f) ≫ etaleBaseChangeSnd g V = _
          rw [pullback.lift_fst (C := AlgebraicSpace S)]
          exact pullback.lift_snd _ _ _
      inv_hom_id := by
        apply MorphismProperty.Over.Hom.ext
        change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
          homFunctor (pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
            (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) = 𝟙 _
        apply pullback.hom_ext (C := AlgebraicSpace S)
          (W := pullback ((etaleBaseChange g).obj V).hom f)
          (f := ((etaleBaseChange g).obj V).hom) (g := f)
        · change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
            homFunctor ((pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
              (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) ≫
                pullback.fst ((etaleBaseChange g).obj V).hom f) =
              homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f)
          rw [pullback.lift_fst (C := AlgebraicSpace S)]
          change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
            (pullback.lift (f := homFunctor g) (g := homFunctor V.hom) _ _ _) =
              homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f)
          apply pullback.hom_ext
          · simp only [Category.assoc, etaleBaseChangeFst, homFunctor,
              pullback.lift_fst, pullback.lift_fst_assoc]
            change pullback.snd ((etaleBaseChange g).obj V).hom f ≫ f =
              pullback.fst ((etaleBaseChange g).obj V).hom f ≫ ((etaleBaseChange g).obj V).hom
            exact (pullback.condition).symm
          · simp only [Category.assoc, etaleBaseChangeSnd, etaleBaseChangeSndNat,
              homFunctor, pullback.lift_snd, pullback.lift_snd_assoc] <;> rfl
        · change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
            homFunctor ((pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
              (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) ≫
                pullback.snd ((etaleBaseChange g).obj V).hom f) =
              homFunctor (pullback.snd ((etaleBaseChange g).obj V).hom f)
          rw [pullback.lift_snd (C := AlgebraicSpace S)]
          change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
            pullback.fst (homFunctor (f ≫ g)) (homFunctor V.hom) = _
          exact pullback.lift_fst _ _ _ }

set_option backward.isDefEq.respectTransparency false in
def directImageChartNatIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : etaleBaseChange f ≅ smallEtaleToSpaces Y ⋙ spacesEtalePullback f :=
    NatIso.ofComponents (directImageChartIso f) (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      change (etaleBaseChangeMapNat f h : etaleBaseChangeSpace f U ⟶ etaleBaseChangeSpace f V) ≫
          (pullback.lift (W := etaleBaseChangeSpace f V) (f := V.hom) (g := f) _ _ _) =
        (pullback.lift (W := etaleBaseChangeSpace f U) (f := U.hom) (g := f) _ _ _) ≫
          (pullback.lift (W := pullback U.hom f) (f := V.hom) (g := f) _ _ _)
      apply pullback.hom_ext (C := AlgebraicSpace S) (W := etaleBaseChangeSpace f U)
        (f := V.hom) (g := f)
      · simp only [Category.assoc, pullback.lift_fst]
        change etaleBaseChangeMapNat f h ≫
            homFunctor ((pullback.lift (W := etaleBaseChangeSpace f V)
              (f := V.hom) (g := f) _ _ _) ≫ pullback.fst V.hom f) =
          homFunctor ((pullback.lift (W := etaleBaseChangeSpace f U)
              (f := U.hom) (g := f) _ _ _) ≫ pullback.fst U.hom f) ≫ ofOverMap h.left
        rw [pullback.lift_fst (C := AlgebraicSpace S), pullback.lift_fst (C := AlgebraicSpace S)]
        change etaleBaseChangeMapNat f h ≫ etaleBaseChangeSnd f V =
          etaleBaseChangeSnd f U ≫ ofOverMap h.left
        simp only [etaleBaseChangeMapNat, etaleBaseChangeSnd, etaleBaseChangeSndNat,
          pullback.lift_snd, homFunctor] <;> rfl
      · simp only [Category.assoc, pullback.lift_snd]
        change etaleBaseChangeMapNat f h ≫
            homFunctor ((pullback.lift (W := etaleBaseChangeSpace f V)
              (f := V.hom) (g := f) _ _ _) ≫ pullback.snd V.hom f) =
          homFunctor ((pullback.lift (W := etaleBaseChangeSpace f U)
              (f := U.hom) (g := f) _ _ _) ≫ pullback.snd U.hom f)
        rw [pullback.lift_snd (C := AlgebraicSpace S), pullback.lift_snd (C := AlgebraicSpace S)]
        change etaleBaseChangeMapNat f h ≫ pullback.fst (homFunctor f) (homFunctor V.hom) =
          pullback.fst (homFunctor f) (homFunctor U.hom)
        simp only [etaleBaseChangeMapNat, pullback.lift_fst, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of spaces pullback to small charts, with its explicit fibre-product map. -/
def directImageRestrictionIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    directImage f ≅ (extension X ⋙
      (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X)) ⋙ restriction Y := by
  letI : (smallEtaleToSpaces Y ⋙ spacesEtalePullback f).IsContinuous
      (smallEtaleTopology Y) (spacesEtaleTopology X) :=
    Functor.isContinuous_comp (smallEtaleToSpaces Y) (spacesEtalePullback f)
      (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  exact Functor.isoWhiskerLeft (extension X)
    (Functor.sheafPushforwardContinuousIso (directImageChartNatIso f) (Type u)
      (smallEtaleTopology Y) (spacesEtaleTopology X))

/-- Extend the small direct image to the actual continuous spaces direct image. -/
def directImageExtensionIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    directImage f ⋙ extension Y ≅ extension X ⋙
      (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X) :=
  Functor.isoWhiskerRight (directImageRestrictionIso f) (extension Y) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (restrictionExtensionIso Y).symm ≪≫
    Functor.rightUnitor _

/-- The continuous spaces direct images compose by the specified pullback associator. -/
def spacesDirectImageCompIso {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X) ⋙
      (spacesEtalePullback g).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology Y) ≅
      (spacesEtalePullback (f ≫ g)).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology X) :=
  Functor.sheafPushforwardContinuousComp' (spacesEtalePullbackComp f g).symm (Type u)
    (spacesEtaleTopology Z) (spacesEtaleTopology Y) (spacesEtaleTopology X)

set_option backward.isDefEq.respectTransparency false in
/-- Direct image along successive morphisms of algebraic spaces is canonically isomorphic
to direct image along their composite. -/
def directImageCompIso {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : X ⟶ Y)
    (g : Y ⟶ Z) : directImage f ⋙ directImage g ≅ directImage (f ≫ g) := by
  let P := (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)
  let chartIso := directImageChartIso f
  let compositeIso := directImageCompositeIso f g
  let chartNatIso := directImageChartNatIso f
  let compositeNatIso : etaleBaseChange (f ≫ g) ≅ etaleBaseChange g ⋙ spacesEtalePullback f :=
    NatIso.ofComponents compositeIso (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      change (etaleBaseChangeMapNat (f ≫ g) h :
          etaleBaseChangeSpace (f ≫ g) U ⟶ etaleBaseChangeSpace (f ≫ g) V) ≫
          (pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
            (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) =
        (pullback.lift (W := etaleBaseChangeSpace (f ≫ g) U)
          (f := ((etaleBaseChange g).obj U).hom) (g := f) _ _ _) ≫
          (pullback.lift (W := pullback ((etaleBaseChange g).obj U).hom f)
            (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _)
      apply pullback.hom_ext (C := AlgebraicSpace S) (W := etaleBaseChangeSpace (f ≫ g) U)
        (f := ((etaleBaseChange g).obj V).hom) (g := f)
      · simp only [Category.assoc, pullback.lift_fst]
        change etaleBaseChangeMapNat (f ≫ g) h ≫
            homFunctor ((pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
              (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) ≫
                pullback.fst ((etaleBaseChange g).obj V).hom f) =
          homFunctor ((pullback.lift (W := etaleBaseChangeSpace (f ≫ g) U)
              (f := ((etaleBaseChange g).obj U).hom) (g := f) _ _ _) ≫
                pullback.fst ((etaleBaseChange g).obj U).hom f) ≫ etaleBaseChangeMapNat g h
        rw [pullback.lift_fst (C := AlgebraicSpace S), pullback.lift_fst (C := AlgebraicSpace S)]
        change etaleBaseChangeMapNat (f ≫ g) h ≫
            (pullback.lift (f := homFunctor g) (g := homFunctor V.hom) _ _ _) =
          (pullback.lift (f := homFunctor g) (g := homFunctor U.hom) _ _ _) ≫
            etaleBaseChangeMapNat g h
        apply pullback.hom_ext <;>
          simp only [Category.assoc, etaleBaseChangeMapNat, etaleBaseChangeFst,
            etaleBaseChangeSnd, etaleBaseChangeSndNat, pullback.lift_fst,
            pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
            Category.comp_id]
      · simp only [Category.assoc, pullback.lift_snd]
        change etaleBaseChangeMapNat (f ≫ g) h ≫
            homFunctor ((pullback.lift (W := etaleBaseChangeSpace (f ≫ g) V)
              (f := ((etaleBaseChange g).obj V).hom) (g := f) _ _ _) ≫
                pullback.snd ((etaleBaseChange g).obj V).hom f) =
          etaleBaseChangeHom (f ≫ g) U
        rw [pullback.lift_snd (C := AlgebraicSpace S)]
        change etaleBaseChangeMapNat (f ≫ g) h ≫
            pullback.fst (homFunctor (f ≫ g)) (homFunctor V.hom) =
          pullback.fst (homFunctor (f ≫ g)) (homFunctor U.hom)
        simp only [etaleBaseChangeMapNat, pullback.lift_fst, Category.comp_id])
  -- Local instance justification: specify the intermediate topology in each composition.
  letI : (smallEtaleToSpaces Y ⋙ spacesEtalePullback f).IsContinuous
      (smallEtaleTopology Y) (spacesEtaleTopology X) :=
    Functor.isContinuous_comp (smallEtaleToSpaces Y) (spacesEtalePullback f)
      (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  letI : (etaleBaseChange g ⋙ spacesEtalePullback f).IsContinuous
      (smallEtaleTopology Z) (spacesEtaleTopology X) :=
    Functor.isContinuous_comp (etaleBaseChange g) (spacesEtalePullback f)
      (smallEtaleTopology Z) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  let chartComparison := Functor.sheafPushforwardContinuousIso chartNatIso (Type u)
    (smallEtaleTopology Y) (spacesEtaleTopology X)
  let first : directImage f ≅ (extension X ⋙ P) ⋙ restriction Y :=
    Functor.isoWhiskerLeft (extension X) chartComparison
  let extendedComparison : directImage f ⋙ extension Y ≅ extension X ⋙ P :=
    Functor.isoWhiskerRight first (extension Y) ≪≫
      Functor.associator (extension X ⋙ P) (restriction Y) (extension Y) ≪≫
      Functor.isoWhiskerLeft (extension X ⋙ P) (restrictionExtensionIso Y).symm ≪≫
      Functor.rightUnitor (extension X ⋙ P)
  let compositeComparison : directImage (f ≫ g) ≅ (extension X ⋙ P) ⋙
      (etaleBaseChange g).sheafPushforwardContinuous (Type u)
        (smallEtaleTopology Z) (spacesEtaleTopology Y) :=
    Functor.isoWhiskerLeft (extension X)
      (Functor.sheafPushforwardContinuousIso compositeNatIso (Type u)
        (smallEtaleTopology Z) (spacesEtaleTopology X))
  let comparison : directImage f ⋙ directImage g ≅ directImage (f ≫ g) :=
    (Functor.associator (directImage f) (extension Y)
      ((etaleBaseChange g).sheafPushforwardContinuous (Type u)
        (smallEtaleTopology Z) (spacesEtaleTopology Y))).symm ≪≫
      Functor.isoWhiskerRight extendedComparison _ ≪≫ compositeComparison.symm
  refine NatIso.ofComponents (fun Q ↦ ?_) ?_
  · let N := (extension X).obj Q
    let e : (directImage f).obj Q ≅ (restriction Y).obj (P.obj N) :=
      { hom := ⟨{ app := fun U ↦ N.obj.map (chartIso U.unop).inv.op,
                  naturality := by
                    intro U V h
                    exact (chartComparison.hom.app N).hom.naturality h }⟩
        inv := ⟨{ app := fun U ↦ N.obj.map (chartIso U.unop).hom.op,
                  naturality := by
                    intro U V h
                    exact (chartComparison.inv.app N).hom.naturality h }⟩
        hom_inv_id := (chartComparison.app N).hom_inv_id
        inv_hom_id := (chartComparison.app N).inv_hom_id }
    let extended := (extension Y).mapIso e ≪≫
      (restrictionExtensionIso Y).symm.app (P.obj N)
    exact
      { hom := ⟨{ app := fun V ↦
                    extended.hom.hom.app (op ((etaleBaseChange g).obj V.unop)) ≫
                      N.obj.map (compositeIso V.unop).hom.op,
                  naturality := by
                    intro U V h
                    exact (comparison.hom.app Q).hom.naturality h }⟩
        inv := ⟨{ app := fun V ↦ N.obj.map (compositeIso V.unop).inv.op ≫
                    extended.inv.hom.app (op ((etaleBaseChange g).obj V.unop)),
                  naturality := by
                    intro U V h
                    exact (comparison.inv.app Q).hom.naturality h }⟩
        hom_inv_id := (comparison.app Q).hom_inv_id
        inv_hom_id := (comparison.app Q).inv_hom_id }
  · intro Q R h
    exact comparison.hom.naturality h

set_option backward.isDefEq.respectTransparency false in

private theorem comparison_unit_inv_app (X : AlgebraicSpace S) (N : Sheaf (spacesEtaleTopology X) (Type u)) :
    (EtaleTopos.restrictionExtensionIso X).inv.app N =
      (EtaleTopos.spaceEquivalence X).unitIso.inv.app N := by
  change (EtaleTopos.spaceEquivalence X).inverse.map
      (𝟙 ((EtaleTopos.spaceEquivalence X).functor.obj N)) ≫
      (EtaleTopos.spaceEquivalence X).unitIso.inv.app N = _
  exact (congrArg (fun t ↦ t ≫ (EtaleTopos.spaceEquivalence X).unitIso.inv.app N)
    ((EtaleTopos.spaceEquivalence X).inverse.map_id _)).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the specified extension unit inverse is the specified chart counit. -/
private theorem comparison_unit_inv_restriction (X : AlgebraicSpace S) (N : Sheaf (spacesEtaleTopology X) (Type u)) :
    (EtaleTopos.restriction X).map ((EtaleTopos.restrictionExtensionIso X).inv.app N) =
      (EtaleTopos.extensionRestrictionIso X).hom.app ((EtaleTopos.restriction X).obj N) := by
  apply (EtaleTopos.smallEquivalence X).functor.map_injective
  ext U s
  change (((EtaleTopos.restrictionExtensionIso X).inv.app N).hom.app
      (op ((SpacesEtale.AtlasCharts.inclusion X).obj U.unop))) s =
    (((EtaleTopos.extensionRestrictionIso X).hom.app
      ((EtaleTopos.restriction X).obj N)).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj U.unop))) s
  have h := congrArg (fun t ↦ t.hom.app (op U.unop) s)
    ((EtaleTopos.spaceEquivalence X).counit_app_functor N).symm
  have hc := congrArg (fun t ↦ t.hom.app U s)
    (extensionRestrictionIso_map_hom X ((EtaleTopos.restriction X).obj N))
  have hη := congrArg (fun t ↦ t.hom.app
    (op ((SpacesEtale.AtlasCharts.inclusion X).obj U.unop)) s) (comparison_unit_inv_app X N)
  exact hη.trans (h.trans hc.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_unit_evaluation (X : AlgebraicSpace S)
    (N : Sheaf (spacesEtaleTopology X) (Type u))
    {W : spacesEtaleSite X} {P : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj P ⟶ W) :
    ((restrictionExtensionIso X).hom.app N).hom.app (op W) ≫
      extensionEvaluation X ((restriction X).obj N) a = N.obj.map a.op := by
  unfold extensionEvaluation
  erw [← Category.assoc, ← ((restrictionExtensionIso X).hom.app N).hom.naturality a.op,
    Category.assoc]
  have h := congrArg (fun k ↦ k.hom.app (op P))
    (comparison_unit_inv_restriction X N)
  change ((restrictionExtensionIso X).inv.app N).hom.app
    (op ((smallEtaleToSpaces X).obj P)) = _ at h
  erw [← h, Category.assoc]
  have hi := congrArg (fun k ↦ k.hom.app (op ((smallEtaleToSpaces X).obj P)))
    ((restrictionExtensionIso X).hom_inv_id_app N)
  change ((restrictionExtensionIso X).hom.app N).hom.app _ ≫
    ((restrictionExtensionIso X).inv.app N).hom.app _ = 𝟙 _ at hi
  erw [hi, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The extension comparison restricts to the chart comparison and the Kan counit. -/
theorem directImageExtensionIso_hom_restriction {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) :
    (restriction Y).map ((directImageExtensionIso f).hom.app Q) =
      (extensionRestrictionIso Y).hom.app ((directImage f).obj Q) ≫
        (directImageRestrictionIso f).hom.app Q := by
  let e := (directImageRestrictionIso f).hom.app Q
  let N := ((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj ((extension X).obj Q)
  change (restriction Y).map
    ((extension Y).map e ≫ (restrictionExtensionIso Y).inv.app N) = _
  calc
    _ = (restriction Y).map ((extension Y).map e) ≫
        (restriction Y).map ((restrictionExtensionIso Y).inv.app N) :=
      (restriction Y).map_comp _ _
    _ = (restriction Y).map ((extension Y).map e) ≫
        (extensionRestrictionIso Y).hom.app ((restriction Y).obj N) :=
      congrArg (fun k ↦ (restriction Y).map ((extension Y).map e) ≫ k)
        (comparison_unit_inv_restriction Y N)
    _ = _ := (extensionRestrictionIso Y).hom.naturality e

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem directImageComposite_chart {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) (V : smallEtaleSite Z) :
    (directImageChartIso (f ≫ g) V).inv ≫ (directImageCompositeIso f g V).hom =
      (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj V) ≫
        (spacesEtalePullback f).map (directImageChartIso g V).inv := by
  let W := (smallEtaleToSpaces Z).obj V
  let c := (spacesEtalePullbackComp f g).hom.app W
  let d := (directImageChartIso g V).inv
  let z : (pullback V.hom (f ≫ g)).functorOfPoints ⟶
      (pullback (pullback.snd V.hom g) f).functorOfPoints := c.left
  have hz₁ : z ≫ homFunctor (pullback.fst (pullback.snd V.hom g) f) ≫
      homFunctor (pullback.fst V.hom g) = homFunctor (pullback.fst V.hom (f ≫ g)) := by
    change homFunctor (c.left ≫ pullback.fst (pullback.snd V.hom g) f ≫
      pullback.fst V.hom g) = _
    exact congrArg homFunctor
      (MorphismProperty.Over.pullbackComp_left_fst_fst f g W)
  have hz₂ : z ≫ homFunctor (pullback.snd (pullback.snd V.hom g) f) =
      homFunctor (pullback.snd V.hom (f ≫ g)) := by
    change homFunctor (c.left ≫ pullback.snd (pullback.snd V.hom g) f) = _
    apply congrArg homFunctor
    simpa [c, W, spacesEtalePullbackComp] using
      (pullbackLeftPullbackSndIso_inv_snd_snd V.hom g f)
  have hz₃ : z ≫ homFunctor (pullback.fst (pullback.snd V.hom g) f) ≫
      homFunctor (pullback.snd V.hom g) =
        homFunctor (pullback.snd V.hom (f ≫ g)) ≫ homFunctor f := by
    have h := congrArg (fun k ↦ z ≫ homFunctor k)
      (pullback.condition (f := pullback.snd V.hom g) (g := f))
    change z ≫ homFunctor (pullback.fst (pullback.snd V.hom g) f) ≫
        homFunctor (pullback.snd V.hom g) =
      z ≫ homFunctor (pullback.snd (pullback.snd V.hom g) f) ≫ homFunctor f at h
    exact h.trans (by rw [← Category.assoc, hz₂])
  let a : (pullback V.hom (f ≫ g)).functorOfPoints ⟶
      (etaleBaseChangeSpace (f ≫ g) V).functorOfPoints :=
    (directImageChartIso (f ≫ g) V).inv.left
  let b : (etaleBaseChangeSpace (f ≫ g) V).functorOfPoints ⟶
      (pullback ((etaleBaseChange g).obj V).hom f).functorOfPoints :=
    (directImageCompositeIso f g V).hom.left
  let q : (pullback V.hom g).functorOfPoints ⟶ (etaleBaseChangeSpace g V).functorOfPoints :=
    d.left
  let m : (pullback (pullback.snd V.hom g) f).functorOfPoints ⟶
      (pullback ((etaleBaseChange g).obj V).hom f).functorOfPoints :=
    ((spacesEtalePullback f).map d).left
  let p := pullback.lift (f := homFunctor g) (g := homFunctor V.hom)
    (etaleBaseChangeFst (f ≫ g) V ≫ homFunctor f)
    (etaleBaseChangeSnd (f ≫ g) V)
    (pullback.condition (f := homFunctor (f ≫ g)) (g := homFunctor V.hom))
  have ha₁ : a ≫ etaleBaseChangeFst (f ≫ g) V =
      homFunctor (pullback.snd V.hom (f ≫ g)) := by
    change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
      pullback.fst (homFunctor (f ≫ g)) (homFunctor V.hom) = _
    exact pullback.lift_fst _ _ _
  have ha₂ : a ≫ etaleBaseChangeSnd (f ≫ g) V =
      homFunctor (pullback.fst V.hom (f ≫ g)) := by
    change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
      pullback.snd (homFunctor (f ≫ g)) (homFunctor V.hom) = _
    exact pullback.lift_snd _ _ _
  have hb₁ : b ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f) = p := by
    change homFunctor ((pullback.lift (f := ((etaleBaseChange g).obj V).hom)
      (g := f) _ _ _) ≫ pullback.fst ((etaleBaseChange g).obj V).hom f) = _
    rw [pullback.lift_fst]
    rfl
  have hb₂ : b ≫ homFunctor (pullback.snd ((etaleBaseChange g).obj V).hom f) =
      etaleBaseChangeFst (f ≫ g) V := by
    change homFunctor ((pullback.lift (f := ((etaleBaseChange g).obj V).hom)
      (g := f) _ _ _) ≫ pullback.snd ((etaleBaseChange g).obj V).hom f) = _
    rw [pullback.lift_snd]
    rfl
  have hm₁ : m ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f) =
      homFunctor (pullback.fst (pullback.snd V.hom g) f) ≫ q := by
    change homFunctor ((pullback.lift _ _ _) ≫
      pullback.fst ((etaleBaseChange g).obj V).hom f) = _
    rw [pullback.lift_fst]
    rfl
  have hm₂ : m ≫ homFunctor (pullback.snd ((etaleBaseChange g).obj V).hom f) =
      homFunctor (pullback.snd (pullback.snd V.hom g) f) := by
    change homFunctor ((pullback.lift _ _ _) ≫
      pullback.snd ((etaleBaseChange g).obj V).hom f) = _
    rw [pullback.lift_snd]
    rfl
  have hd₁ : q ≫ etaleBaseChangeFst g V = homFunctor (pullback.snd V.hom g) := by
    change (pullback.lift (f := homFunctor g) (g := homFunctor V.hom) _ _ _) ≫
      pullback.fst (homFunctor g) (homFunctor V.hom) = _
    exact pullback.lift_fst _ _ _
  have hd₂ : q ≫ etaleBaseChangeSnd g V = homFunctor (pullback.fst V.hom g) := by
    change (pullback.lift (f := homFunctor g) (g := homFunctor V.hom) _ _ _) ≫
      pullback.snd (homFunctor g) (homFunctor V.hom) = _
    exact pullback.lift_snd _ _ _
  have hp₁ : p ≫ etaleBaseChangeFst g V =
      etaleBaseChangeFst (f ≫ g) V ≫ homFunctor f := pullback.lift_fst _ _ _
  have hp₂ : p ≫ etaleBaseChangeSnd g V = etaleBaseChangeSnd (f ≫ g) V := by
    change p ≫ pullback.snd (homFunctor g) (homFunctor V.hom) = _
    exact pullback.lift_snd _ _ _
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext (C := AlgebraicSpace S)
    (f := ((etaleBaseChange g).obj V).hom) (g := f)
  · change (a ≫ b) ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f) =
      (z ≫ m) ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f)
    apply pullback.hom_ext (f := homFunctor g) (g := homFunctor V.hom)
    · change ((a ≫ b) ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f)) ≫
        etaleBaseChangeFst g V =
          ((z ≫ m) ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f)) ≫
            etaleBaseChangeFst g V
      simp only [Category.assoc]
      erw [reassoc_of% hb₁, hp₁, reassoc_of% ha₁,
        reassoc_of% hm₁, hd₁, hz₃]
    · change ((a ≫ b) ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f)) ≫
        etaleBaseChangeSnd g V =
          ((z ≫ m) ≫ homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f)) ≫
            etaleBaseChangeSnd g V
      simp only [Category.assoc]
      erw [reassoc_of% hb₁, hp₂, ha₂,
        reassoc_of% hm₁, hd₂, hz₁]
  · change (a ≫ b) ≫ homFunctor (pullback.snd ((etaleBaseChange g).obj V).hom f) =
      (z ≫ m) ≫ homFunctor (pullback.snd ((etaleBaseChange g).obj V).hom f)
    simp only [Category.assoc]
    erw [hb₂, ha₁, hm₂, hz₂]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Extension transports the fixed small composition comparison to the canonical
spaces pullback associator. -/
theorem directImageExtensionIso_comp {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) :
    (directImageExtensionIso g).hom.app ((directImage f).obj Q) ≫
        ((spacesEtalePullback g).sheafPushforwardContinuous (Type u)
          (spacesEtaleTopology Z) (spacesEtaleTopology Y)).map
            ((directImageExtensionIso f).hom.app Q) ≫
        (spacesDirectImageCompIso f g).hom.app ((extension X).obj Q) =
      (extension Z).map ((directImageCompIso f g).hom.app Q) ≫
        (directImageExtensionIso (f ≫ g)).hom.app Q := by
  letI : (restriction Z).Faithful := (siteEquivalence Z).faithful_functor
  apply (restriction Z).map_injective
  simp only [(restriction Z).map_comp]
  erw [directImageExtensionIso_hom_restriction g ((directImage f).obj Q),
    directImageExtensionIso_hom_restriction (f ≫ g) Q]
  erw [← Category.assoc ((extension Z ⋙ restriction Z).map
      ((directImageCompIso f g).hom.app Q)),
    (extensionRestrictionIso Z).hom.naturality ((directImageCompIso f g).hom.app Q)]
  simp only [Category.assoc]
  apply (cancel_epi ((extensionRestrictionIso Z).hom.app
    ((directImage g).obj ((directImage f).obj Q)))).2
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let N := (extension X).obj Q
  let e := (directImageExtensionIso f).hom.app Q
  have hn := e.hom.naturality (directImageChartIso g V.unop).inv.op
  change ((extension Y).obj ((directImage f).obj Q)).obj.map
      (directImageChartIso g V.unop).inv.op ≫ e.hom.app _ =
    e.hom.app _ ≫ N.obj.map
      ((spacesEtalePullback f).map (directImageChartIso g V.unop).inv).op at hn
  change (((extension Y).obj ((directImage f).obj Q)).obj.map
      (directImageChartIso g V.unop).inv.op ≫ e.hom.app _) ≫
      N.obj.map ((spacesEtalePullbackComp f g).hom.app
        ((smallEtaleToSpaces Z).obj V.unop)).op =
    (e.hom.app _ ≫ N.obj.map (directImageCompositeIso f g V.unop).hom.op) ≫
      N.obj.map (directImageChartIso (f ≫ g) V.unop).inv.op
  erw [hn]
  simp only [Category.assoc, ← Functor.map_comp, ← op_comp, directImageComposite_chart]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem directImageCompIso_inv_evaluation {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (V : smallEtaleSite Z)
    {P : smallEtaleSite Y} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj V)
    (b : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj P) :
    ((directImageCompIso f g).inv.app Q).hom.app (op V) ≫
        extensionEvaluation Y ((directImage f).obj Q) a ≫
        extensionEvaluation X Q b =
      extensionEvaluation X Q
        (b ≫ (directImageChartIso f P).hom ≫ (spacesEtalePullback f).map a ≫
          (directImageCompositeIso f g V).inv) := by
  letI : (smallEtaleToSpaces Y ⋙ spacesEtalePullback f).IsContinuous
      (smallEtaleTopology Y) (spacesEtaleTopology X) :=
    Functor.isContinuous_comp (smallEtaleToSpaces Y) (spacesEtalePullback f)
      (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  let N := (extension X).obj Q
  let F := (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)
  let e := (Functor.sheafPushforwardContinuousIso (directImageChartNatIso f)
    (Type u) (smallEtaleTopology Y) (spacesEtaleTopology X)).app N
  let d := directImageCompositeIso f g V
  have hn := extensionEvaluation_naturality Y e.inv a
  change ((extension Y).map e.inv).hom.app (op ((etaleBaseChange g).obj V)) ≫
      extensionEvaluation Y ((directImage f).obj Q) a =
    extensionEvaluation Y ((restriction Y).obj (F.obj N)) a ≫ e.inv.hom.app (op P) at hn
  change (N.obj.map d.inv.op ≫
      ((restrictionExtensionIso Y).hom.app (F.obj N)).hom.app
        (op ((etaleBaseChange g).obj V)) ≫
      ((extension Y).map e.inv).hom.app (op ((etaleBaseChange g).obj V))) ≫
        extensionEvaluation Y ((directImage f).obj Q) a ≫
        extensionEvaluation X Q b = _
  simp only [Category.assoc]
  erw [reassoc_of% hn, reassoc_of% (comparison_unit_evaluation Y (F.obj N) a)]
  change N.obj.map d.inv.op ≫ (N.obj.map ((spacesEtalePullback f).map a).op ≫
    (N.obj.map (directImageChartIso f P).hom.op ≫
      (N.obj.map b.op ≫ ((extensionRestrictionIso X).hom.app Q).hom.app (op U)))) = _
  simp only [extensionEvaluation, op_comp, Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem structureUnderlying_evaluation {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op) :
    (EtaleRingedTopos.structureUnderlying f).hom.app (op V) ≫
        extensionEvaluation X (EtaleRingedTopos.structureTypes X) a.hom.unop =
      TypeCat.ofHom (EtaleRingedTopos.schemeMap f V a).left.appTop.hom := by
  rw [extensionEvaluation_atlas]
  change (limit.lift _ (EtaleRingedTopos.structureCone f V) ≫ _) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, limit.lift_π]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem extensionEvaluation_hom_ext {S : Scheme.{u}} (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : spacesEtaleSite X)
    {T : Type u} {α β : T ⟶ ((extension X).obj Q).obj.obj (op W)}
    (h : ∀ a : StructuredArrow (op W) (SpacesEtale.AtlasCharts.inclusion X).op,
      α ≫ extensionEvaluation X Q a.hom.unop =
        β ≫ extensionEvaluation X Q a.hom.unop) : α = β := by
  apply (cancel_mono ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
    ((smallEquivalence X).functor.obj Q).obj (op W)).hom).1
  apply limit.hom_ext
  intro a
  simpa only [Category.assoc, ← extensionEvaluation_atlas] using h a

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem directImageComposite_schemeMap {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) (V : smallEtaleSite Z)
    (a : StructuredArrow (op ((etaleBaseChange g).obj V))
      (SpacesEtale.AtlasCharts.inclusion Y).op)
    (b : StructuredArrow
      (op ((etaleBaseChange f).obj ((SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion X).op) :
    EtaleRingedTopos.schemeMap (f ≫ g) V
        (StructuredArrow.mk (b.hom.unop ≫
          (directImageChartIso f ((SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop)).hom ≫
          (spacesEtalePullback f).map a.hom.unop ≫
          (directImageCompositeIso f g V).inv).op) =
      EtaleRingedTopos.schemeMap f
          ((SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop) b ≫
        EtaleRingedTopos.schemeMap g V a := by
  let P := (SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop
  have hfst :
      (directImageChartIso f P).hom.left ≫ homFunctor (pullback.fst P.hom f) =
        etaleBaseChangeSnd f P := by
    change homFunctor ((pullback.lift (f := P.hom) (g := f) _ _ _) ≫
      pullback.fst P.hom f) = _
    rw [pullback.lift_fst]
    rfl
  have hmap : ((spacesEtalePullback f).map a.hom.unop).left ≫
      homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f) =
        homFunctor (pullback.fst P.hom f) ≫ a.hom.unop.left := by
    change homFunctor ((pullback.lift _ _ _) ≫
      pullback.fst ((etaleBaseChange g).obj V).hom f) = _
    rw [pullback.lift_fst]
    rfl
  dsimp only [EtaleRingedTopos.schemeMap, StructuredArrow.mk_hom_eq_self,
    Quiver.Hom.unop_op]
  change yonedaEquiv
    ((b.hom.unop.left ≫ (directImageChartIso f P).hom.left ≫
      ((spacesEtalePullback f).map a.hom.unop).left ≫
      (directImageCompositeIso f g V).inv.left) ≫ etaleBaseChangeSnd (f ≫ g) V) = _
  have hs : (directImageCompositeIso f g V).inv.left ≫
      etaleBaseChangeSnd (f ≫ g) V =
        homFunctor (pullback.fst ((etaleBaseChange g).obj V).hom f) ≫
          etaleBaseChangeSnd g V := by
    change (pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor V.hom) _ _ _) ≫
      pullback.snd (homFunctor (f ≫ g)) (homFunctor V.hom) = _
    exact pullback.lift_snd _ _ _
  simp only [Category.assoc]
  erw [hs, reassoc_of% hmap]
  erw [Category.assoc (homFunctor (pullback.fst P.hom f)) a.hom.unop.left
    (etaleBaseChangeSnd g V)]
  erw [reassoc_of% hfst]
  erw [← Category.assoc]
  have hnat : ofOverMap (yonedaEquiv (b.hom.unop.left ≫ etaleBaseChangeSnd f P)) =
      b.hom.unop.left ≫ etaleBaseChangeSnd f P := by
    exact yonedaEquiv.symm_apply_apply _
  calc
    _ = yonedaEquiv
        (ofOverMap (EtaleRingedTopos.schemeMap f P b) ≫
          (a.hom.unop.left ≫ etaleBaseChangeSnd g V)) := by
      erw [hnat]
      rfl
    _ = _ := (yonedaEquiv_naturality _ _).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The two successive geometric pullbacks agree with pullback along the composite.
The comparison is checked on the two actual atlas Kan projections. -/
theorem structureUnderlying_comp_directImageCompIso {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    EtaleRingedTopos.structureUnderlying g ≫
        (directImage g).map (EtaleRingedTopos.structureUnderlying f) ≫
        (directImageCompIso f g).hom.app (EtaleRingedTopos.structureTypes X) =
      EtaleRingedTopos.structureUnderlying (f ≫ g) := by
  haveI : IsIso ((directImageCompIso f g).inv.app (EtaleRingedTopos.structureTypes X)) :=
    ((directImageCompIso f g).app (EtaleRingedTopos.structureTypes X)).isIso_inv
  apply (cancel_mono ((directImageCompIso f g).inv.app
    (EtaleRingedTopos.structureTypes X))).1
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply extensionEvaluation_hom_ext Y
    ((directImage f).obj (EtaleRingedTopos.structureTypes X)) ((etaleBaseChange g).obj V.unop)
  intro a
  apply extensionEvaluation_hom_ext X (EtaleRingedTopos.structureTypes X)
    ((etaleBaseChange f).obj ((SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop))
  intro b
  have hg := structureUnderlying_evaluation g V.unop a
  have hf := structureUnderlying_evaluation f
    ((SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop) b
  let c : StructuredArrow (op ((etaleBaseChange (f ≫ g)).obj V.unop))
      (SpacesEtale.AtlasCharts.inclusion X).op :=
    StructuredArrow.mk (b.hom.unop ≫
      (directImageChartIso f ((SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop)).hom ≫
      (spacesEtalePullback f).map a.hom.unop ≫
      (directImageCompositeIso f g V.unop).inv).op
  have hfg := structureUnderlying_evaluation (f ≫ g) V.unop c
  change ((EtaleRingedTopos.structureUnderlying g).hom.app V ≫
      ((extension Y).map (EtaleRingedTopos.structureUnderlying f)).hom.app
        (op ((etaleBaseChange g).obj V.unop)) ≫
      extensionEvaluation Y ((directImage f).obj (EtaleRingedTopos.structureTypes X))
        a.hom.unop) ≫ extensionEvaluation X (EtaleRingedTopos.structureTypes X) b.hom.unop =
    ((EtaleRingedTopos.structureUnderlying (f ≫ g)).hom.app V ≫
      ((directImageCompIso f g).inv.app (EtaleRingedTopos.structureTypes X)).hom.app V ≫
      extensionEvaluation Y ((directImage f).obj (EtaleRingedTopos.structureTypes X))
        a.hom.unop) ≫ extensionEvaluation X (EtaleRingedTopos.structureTypes X) b.hom.unop
  simp only [Category.assoc]
  erw [reassoc_of% (extensionEvaluation_naturality Y
    (EtaleRingedTopos.structureUnderlying f) a.hom.unop), reassoc_of% hg, hf,
    directImageCompIso_inv_evaluation f g (EtaleRingedTopos.structureTypes X)
      V.unop a.hom.unop b.hom.unop, hfg]
  have h := directImageComposite_schemeMap f g V.unop a b
  have hk : (EtaleRingedTopos.schemeMap (f ≫ g) V.unop c).left.appTop =
      (EtaleRingedTopos.schemeMap g V.unop a).left.appTop ≫
        (EtaleRingedTopos.schemeMap f
          ((SmallEtale.AtlasCharts.inclusion Y).obj a.right.unop) b).left.appTop :=
    (congrArg (fun k ↦ k.left.appTop) h).trans (by rfl)
  ext x
  exact (congrArg (fun k ↦ k.hom x) hk).symm

set_option backward.isDefEq.respectTransparency false in
/-- Direct image along the identity of an algebraic space is canonically isomorphic
to the identity functor on its small étale sheaves. -/
def directImageIdIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    directImage (𝟙 X) ≅ 𝟭 (Sheaf (smallEtaleTopology X) (Type u)) := by
  let chartIso (U : smallEtaleSite X) :
      (etaleBaseChange (𝟙 X)).obj U ≅ (smallEtaleToSpaces X).obj U :=
    { hom := MorphismProperty.Over.homMk (etaleBaseChangeSnd (𝟙 X) U) (by
        change pullback.snd (𝟙 X.functorOfPoints) (homFunctor U.hom) ≫
          homFunctor U.hom = pullback.fst (𝟙 X.functorOfPoints) (homFunctor U.hom)
        simpa only [Category.comp_id] using
          (pullback.condition (f := 𝟙 X.functorOfPoints) (g := homFunctor U.hom)).symm)
      inv := MorphismProperty.Over.homMk
        (pullback.lift (f := homFunctor (𝟙 X)) (g := homFunctor U.hom)
          U.hom (𝟙 _) (by
            change homFunctor U.hom ≫ 𝟙 X.functorOfPoints =
              𝟙 (ofOver U.left).functorOfPoints ≫ homFunctor U.hom
            exact (Category.comp_id (obj := (Over S)ᵒᵖ ⥤ Type u) (homFunctor U.hom)).trans
              (Category.id_comp (obj := (Over S)ᵒᵖ ⥤ Type u) (homFunctor U.hom)).symm)) (by
            change (pullback.lift (f := 𝟙 X.functorOfPoints) (g := homFunctor U.hom)
              _ _ _) ≫ pullback.fst (𝟙 X.functorOfPoints) (homFunctor U.hom) = _
            exact pullback.lift_fst _ _ _)
      hom_inv_id := by
        apply MorphismProperty.Over.Hom.ext
        change pullback.snd (𝟙 X.functorOfPoints) (homFunctor U.hom) ≫
          pullback.lift (f := 𝟙 X.functorOfPoints) (g := homFunctor U.hom) _ _ _ = 𝟙 _
        apply pullback.hom_ext
        · simpa only [homFunctor, Category.assoc, pullback.lift_fst, Category.id_comp,
            Category.comp_id] using
            (pullback.condition (f := 𝟙 X.functorOfPoints) (g := homFunctor U.hom)).symm
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          exact Category.comp_id (obj := (Over S)ᵒᵖ ⥤ Type u)
            (pullback.snd (𝟙 X.functorOfPoints) (homFunctor U.hom))
      inv_hom_id := by
        apply MorphismProperty.Over.Hom.ext
        change (pullback.lift (f := 𝟙 X.functorOfPoints) (g := homFunctor U.hom) _ _ _) ≫
          pullback.snd (𝟙 X.functorOfPoints) (homFunctor U.hom) = 𝟙 _
        exact pullback.lift_snd _ _ _ }
  let chartNatIso : etaleBaseChange (𝟙 X) ≅ smallEtaleToSpaces X :=
    NatIso.ofComponents chartIso (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      change etaleBaseChangeMapNat (𝟙 X) h ≫
        pullback.snd (homFunctor (𝟙 X)) (homFunctor V.hom) =
          pullback.snd (homFunctor (𝟙 X)) (homFunctor U.hom) ≫ ofOverMap h.left
      simp only [etaleBaseChangeMapNat, pullback.lift_snd, homFunctor])
  let comparison := Functor.isoWhiskerLeft (extension X)
      (Functor.sheafPushforwardContinuousIso chartNatIso (Type u)
        (smallEtaleTopology X) (spacesEtaleTopology X)) ≪≫ extensionRestrictionIso X
  refine NatIso.ofComponents (fun Q ↦ ?_) ?_
  · let N := (extension X).obj Q
    exact
      { hom := ⟨{ app := fun U ↦ N.obj.map (chartIso U.unop).inv.op ≫
                    ((extensionRestrictionIso X).hom.app Q).hom.app U,
                  naturality := by
                    intro U V h
                    exact (comparison.hom.app Q).hom.naturality h }⟩
        inv := ⟨{ app := fun U ↦ ((extensionRestrictionIso X).inv.app Q).hom.app U ≫
                    N.obj.map (chartIso U.unop).hom.op,
                  naturality := by
                    intro U V h
                    exact (comparison.inv.app Q).hom.naturality h }⟩
        hom_inv_id := (comparison.app Q).hom_inv_id
        inv_hom_id := (comparison.app Q).inv_hom_id }
  · intro Q R h
    exact comparison.hom.naturality h

end EtaleTopos

namespace EtaleRingedTopos

universe uC vC uD vD w

set_option backward.isDefEq.respectTransparency false in
private theorem internalRingAdjunction_inverse_hom
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : MorphismOfTopoiIn.{uC, uD, vC, vD, w} J K)
    (R : Sheaf.InternalRing.RingObjects.{uC, vC, w} J) (T : Sheaf.InternalRing.RingObjects.{uD, vD, w} K)
    (m : R ⟶ F.internalRingDirectImage.obj T) :
    (((F.internalRingAdjunction.homEquiv R T).symm m).hom) =
      ((F.adjunction.homEquiv (Sheaf.InternalRing.RingObjects.carrier J R)
        (Sheaf.InternalRing.RingObjects.carrier K T)).symm m.hom) := by
  simp only [MorphismOfTopoiIn.internalRingAdjunction,
    CategoryTheory.Functor.mapRingOfFiniteProductsAdjunction,
    CategoryTheory.Functor.mapRingAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inverse-image comparison is the identity on underlying sheaves. -/
theorem ringInverseImageForgetIso_eq_refl {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (EtaleRingedTopos.topos f).ringInverseImageForgetIso = Iso.refl _ := by
  ext R U x
  simp [MorphismOfTopoiIn.ringInverseImageForgetIso,
    MorphismOfTopoiIn.internalRingInverseImageForgetIso,
    CategoryTheory.Functor.mapRingOfFiniteProductsForgetIso,
    Sheaf.InternalRing.toInternalForgetIso, Sheaf.InternalRing.fromInternalForgetIso]
  rfl

-- Keep normalization of the internal-ring conversion local to this proof.
set_option maxHeartbeats 300000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical inverse-image structure map is the mate of geometric pullback. -/
theorem underlyingMap_eq_structureUnderlying_mate {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (ringedToposHom f).underlyingMap =
      ((EtaleRingedTopos.topos f).adjunction.homEquiv _ _).symm
        (EtaleRingedTopos.structureUnderlying f) := by
  let m := RingedSite.ToposHom.Direct.internalMap.{u + 1, u, u + 1, u, u}
    (X := ringedSite X) (Y := ringedSite Y) (EtaleRingedTopos.topos f)
    (EtaleRingedTopos.ringPushforward f) (EtaleRingedTopos.forgetIso f)
    (EtaleRingedTopos.structureMap f) (structureSheafMap_isRingCompatible f)
  have hm : m.hom = EtaleRingedTopos.structureUnderlying f := by
    ext U x
    change (((EtaleRingedTopos.structureUnderlying f ≫
      (EtaleRingedTopos.forgetIso f).inv.app (structureSheaf X)) ≫
        (EtaleRingedTopos.forgetIso f).hom.app (structureSheaf X)).hom.app U) x = _
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  have hr : ringedToposHom f =
      RingedSite.ToposHom.ofDirectImage.{u + 1, u, u + 1, u, u}
        (X := ringedSite X) (Y := ringedSite Y) (EtaleRingedTopos.topos f)
        (EtaleRingedTopos.ringPushforward f) (EtaleRingedTopos.forgetIso f)
        (EtaleRingedTopos.structureMap f) (structureSheafMap_isRingCompatible f) := rfl
  simp only [hr]
  dsimp only [RingedSite.ToposHom.underlyingMap, RingedSite.ToposHom.ofDirectImage,
    RingedSite.ToposHom.Direct.inverseStructureMap, RingedSite.ToposHom.Direct.inverseMap]
  erw [ringInverseImageForgetIso_eq_refl f]
  ext U x
  change (((((EtaleRingedTopos.topos f).internalRingAdjunction.homEquiv _ _).symm m).hom).hom.app U) x = _
  erw [internalRingAdjunction_inverse_hom, hm]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Taking the direct-image mate recovers the geometric pullback of regular functions. -/
theorem underlyingDirectImageMap_eq_structureUnderlying {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (ringedToposHom f).underlyingDirectImageMap = EtaleRingedTopos.structureUnderlying f := by
  erw [RingedSite.ToposHom.underlyingDirectImageMap_eq_adjunct.{u + 1, u, u + 1, u, u}]
  erw [underlyingMap_eq_structureUnderlying_mate f]
  exact ((EtaleRingedTopos.topos f).adjunction.homEquiv _ _).apply_symm_apply _

end EtaleRingedTopos

namespace EtaleTopos

set_option backward.isDefEq.respectTransparency false in
/-- On the chosen atlas charts, extension followed by restriction uses the Kan counit. -/
theorem extensionRestrictionIso_hom_app_atlas {S : Scheme.{u}} (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u))
    (U : SmallEtale.AtlasCharts.Site X) :
    ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj U)) =
      ((EtaleTopos.spaceEquivalence X).counitIso.hom.app
        ((EtaleTopos.smallEquivalence X).functor.obj Q)).hom.app (op U) := by
  exact congrArg (fun α => α.hom.app (op U))
    (EtaleTopos.extensionRestrictionIso_map_hom X Q)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of regular functions along the identity agrees with the identity comparison. -/
theorem structureUnderlying_id_directImageIdIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    EtaleRingedTopos.structureUnderlying (𝟙 X) ≫
      (EtaleTopos.directImageIdIso X).hom.app (EtaleRingedTopos.structureTypes X) = 𝟙 _ := by
  apply (EtaleTopos.smallEquivalence X).functor.map_injective
  ext U x
  let b := (SmallEtale.AtlasCharts.inclusion X).obj U.unop
  let a : (smallEtaleToSpaces X).obj b ⟶ (etaleBaseChange (𝟙 X)).obj b :=
    MorphismProperty.Over.homMk
      (pullback.lift (f := homFunctor (𝟙 X)) (g := homFunctor b.hom)
        b.hom (𝟙 _) (by
          change homFunctor b.hom ≫ 𝟙 X.functorOfPoints =
            𝟙 (ofOver b.left).functorOfPoints ≫ homFunctor b.hom
          exact (Category.comp_id (obj := (Over S)ᵒᵖ ⥤ Type u) (homFunctor b.hom)).trans
            (Category.id_comp (obj := (Over S)ᵒᵖ ⥤ Type u) (homFunctor b.hom)).symm)) (by
        change (pullback.lift (f := 𝟙 X.functorOfPoints) (g := homFunctor b.hom) _ _ _) ≫
          pullback.fst (𝟙 X.functorOfPoints) (homFunctor b.hom) = _
        exact pullback.lift_fst _ _ _)
  change (((EtaleRingedTopos.structureUnderlying (𝟙 X)).hom.app (op b) ≫
    ((EtaleTopos.extension X).obj (EtaleRingedTopos.structureTypes X)).obj.map a.op ≫
    ((EtaleTopos.extensionRestrictionIso X).hom.app
      (EtaleRingedTopos.structureTypes X)).hom.app (op b)) x) = x
  rw [extensionRestrictionIso_hom_app_atlas X _ U.unop]
  let I := (SpacesEtale.AtlasCharts.inclusion X).op
  let P := ((EtaleTopos.smallEquivalence X).functor.obj (EtaleRingedTopos.structureTypes X)).obj
  have hc : ((EtaleTopos.spaceEquivalence X).counitIso.hom.app
      ((EtaleTopos.smallEquivalence X).functor.obj (EtaleRingedTopos.structureTypes X))).hom =
        I.ranCounit.app P := by
    letI : (SpacesEtale.AtlasCharts.inclusion X).IsDenseSubsite
        (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X) :=
      SpacesEtale.AtlasCharts.dense X
    change (((SpacesEtale.AtlasCharts.inclusion X).sheafAdjunctionCocontinuous (Type u)
      (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)).counit.app
        ((EtaleTopos.smallEquivalence X).functor.obj (EtaleRingedTopos.structureTypes X))).hom = _
    rw [CategoryTheory.Functor.sheafAdjunctionCocontinuous_counit_app_hom, CategoryTheory.Functor.ranAdjunction_counit]
  rw [hc]
  change ((limit.lift _ (EtaleRingedTopos.structureCone (𝟙 X) b) ≫
    (I.ranObjObjIsoLimit P (op ((etaleBaseChange (𝟙 X)).obj b))).inv ≫
    (I.ran.obj P).map a.op ≫ (I.ranCounit.app P).app U) x) = x
  erw [CategoryTheory.Functor.ranObjObjIsoLimit_inv_π I P _ (StructuredArrow.mk (Y := U) a.op)]
  erw [limit.lift_π]
  simp [EtaleRingedTopos.structureCone, EtaleRingedTopos.schemeMap, a,
    etaleBaseChangeSnd, etaleBaseChangeSndNat, homFunctor]
  rfl

end EtaleTopos

set_option backward.isDefEq.respectTransparency false in
/-- The identity ringed-topos morphism acts identically on the underlying structure sheaf. -/
theorem ringedToposId_underlyingDirectImageMap {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (RingedSite.ToposHom.id.{u + 1, u, u} (ringedSite X)).underlyingDirectImageMap =
      𝟙 (EtaleRingedTopos.structureTypes X) := by
  erw [RingedSite.ToposHom.underlyingDirectImageMap_eq_adjunct.{u + 1, u, u + 1, u, u}]
  ext U x
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The canonical ringed-topos morphism of a composite is canonically isomorphic
to the composite of the canonical ringed-topos morphisms. -/
def ringedToposHomCompIso {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u}
      (RingedSite.ToposHom.comp.{u + 1, u, u + 1, u, u + 1, u, u} (ringedToposHom f) (ringedToposHom g))
      (ringedToposHom (f ≫ g)) where
  homIso := EtaleTopos.directImageCompIso f g
  comm := by
    have h :
        (RingedSite.ToposHom.comp.{u + 1, u, u + 1, u, u + 1, u, u} (ringedToposHom f) (ringedToposHom g)).underlyingDirectImageMap ≫
          (EtaleTopos.directImageCompIso f g).hom.app (EtaleRingedTopos.structureTypes X) =
        (ringedToposHom (f ≫ g)).underlyingDirectImageMap := by
      erw [RingedSite.ToposHom.underlyingDirectImageMap_comp.{u + 1, u, u + 1, u, u + 1, u, u} (ringedToposHom f) (ringedToposHom g),
        EtaleRingedTopos.underlyingDirectImageMap_eq_structureUnderlying g,
        EtaleRingedTopos.underlyingDirectImageMap_eq_structureUnderlying f,
        EtaleRingedTopos.underlyingDirectImageMap_eq_structureUnderlying (f ≫ g)]
      exact EtaleTopos.structureUnderlying_comp_directImageCompIso f g
    exact RingedSite.ToposHom.TwoMorphism.comm_of_underlying.{u + 1, u, u + 1, u, u}
      (f := RingedSite.ToposHom.comp.{u + 1, u, u + 1, u, u + 1, u, u} (ringedToposHom f) (ringedToposHom g))
      (g := ringedToposHom (f ≫ g)) (EtaleTopos.directImageCompIso f g).hom h

set_option backward.isDefEq.respectTransparency false in
/-- The canonical ringed-topos morphism associated to an identity is canonically
isomorphic to the identity ringed-topos morphism. -/
def ringedToposHomIdIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u} (ringedToposHom (𝟙 X))
      (RingedSite.ToposHom.id (ringedSite X)) where
  homIso := EtaleTopos.directImageIdIso X
  comm := by
    apply (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map_injective
    apply (cancel_mono ((RingedSite.ToposHom.id.{u + 1, u, u} (ringedSite X)).toTopos.ringDirectImageForgetIso.hom.app
      (structureSheaf X))).1
    erw [CategoryTheory.Functor.map_comp, Category.assoc]
    have hn := MorphismOfTopoiIn.ringDirectImageNatTrans_forget
      (f := (ringedToposHom (𝟙 X)).toTopos)
      (g := (RingedSite.ToposHom.id.{u + 1, u, u} (ringedSite X)).toTopos)
      (EtaleTopos.directImageIdIso X).hom (structureSheaf X)
    erw [← hn]
    change (ringedToposHom (𝟙 X)).underlyingDirectImageMap ≫
      (EtaleTopos.directImageIdIso X).hom.app (EtaleRingedTopos.structureTypes X) =
        (RingedSite.ToposHom.id.{u + 1, u, u} (ringedSite X)).underlyingDirectImageMap
    erw [EtaleRingedTopos.underlyingDirectImageMap_eq_structureUnderlying, ringedToposId_underlyingDirectImageMap]
    exact EtaleTopos.structureUnderlying_id_directImageIdIso X

end AlgebraicGeometry.AlgebraicSpace
