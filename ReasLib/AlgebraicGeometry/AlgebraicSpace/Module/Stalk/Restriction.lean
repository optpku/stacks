module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction

/-!
# Stalks of étale restriction of modules on algebraic spaces

Restriction along an étale morphism identifies module stalks at a geometric point and its
image, with scalar transport along the canonical map of étale local rings.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.GeometricPoint
open ModuleCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U X : AlgebraicSpace S}

/-- Underlying additive presheaf of étale restriction is postcomposition of the original
additive presheaf, via `restrictAppIso`. -/
def restrictPresheafAddIso (j : U ⟶ X) [Etale j] (F : X.Modules) :
    (restrict F j).val.presheaf ≅ (etaleRestriction j).op ⋙ F.val.presheaf :=
  NatIso.ofComponents
    (fun V ↦ (forget₂ (ModuleCat _) AddCommGrpCat.{u}).mapIso (restrictAppIso F j V.unop))
    (by
      intro V W f
      ext x
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Additive identity-on-sections comparison of restriction stalks, sending the germ of a
restricted section over `V` to the germ of the same section over the postcomposed
neighbourhood of `ubar.map j`. -/
def restrictStalkAddHom (j : U ⟶ X) [Etale j] (F : X.Modules) (ubar : GeometricPoint U) :
    (toSmallEtalePoint ubar).presheafFiber.obj (restrict F j).val.presheaf ⟶
      (toSmallEtalePoint (ubar.map j)).presheafFiber.obj F.val.presheaf :=
  (toSmallEtalePoint ubar).presheafFiberDesc
    (fun V l ↦
      (restrictPresheafAddIso j F).hom.app (op V) ≫
        (toSmallEtalePoint (ubar.map j)).toPresheafFiber ((etaleRestriction j).obj V)
          (restrictPostcomposeLift j ubar l) F.val.presheaf)
    (by
      intro V W f l
      rw [← Category.assoc, (restrictPresheafAddIso j F).hom.naturality f.op]
      simp only [Functor.comp_map, Functor.op_map, Category.assoc]
      rw [(toSmallEtalePoint (ubar.map j)).toPresheafFiber_w]
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Additive inverse comparison, obtained by descending along the scheme projection of the
represented atlas refinement. -/
def restrictStalkAddInv (j : U ⟶ X) [Etale j] (F : X.Modules) (ubar : GeometricPoint U) :
    (toSmallEtalePoint (ubar.map j)).presheafFiber.obj F.val.presheaf ⟶
      (toSmallEtalePoint ubar).presheafFiber.obj (restrict F j).val.presheaf :=
  (toSmallEtalePoint (ubar.map j)).presheafFiberDesc
    (fun W l ↦
      F.val.presheaf.map (op (restrictRefinementHom j W)) ≫
        (restrictPresheafAddIso j F).inv.app
            (op (restrictRefinementObj j W)) ≫
          (toSmallEtalePoint ubar).toPresheafFiber
            (restrictRefinementObj j W)
            (restrictRefinementLift j ubar l) (restrict F j).val.presheaf)
    (by
      intro V W f l
      let hrep := Functor.relativelyRepresentable.of_diag X.representableDiagonal
        ((SmallEtale.AtlasCharts.atlasObject U).hom ≫ j)
      have hcone : hrep.fst V.hom ≫
          ((SmallEtale.AtlasCharts.atlasObject U).hom ≫ j) =
          yoneda.map (hrep.snd V.hom ≫ f.left) ≫ W.hom := by
        rw [Functor.map_comp, Category.assoc]
        change _ = yoneda.map (hrep.snd V.hom) ≫
          ((ofOverFunctor S).map f.left ≫ W.hom)
        erw [smallEtaleSite.w f]
        exact hrep.w V.hom
      let a : restrictRefinementOver j V ⟶ restrictRefinementOver j W :=
        hrep.lift (hrep.fst V.hom) (hrep.snd V.hom ≫ f.left) hcone
      have ha : yoneda.map a ≫ hrep.fst W.hom = hrep.fst V.hom :=
        hrep.lift_fst _ _ _
      have hb : a ≫ hrep.snd W.hom = hrep.snd V.hom ≫ f.left :=
        hrep.lift_snd _ _ _
      let g : restrictRefinementObj j V ⟶ restrictRefinementObj j W :=
        MorphismProperty.CostructuredArrow.homMk a trivial (by
          change yoneda.map a ≫
            (hrep.fst W.hom ≫ (SmallEtale.AtlasCharts.atlasObject U).hom) =
              hrep.fst V.hom ≫ (SmallEtale.AtlasCharts.atlasObject U).hom
          rw [← Category.assoc, ha])
      have hg : OverLift.map g (restrictRefinementLift j ubar l) =
          restrictRefinementLift j ubar (OverLift.map f l) := by
        have h : (restrictRefinementLift j ubar l).hom ≫ a =
            (restrictRefinementLift j ubar (OverLift.map f l)).hom := by
          apply hrep.hom_ext
          · change yoneda.map (restrictRefinementPoint j ubar l ≫ a) ≫
              hrep.fst W.hom =
                yoneda.map (restrictRefinementPoint j ubar (OverLift.map f l)) ≫ hrep.fst W.hom
            simp only [Functor.map_comp, Category.assoc, ha]
            dsimp only [restrictRefinementPoint]
            rw [hrep.lift_fst, hrep.lift_fst]
          · change (restrictRefinementPoint j ubar l ≫ a) ≫ hrep.snd W.hom =
              restrictRefinementPoint j ubar (OverLift.map f l) ≫ hrep.snd W.hom
            rw [Category.assoc, hb]
            dsimp only [restrictRefinementPoint]
            rw [← Category.assoc, hrep.lift_snd, hrep.lift_snd]
            rfl
        apply (show Function.Injective
          (fun t : OverLift ubar (restrictRefinementObj j W) ↦ t.hom) from by
            rintro ⟨_, _⟩ ⟨_, _⟩ h
            cases h
            rfl)
        exact h
      have hp : (etaleRestriction j).map g ≫ restrictRefinementHom j W =
          restrictRefinementHom j V ≫ f := by
        apply MorphismProperty.CostructuredArrow.Hom.ext
        exact hb
      have hp' : f.op ≫ (restrictRefinementHom j V).op =
          (restrictRefinementHom j W).op ≫ ((etaleRestriction j).map g).op :=
        congrArg Quiver.Hom.op hp.symm
      rw [← Functor.map_comp_assoc]
      erw [hp', Functor.map_comp]
      simp only [Category.assoc]
      erw [(restrictPresheafAddIso j F).inv.naturality_assoc g.op]
      erw [(toSmallEtalePoint ubar).toPresheafFiber_w]
      change _ = F.val.presheaf.map (op (restrictRefinementHom j W)) ≫
        (restrictPresheafAddIso j F).inv.app (op (restrictRefinementObj j W)) ≫
          (toSmallEtalePoint ubar).toPresheafFiber (restrictRefinementObj j W)
            (restrictRefinementLift j ubar (OverLift.map f l)) (restrict F j).val.presheaf
      exact congrArg (fun t : OverLift ubar (restrictRefinementObj j W) ↦
        F.val.presheaf.map (op (restrictRefinementHom j W)) ≫
          (restrictPresheafAddIso j F).inv.app (op (restrictRefinementObj j W)) ≫
            (toSmallEtalePoint ubar).toPresheafFiber (restrictRefinementObj j W) t
              (restrict F j).val.presheaf) hg)

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a section to the pointed refinement and then postcomposing preserves its germ. -/
theorem restrictStalkAddInv_hom (j : U ⟶ X) [Etale j] (F : X.Modules)
    (ubar : GeometricPoint U) :
    restrictStalkAddInv j F ubar ≫ restrictStalkAddHom j F ubar = 𝟙 _ := by
  apply (toSmallEtalePoint (ubar.map j)).presheafFiber_hom_ext
  intro W l
  simp only [restrictStalkAddInv, restrictStalkAddHom,
    CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
    CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
    Category.comp_id, Category.assoc]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  erw [(toSmallEtalePoint (ubar.map j)).toPresheafFiber_w]
  change (toSmallEtalePoint (ubar.map j)).toPresheafFiber W
      (OverLift.map (restrictRefinementHom j W)
        (restrictPostcomposeLift j ubar (restrictRefinementLift j ubar l))) F.val.presheaf = _
  rw [restrictRefinementHom_lift]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction followed by the refinement comparison preserves germs on a common
atlas refinement over the domain space. -/
theorem restrictStalkAddHom_inv (j : U ⟶ X) [Etale j] (F : X.Modules) (ubar : GeometricPoint U) :
    restrictStalkAddHom j F ubar ≫ restrictStalkAddInv j F ubar = 𝟙 _ := by
  apply (toSmallEtalePoint ubar).presheafFiber_hom_ext
  intro V l
  let W := (etaleRestriction j).obj V
  let lp := restrictPostcomposeLift j ubar l
  let l₀ : OverLift (ubar.map (𝟙 U)) V := OverLift.of l.hom (by
    change ofOverMap l.hom ≫ V.hom = ubar.hom ≫ 𝟙 U
    simpa using l.fac)
  let R := restrictRefinementObj (𝟙 U) V
  let n := restrictRefinementLift (𝟙 U) ubar l₀
  let hU := Functor.relativelyRepresentable.of_diag U.representableDiagonal
    ((SmallEtale.AtlasCharts.atlasObject U).hom ≫ 𝟙 U)
  let hX := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    ((SmallEtale.AtlasCharts.atlasObject U).hom ≫ j)
  have hw : yoneda.map (hU.snd V.hom) ≫ V.hom =
      hU.fst V.hom ≫ (SmallEtale.AtlasCharts.atlasObject U).hom := by
    exact (hU.w V.hom).symm.trans
      (congrArg
        (fun t : ofOver (SmallEtale.AtlasCharts.atlasOver U) ⟶ U ↦
          (show ofOver (hU.pullback V.hom) ⟶
            ofOver (SmallEtale.AtlasCharts.atlasOver U) from hU.fst V.hom) ≫ t)
        (Category.comp_id (SmallEtale.AtlasCharts.atlasObject U).hom))
  let g : R ⟶ V := MorphismProperty.CostructuredArrow.homMk (hU.snd V.hom) trivial hw
  have hg : OverLift.map g n = l := by
    have h : n.hom ≫ g.left = l.hom := by
      exact hU.lift_snd _ _ _
    apply (show Function.Injective (fun t : OverLift ubar V ↦ t.hom) from by
      rintro ⟨_, _⟩ ⟨_, _⟩ e
      cases e
      rfl)
    exact h
  have hc : hU.fst V.hom ≫ ((SmallEtale.AtlasCharts.atlasObject U).hom ≫ j) =
      yoneda.map (hU.snd V.hom) ≫ W.hom := by
    change _ = yoneda.map (hU.snd V.hom) ≫ (V.hom ≫ j)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t : yoneda.obj (hU.pullback V.hom) ⟶ U.functorOfPoints ↦
        t ≫ j) hw.symm).trans (Category.assoc _ _ _))
  let a := hX.lift (hU.fst V.hom) (hU.snd V.hom) hc
  have ha : yoneda.map a ≫ hX.fst W.hom = hU.fst V.hom := hX.lift_fst _ _ _
  have hb : a ≫ hX.snd W.hom = hU.snd V.hom := hX.lift_snd _ _ _
  let k : R ⟶ restrictRefinementObj j W :=
    MorphismProperty.CostructuredArrow.homMk a trivial (by
      change yoneda.map a ≫
        (hX.fst W.hom ≫ (SmallEtale.AtlasCharts.atlasObject U).hom) =
          hU.fst V.hom ≫ (SmallEtale.AtlasCharts.atlasObject U).hom
      rw [← Category.assoc, ha])
  have hk : OverLift.map k n = restrictRefinementLift j ubar lp := by
    have h : n.hom ≫ a = (restrictRefinementLift j ubar lp).hom := by
      apply hX.hom_ext
      · change yoneda.map (restrictRefinementPoint (𝟙 U) ubar l₀ ≫ a) ≫ hX.fst W.hom =
          yoneda.map (restrictRefinementPoint j ubar lp) ≫ hX.fst W.hom
        simp only [Functor.map_comp, Category.assoc, ha]
        dsimp only [restrictRefinementPoint]
        rw [hU.lift_fst, hX.lift_fst]
      · change (restrictRefinementPoint (𝟙 U) ubar l₀ ≫ a) ≫ hX.snd W.hom =
          restrictRefinementPoint j ubar lp ≫ hX.snd W.hom
        rw [Category.assoc, hb]
        dsimp only [restrictRefinementPoint]
        rw [hU.lift_snd, hX.lift_snd]
        rfl
    apply (show Function.Injective
      (fun t : OverLift ubar (restrictRefinementObj j W) ↦ t.hom) from by
        rintro ⟨_, _⟩ ⟨_, _⟩ e
        cases e
        rfl)
    exact h
  have hp : (etaleRestriction j).map k ≫ restrictRefinementHom j W =
      (etaleRestriction j).map g := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact hb
  simp only [restrictStalkAddHom, restrictStalkAddInv,
    CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
    CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
    Category.comp_id, Category.assoc]
  change (restrictPresheafAddIso j F).hom.app (op V) ≫
    F.val.presheaf.map (op (restrictRefinementHom j W)) ≫
      (restrictPresheafAddIso j F).inv.app (op (restrictRefinementObj j W)) ≫
        (toSmallEtalePoint ubar).toPresheafFiber (restrictRefinementObj j W)
          (restrictRefinementLift j ubar lp) (restrict F j).val.presheaf = _
  rw [← hk]
  erw [← (toSmallEtalePoint ubar).toPresheafFiber_w k n]
  erw [← (restrictPresheafAddIso j F).inv.naturality_assoc k.op]
  simp only [Functor.comp_map, Functor.op_map]
  rw [← Functor.map_comp_assoc]
  have hp' : (restrictRefinementHom j W).op ≫ ((etaleRestriction j).map k).op =
      ((etaleRestriction j).map g).op := congrArg Quiver.Hom.op hp
  erw [hp']
  erw [← (restrictPresheafAddIso j F).hom.naturality_assoc g.op]
  simp only [Iso.hom_inv_id_app_assoc]
  erw [(toSmallEtalePoint ubar).toPresheafFiber_w]
  change (toSmallEtalePoint ubar).toPresheafFiber V (OverLift.map g n)
    (restrict F j).val.presheaf = _
  exact congrArg (fun t : OverLift ubar V ↦
    (toSmallEtalePoint ubar).toPresheafFiber V t (restrict F j).val.presheaf) hg

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The identity-on-sections comparison respects the scalar action on stalks. -/
theorem restrictStalkAddHom_smul (j : U ⟶ X) [Etale j] (F : X.Modules) (ubar : GeometricPoint U) :
    ∀ r : etaleLocalRing U ubar,
      restrictStalkAddHom j F ubar ≫
          ((restrictScalars (etaleLocalRingHom j ubar)).obj
            (stalkModuleCat (ubar.map j) F)).smul r =
        (stalkModuleCat ubar (restrict F j)).smul r ≫ restrictStalkAddHom j F ubar := by
  intro r
  ext m
  obtain ⟨⟨⟨V, l⟩⟩, a, x, rfl, rfl⟩ :=
    PresheafOfModules.ModuleColimit.jointly_surjective₂
      (M := (PresheafOfModules.pushforward₀
        (CategoryOfElements.π (toSmallEtalePoint ubar).fiber) (structureSheaf U).obj).obj
          (restrict F j).val)
      (hcR := (toSmallEtalePoint ubar).isColimitPresheafFiberCocone (structureSheaf U).obj)
      (hcM := (toSmallEtalePoint ubar).isColimitPresheafFiberCocone
        (restrict F j).val.presheaf) r m
  have hm (y : (restrict F j).val.obj (op V)) :
      restrictStalkAddHom j F ubar
          ((toSmallEtalePoint ubar).toPresheafFiber V l (restrict F j).val.presheaf y) =
        (toSmallEtalePoint (ubar.map j)).toPresheafFiber ((etaleRestriction j).obj V)
          (restrictPostcomposeLift j ubar l) F.val.presheaf y := by
    exact ConcreteCategory.congr_hom
      ((toSmallEtalePoint ubar).toPresheafFiber_presheafFiberDesc
        (A := AddCommGrpCat.{u}) (P := (restrict F j).val.presheaf) _ _ V l) y
  have hr (b : (structureSheaf U).obj.obj (op V)) :
      etaleLocalRingHom j ubar
          ((toSmallEtalePoint ubar).toPresheafFiber V l (structureSheaf U).obj b) =
        (toSmallEtalePoint (ubar.map j)).toPresheafFiber ((etaleRestriction j).obj V)
          (restrictPostcomposeLift j ubar l) (structureSheaf X).obj b := by
    exact ConcreteCategory.congr_hom
      ((toSmallEtalePoint ubar).toPresheafFiber_presheafFiberDesc _ _ V l) b
  change
    @SMul.smul (etaleLocalRing X (ubar.map j)) (stalkModuleCat (ubar.map j) F) inferInstance
      (etaleLocalRingHom j ubar
        ((toSmallEtalePoint ubar).toPresheafFiber V l (structureSheaf U).obj a))
      (restrictStalkAddHom j F ubar
        ((toSmallEtalePoint ubar).toPresheafFiber V l (restrict F j).val.presheaf x)) =
    restrictStalkAddHom j F ubar
      (@SMul.smul (etaleLocalRing U ubar) (stalkModuleCat ubar (restrict F j)) inferInstance
        ((toSmallEtalePoint ubar).toPresheafFiber V l (structureSheaf U).obj a)
        ((toSmallEtalePoint ubar).toPresheafFiber V l (restrict F j).val.presheaf x))
  have hs := PresheafOfModules.ModuleColimit.smul_eq
    (M := (PresheafOfModules.pushforward₀
      (CategoryOfElements.π (toSmallEtalePoint ubar).fiber) (structureSheaf U).obj).obj
        (restrict F j).val)
    ((toSmallEtalePoint ubar).isColimitPresheafFiberCocone (structureSheaf U).obj)
    ((toSmallEtalePoint ubar).isColimitPresheafFiberCocone (restrict F j).val.presheaf)
    (U := op ⟨V, l⟩) a x
  have ht := PresheafOfModules.ModuleColimit.smul_eq
    (M := (PresheafOfModules.pushforward₀
      (CategoryOfElements.π (toSmallEtalePoint (ubar.map j)).fiber) (structureSheaf X).obj).obj
        F.val)
    ((toSmallEtalePoint (ubar.map j)).isColimitPresheafFiberCocone (structureSheaf X).obj)
    ((toSmallEtalePoint (ubar.map j)).isColimitPresheafFiberCocone F.val.presheaf)
    (U := op ⟨(etaleRestriction j).obj V, restrictPostcomposeLift j ubar l⟩) a x
  rw [hm, hr]
  exact ht.trans ((hm (a • x)).symm.trans
    (congrArg (fun y ↦ restrictStalkAddHom j F ubar y) hs.symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Additive identification of the étale restriction stalk with the ambient stalk. -/
def restrictStalkAddIso (j : U ⟶ X) [Etale j] (F : X.Modules) (ubar : GeometricPoint U) :
    (forget₂ (ModuleCat (etaleLocalRing U ubar)) AddCommGrpCat.{u}).obj
      (stalkModuleCat ubar (restrict F j)) ≅
      (forget₂ (ModuleCat (etaleLocalRing X (ubar.map j))) AddCommGrpCat.{u}).obj
        (stalkModuleCat (ubar.map j) F) where
  hom := restrictStalkAddHom j F ubar
  inv := restrictStalkAddInv j F ubar
  hom_inv_id := restrictStalkAddHom_inv j F ubar
  inv_hom_id := restrictStalkAddInv_hom j F ubar

set_option backward.isDefEq.respectTransparency false in
/-- The inverse additive comparison is linear by cancellation with the forward comparison. -/
theorem restrictStalkAddInv_smul (j : U ⟶ X) [Etale j] (F : X.Modules) (ubar : GeometricPoint U) :
    ∀ r : etaleLocalRing U ubar,
      (restrictStalkAddIso j F ubar).inv ≫ (stalkModuleCat ubar (restrict F j)).smul r =
        ((restrictScalars (etaleLocalRingHom j ubar)).obj
          (stalkModuleCat (ubar.map j) F)).smul r ≫ (restrictStalkAddIso j F ubar).inv := by
  intro r
  apply (cancel_epi (restrictStalkAddIso j F ubar).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  erw [restrictStalkAddHom_smul j F ubar r]
  change (stalkModuleCat ubar (restrict F j)).smul r =
    (stalkModuleCat ubar (restrict F j)).smul r ≫
      (restrictStalkAddHom j F ubar ≫ restrictStalkAddInv j F ubar)
  rw [restrictStalkAddHom_inv]
  exact (Category.comp_id ((stalkModuleCat ubar (restrict F j)).smul r)).symm

/-- Canonical identification `(restrict F j)_{ubar} ≅ F_{ubar.map j}` as modules over
`𝒪_{U, ubar}`, after transporting scalars along `etaleLocalRingHom`. -/
def restrictStalkIso (j : U ⟶ X) [Etale j] (F : X.Modules) (ubar : GeometricPoint U) :
    stalkModuleCat ubar (restrict F j) ≅
      (restrictScalars (etaleLocalRingHom j ubar)).obj (stalkModuleCat (ubar.map j) F) where
  hom := homMk (restrictStalkAddIso j F ubar).hom (restrictStalkAddHom_smul j F ubar)
  inv := homMk (restrictStalkAddIso j F ubar).inv (restrictStalkAddInv_smul j F ubar)
  hom_inv_id := by
    apply (forget₂ (ModuleCat (etaleLocalRing U ubar)) AddCommGrpCat).map_injective
    change (restrictStalkAddIso j F ubar).hom ≫ (restrictStalkAddIso j F ubar).inv = 𝟙 _
    exact (restrictStalkAddIso j F ubar).hom_inv_id
  inv_hom_id := by
    apply (forget₂ (ModuleCat (etaleLocalRing U ubar)) AddCommGrpCat).map_injective
    change (restrictStalkAddIso j F ubar).inv ≫ (restrictStalkAddIso j F ubar).hom = 𝟙 _
    exact (restrictStalkAddIso j F ubar).inv_hom_id

/-- The forward map of `restrictStalkIso` forgets to the additive comparison. -/
theorem restrictStalkIso_hom (j : U ⟶ X) [Etale j] (F : X.Modules)
    (ubar : GeometricPoint U) :
    (forget₂ (ModuleCat (etaleLocalRing U ubar)) AddCommGrpCat.{u}).map
        (restrictStalkIso j F ubar).hom =
      (restrictStalkAddIso j F ubar).hom :=
  rfl

/-- The inverse map of `restrictStalkIso` forgets to the inverse additive comparison. -/
theorem restrictStalkIso_inv (j : U ⟶ X) [Etale j] (F : X.Modules)
    (ubar : GeometricPoint U) :
    (forget₂ (ModuleCat (etaleLocalRing U ubar)) AddCommGrpCat.{u}).map
        (restrictStalkIso j F ubar).inv =
      (restrictStalkAddIso j F ubar).inv :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Germs of restricted sections map to germs of the same sections on the postcomposed étale
neighbourhood. -/
theorem restrictStalkIso_germ (j : U ⟶ X) [Etale j] (F : X.Modules)
    (ubar : GeometricPoint U) (V : smallEtaleSite U) (l : OverLift ubar V) :
    (toSmallEtalePoint ubar).toPresheafFiber V l (restrict F j).val.presheaf ≫
        (restrictStalkAddIso j F ubar).hom =
      (restrictPresheafAddIso j F).hom.app (op V) ≫
        (toSmallEtalePoint (ubar.map j)).toPresheafFiber ((etaleRestriction j).obj V)
          (restrictPostcomposeLift j ubar l) F.val.presheaf := by
  exact (toSmallEtalePoint ubar).toPresheafFiber_presheafFiberDesc (A := AddCommGrpCat.{u}) _ _ V l

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- `restrictStalkIso` is natural in the module sheaf. -/
theorem restrictStalkIso_natural (j : U ⟶ X) [Etale j] {F G : X.Modules}
    (φ : F ⟶ G) (ubar : GeometricPoint U) :
    ((toSmallEtalePoint ubar).sheafModuleStalkFunctor (structureSheaf U)).map
          ((restrictFunctor j).map φ) ≫
        (restrictStalkIso j G ubar).hom =
      (restrictStalkIso j F ubar).hom ≫
        (restrictScalars (etaleLocalRingHom j ubar)).map
          (((toSmallEtalePoint (ubar.map j)).sheafModuleStalkFunctor (structureSheaf X)).map φ) := by
  apply (forget₂ (ModuleCat (etaleLocalRing U ubar)) AddCommGrpCat).map_injective
  change (toSmallEtalePoint ubar).presheafFiber.map
      ((PresheafOfModules.toPresheaf (structureSheaf U).obj).map
        ((restrictFunctor j).map φ).val) ≫ restrictStalkAddHom j G ubar =
    restrictStalkAddHom j F ubar ≫
      (toSmallEtalePoint (ubar.map j)).presheafFiber.map
        ((PresheafOfModules.toPresheaf (structureSheaf X).obj).map φ.val)
  apply (toSmallEtalePoint ubar).presheafFiber_hom_ext
  intro V l
  rw [← Category.assoc, (toSmallEtalePoint ubar).toPresheafFiber_naturality]
  change ((PresheafOfModules.toPresheaf (structureSheaf U).obj).map
      ((restrictFunctor j).map φ).val).app (op V) ≫
      ((toSmallEtalePoint ubar).toPresheafFiber V l (restrict G j).val.presheaf ≫
        (restrictStalkAddIso j G ubar).hom) =
    (toSmallEtalePoint ubar).toPresheafFiber V l (restrict F j).val.presheaf ≫
      ((restrictStalkAddIso j F ubar).hom ≫
        (toSmallEtalePoint (ubar.map j)).presheafFiber.map
          ((PresheafOfModules.toPresheaf (structureSheaf X).obj).map φ.val))
  rw [restrictStalkIso_germ]
  conv_rhs => rw [← Category.assoc, restrictStalkIso_germ]
  simp only [Category.assoc]
  rw [(toSmallEtalePoint (ubar.map j)).toPresheafFiber_naturality]
  simp only [← Category.assoc]
  rfl

/-- Functorial form of `restrictStalkIso`, as a natural isomorphism of stalk functors. -/
def restrictStalkNatIso (j : U ⟶ X) [Etale j] (ubar : GeometricPoint U) :
    restrictFunctor j ⋙ (toSmallEtalePoint ubar).sheafModuleStalkFunctor (structureSheaf U) ≅
      (toSmallEtalePoint (ubar.map j)).sheafModuleStalkFunctor (structureSheaf X) ⋙
        restrictScalars (etaleLocalRingHom j ubar) :=
  NatIso.ofComponents (fun F ↦ restrictStalkIso j F ubar)
    (fun φ ↦ restrictStalkIso_natural j φ ubar)

/-- Components of `restrictStalkNatIso` are `restrictStalkIso`. -/
theorem restrictStalkNatIso_app (j : U ⟶ X) [Etale j] (ubar : GeometricPoint U)
    (F : X.Modules) :
    (restrictStalkNatIso j ubar).app F = restrictStalkIso j F ubar :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Modules
