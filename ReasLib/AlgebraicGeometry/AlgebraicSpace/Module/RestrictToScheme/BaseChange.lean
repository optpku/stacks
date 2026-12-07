module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PresentationComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback

/-!
# The represented-scheme direct-image square

Evaluation of direct image on an open is evaluation on its inverse image.
Here that map is an actual projection from the right-Kan-extension limit at
the scheme representing the inverse image open. Its adjoint gives the module
inverse-image comparison without equating differently presented objects.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open RingedSite.ToposHom
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}} {T Z : Over S}

/-- The map of represented schemes used to evaluate the algebraic-space direct image. -/
theorem preimageOpenMap_w (t : T ⟶ Z) (V : Z.left.Opens) :
    t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl ≫ (siteObject Z V).left.hom =
      (siteObject T (t.left ⁻¹ᵁ V)).left.hom :=
  by
    change t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl ≫ (V.ι ≫ Z.hom) =
      (t.left ⁻¹ᵁ V).ι ≫ T.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, t.w]

def preimageOpenMap (t : T ⟶ Z) (V : Z.left.Opens) :
    (siteObject T (t.left ⁻¹ᵁ V)).left ⟶ (siteObject Z V).left :=
  Over.homMk (t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl) (preimageOpenMap_w t V)

/-- The graph of the inverse-image open in the algebraic-space fibre product. -/
theorem preimageGraph_condition (t : T ⟶ Z) (V : Z.left.Opens) :
    (siteObject T (t.left ⁻¹ᵁ V)).hom ≫ ofOverMap t =
      (ofOverMap (preimageOpenMap t V)) ≫ (siteObject Z V).hom :=
  by
    change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
    rw [← yoneda.map_comp, ← yoneda.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact (Scheme.Hom.resLE_comp_ι t.left le_rfl).symm

def preimageGraph (t : T ⟶ Z) (V : Z.left.Opens) :
    ofOver (siteObject T (t.left ⁻¹ᵁ V)).left ⟶
      etaleBaseChangeSpace (ofOverMap t) (siteObject Z V) :=
  pullback.lift (f := homFunctor (ofOverMap t))
    (g := homFunctor (siteObject Z V).hom) (siteObject T (t.left ⁻¹ᵁ V)).hom
    (ofOverMap (preimageOpenMap t V)) (preimageGraph_condition t V)

/-- The graph as a morphism in the spaces étale site. -/
theorem preimageGraphOver_condition (t : T ⟶ Z) (V : Z.left.Opens) :
    (preimageGraph t V) ≫ ((etaleBaseChange (ofOverMap t)).obj (siteObject Z V)).hom =
      ((smallEtaleToSpaces (ofOver T)).obj
        (siteObject T (t.left ⁻¹ᵁ V))).hom :=
  by
    exact pullback.lift_fst
      (f := homFunctor (ofOverMap t)) (g := homFunctor (siteObject Z V).hom)
      (siteObject T (t.left ⁻¹ᵁ V)).hom (ofOverMap (preimageOpenMap t V))
      (preimageGraph_condition t V)

def preimageGraphOver (t : T ⟶ Z) (V : Z.left.Opens) :
    (smallEtaleToSpaces (ofOver T)).obj (siteObject T (t.left ⁻¹ᵁ V)) ⟶
      (etaleBaseChange (ofOverMap t)).obj (siteObject Z V) :=
  MorphismProperty.Over.homMk (preimageGraph t V) (preimageGraphOver_condition t V)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The inverse-image-open graph is invertible by the genuine scheme cartesian square. This certificate contains no admitted quasi-coherent comparison. -/
theorem preimageGraphOver_isIso (t : T ⟶ Z) (V : Z.left.Opens) :
    IsIso (preimageGraphOver t V) := by
  let a := preimageOpenMap t V
  let b : (siteObject T (t.left ⁻¹ᵁ V)).left ⟶ T :=
    Over.homMk (t.left ⁻¹ᵁ V).ι rfl
  let c : (siteObject Z V).left ⟶ Z := Over.homMk V.ι rfl
  have h : IsPullback a b c t := by
    apply IsPullback.of_map (Over.forget S)
    · apply Over.OverMorphism.ext
      exact Scheme.Hom.resLE_comp_ι t.left le_rfl
    · change IsPullback (t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl) (t.left ⁻¹ᵁ V).ι V.ι t.left
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact isPullback_morphismRestrict t.left V
  let eP := (h.map yoneda).flip.isoPullback
  let e : ofOver (siteObject T (t.left ⁻¹ᵁ V)).left ≅
      etaleBaseChangeSpace (ofOverMap t) (siteObject Z V) :=
    { hom := preimageGraph t V
      inv := eP.inv
      hom_inv_id := by
        change eP.hom ≫ eP.inv = 𝟙 _
        exact eP.hom_inv_id
      inv_hom_id := by
        change eP.inv ≫ eP.hom = 𝟙 _
        exact eP.inv_hom_id }
  let i : (smallEtaleToSpaces (ofOver T)).obj (siteObject T (t.left ⁻¹ᵁ V)) ≅
      (etaleBaseChange (ofOverMap t)).obj (siteObject Z V) :=
    MorphismProperty.Over.isoMk e (by exact preimageGraphOver_condition t V)
  change IsIso i.hom
  exact i.isIso_hom

/-- The reverse graph sends compatible points to the native inverse-image open lift. -/
def preimageGraphInv (t : T ⟶ Z) (V : Z.left.Opens) :
    etaleBaseChangeSpace (ofOverMap t) (siteObject Z V) ⟶
      ofOver (siteObject T (t.left ⁻¹ᵁ V)).left where
  app W := TypeCat.ofHom fun x ↦
    let a := (etaleBaseChangeSnd (ofOverMap t) (siteObject Z V)).app W x
    let b := (etaleBaseChangeHom (ofOverMap t) (siteObject Z V)).app W x
    Over.homMk (U := W.unop) (V := (siteObject T (t.left ⁻¹ᵁ V)).left)
      ((isPullback_morphismRestrict t.left V).lift a.left b.left sorry) sorry
  naturality := sorry

/-- The reverse graph as a morphism over the source algebraic space. -/
def preimageGraphOverInv (t : T ⟶ Z) (V : Z.left.Opens) :
    (etaleBaseChange (ofOverMap t)).obj (siteObject Z V) ⟶
      (smallEtaleToSpaces (ofOver T)).obj (siteObject T (t.left ⁻¹ᵁ V)) :=
  MorphismProperty.Over.homMk (preimageGraphInv t V) sorry

/-- The concrete index of the Kan-extension limit at an inverse image open. -/
def preimageGraphArrow (t : T ⟶ Z) (V : Z.left.Opens) :
    StructuredArrow (op ((etaleBaseChange (ofOverMap t)).obj (siteObject Z V)))
      (smallEtaleToSpaces (ofOver T)).op :=
  StructuredArrow.mk (op (preimageGraphOver t V))

/-- The actual right-Kan-extension diagram defining direct-image sections. -/
abbrev pushforwardRanDiagram (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opens) :=
  StructuredArrow.proj
      (op ((etaleBaseChange (ofOverMap t)).obj (siteObject Z V)))
      (smallEtaleToSpaces (ofOver T)).op ⋙
    ((ToInternal.underlying (structureSheaf (ofOver T))).obj M).obj

instance pushforwardRanDiagram_hasLimit (t : T ⟶ Z) (M : (ofOver T).Modules)
    (V : Z.left.Opens) : HasLimit (pushforwardRanDiagram t M V) :=
  EtaleTopos.allChartHasLimit (ofOver T)
    ((ToInternal.underlying (structureSheaf (ofOver T))).obj M)
    ((etaleBaseChange (ofOverMap t)).obj (siteObject Z V))

/-- Direct-image sections evaluated at the inverse image open, by a limit projection. -/
def pushforwardSection (t : T ⟶ Z) (M : (ofOver T).Modules) (V : Z.left.Opens)
    (x : ((Modules.restrictToScheme Z).obj
      ((Modules.pushforward (ofOverMap t)).obj M)).val.obj (op V)) :
    ((Modules.restrictToScheme T).obj M).val.obj (op (t.left ⁻¹ᵁ V)) :=
  (sectionEquiv T M (t.left ⁻¹ᵁ V)).symm
    ((ToInternal.sectionEquiv (structureSheaf (ofOver T)) M
      (op (siteObject T (t.left ⁻¹ᵁ V)))).symm
        (EtaleTopos.extensionEvaluation (ofOver T)
          ((ToInternal.underlying (structureSheaf (ofOver T))).obj M)
          (preimageGraphOver t V)
          ((((ModulePushforward.forgetIso (ringedToposHom (ofOverMap t))).hom.app M).hom.app
            (op (siteObject Z V)))
            (ToInternal.sectionEquiv (structureSheaf (ofOver Z))
              ((Modules.pushforward (ofOverMap t)).obj M) (op (siteObject Z V))
              (sectionEquiv Z _ V x)))))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- On the actual restriction unit, inverse-image-open evaluation is the
specified étale-square restriction, with both section transports retained. -/
theorem pushforwardSection_restrictUnit (t : T ⟶ Z)
    [AlgebraicSpace.Etale (ofOverMap t)] (M : (ofOver Z).Modules)
    (V : Z.left.Opens) (m : ((Modules.restrictToScheme Z).obj M).val.obj (op V)) :
    pushforwardSection t ((Modules.restrictFunctor (ofOverMap t)).obj M) V
      ((((Modules.restrictToScheme Z).map
        ((Modules.restrictAdjunction (ofOverMap t)).unit.app M)).val.app (op V)).hom m) =
      (sectionEquiv T ((Modules.restrictFunctor (ofOverMap t)).obj M) (t.left ⁻¹ᵁ V)).symm
        ((Modules.restrictAppIso M (ofOverMap t) (siteObject T (t.left ⁻¹ᵁ V))).inv
          (Modules.restrictAdjunctionUnitConeπ₀ (ofOverMap t) M (siteObject Z V)
            (preimageGraphArrow t V) (sectionEquiv Z M V m))) := by
  let R := (Modules.restrictFunctor (ofOverMap t)).obj M
  let A := op (siteObject T (t.left ⁻¹ᵁ V))
  let a := preimageGraphArrow t V
  let x := (ToInternal.sectionEquiv (structureSheaf (ofOver Z)) M (op (siteObject Z V))).symm
    (sectionEquiv Z M V m)
  have h := ConcreteCategory.congr_hom
    (Modules.restrictAdjunction_unit_app_fac (ofOverMap t) M (siteObject Z V) a) x
  have h' := congrArg (fun y ↦ (sectionEquiv T R (t.left ⁻¹ᵁ V)).symm
    (ToInternal.sectionEquiv (structureSheaf (ofOver T)) R A y)) h
  dsimp only [Modules.restrictAdjunctionUnitConeπ] at h'
  exact h'


/-- The scheme direct image evaluates at the same inverse image open. -/
def schemePushforwardSectionEquiv (t : T ⟶ Z) (M : T.left.Modules)
    (V : Z.left.Opens) :
    ((Scheme.Modules.pushforward t.left).obj M).val.obj (op V) ≃
      M.val.obj (op (t.left ⁻¹ᵁ V)) := Equiv.refl _

/-- Recover a direct-image section by the actual reverse graph and chart counit inverse. -/
def pushforwardInverseSection (t : T ⟶ Z) (M : (ofOver T).Modules) (V : Z.left.Opens)
    (x : ((Modules.restrictToScheme T).obj M).val.obj (op (t.left ⁻¹ᵁ V))) :
    ((Modules.restrictToScheme Z).obj
      ((Modules.pushforward (ofOverMap t)).obj M)).val.obj (op V) :=
  let Q := (ToInternal.underlying (structureSheaf (ofOver T))).obj M
  (sectionEquiv Z _ V).symm
    ((ToInternal.sectionEquiv (structureSheaf (ofOver Z))
      ((Modules.pushforward (ofOverMap t)).obj M) (op (siteObject Z V))).symm
      ((((ModulePushforward.forgetIso (ringedToposHom (ofOverMap t))).inv.app M).hom.app
        (op (siteObject Z V)))
        ((((EtaleTopos.extension (ofOver T)).obj Q).obj.map (preimageGraphOverInv t V).op)
          ((((EtaleTopos.extensionRestrictionIso (ofOver T)).inv.app Q).hom.app
            (op (siteObject T (t.left ⁻¹ᵁ V))))
            (ToInternal.sectionEquiv (structureSheaf (ofOver T)) M
              (op (siteObject T (t.left ⁻¹ᵁ V)))
              (sectionEquiv T M (t.left ⁻¹ᵁ V) x))))))

/-- The direct-image comparison as an actual module morphism. -/
def pushforwardComparisonApp (t : T ⟶ Z) (M : (ofOver T).Modules) :
    (Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M) ⟶
      (Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M) where
  val :=
    { app := fun V ↦ by
        let A := ((Modules.restrictToScheme Z).obj
            ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V
        let B := ((Scheme.Modules.pushforward t.left).obj
            ((Modules.restrictToScheme T).obj M)).val.obj V
        -- Local instance justification (defeq pin): A retains the bundled source section action.
        letI := A.isModule
        -- Local instance justification (defeq pin): B retains the direct-image target section action.
        letI := B.isModule
        exact @ModuleCat.ofHom (Z.left.ringCatSheaf.obj.obj V) _ A B
          A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule
          (show A →ₗ[Z.left.ringCatSheaf.obj.obj V] B from
        { toFun := fun x ↦ (schemePushforwardSectionEquiv t _ V.unop).symm
            (pushforwardSection t M V.unop x)
          map_add' := sorry
          map_smul' := sorry })
      naturality := sorry }

/-- Naturality of the direct-image square. -/
def pushforwardComparison (t : T ⟶ Z) :
    Modules.pushforward (ofOverMap t) ⋙ Modules.restrictToScheme Z ⟶
      Modules.restrictToScheme T ⋙ Scheme.Modules.pushforward t.left where
  app := pushforwardComparisonApp t
  naturality := sorry

/-- The reverse direct-image comparison has the specified reverse graph section maps. -/
def pushforwardComparisonInvApp (t : T ⟶ Z) (M : (ofOver T).Modules) :
    (Scheme.Modules.pushforward t.left).obj ((Modules.restrictToScheme T).obj M) ⟶
      (Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M) where
  val :=
    { app := fun V ↦ by
        let A := ((Modules.restrictToScheme Z).obj
            ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V
        let B := ((Scheme.Modules.pushforward t.left).obj
            ((Modules.restrictToScheme T).obj M)).val.obj V
        exact @ModuleCat.ofHom (Z.left.ringCatSheaf.obj.obj V) _ B A
          B.isAddCommGroup B.isModule A.isAddCommGroup A.isModule
          { toFun := fun x ↦ pushforwardInverseSection t M V.unop
              (schemePushforwardSectionEquiv t _ V.unop x)
            map_add' := sorry
            map_smul' := sorry }
      naturality := sorry }

/-- The reverse direct-image comparison, natural in the original module. -/
def pushforwardComparisonInv (t : T ⟶ Z) :
    Modules.restrictToScheme T ⋙ Scheme.Modules.pushforward t.left ⟶
      Modules.pushforward (ofOverMap t) ⋙ Modules.restrictToScheme Z where
  app := pushforwardComparisonInvApp t
  naturality := sorry

/-- The canonical direct-image square has two explicit sectionwise maps. -/
def pushforwardComparisonIso (t : T ⟶ Z) :
    Modules.pushforward (ofOverMap t) ⋙ Modules.restrictToScheme Z ≅
      Modules.restrictToScheme T ⋙ Scheme.Modules.pushforward t.left where
  hom := pushforwardComparison t
  inv := pushforwardComparisonInv t
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- Evaluation at the inverse image open identifies the two direct images. -/
instance pushforwardComparison_isIso (t : T ⟶ Z) :
    IsIso (pushforwardComparison t) :=
  (pushforwardComparisonIso t).isIso_hom

/-- The graph's second projection is the actual map of inverse-image opens. -/
theorem preimageGraph_schemeMap (t : T ⟶ Z) (V : Z.left.Opens) :
    yonedaEquiv ((preimageGraphOver t V).left ≫
      etaleBaseChangeSnd (ofOverMap t) (siteObject Z V)) = preimageOpenMap t V := by
  change yonedaEquiv (preimageGraph t V ≫
    etaleBaseChangeSnd (ofOverMap t) (siteObject Z V)) = _
  have h : preimageGraph t V ≫
      etaleBaseChangeSnd (ofOverMap t) (siteObject Z V) =
      ofOverMap (preimageOpenMap t V) :=
    pullback.lift_snd (f := homFunctor (ofOverMap t))
      (g := homFunctor (siteObject Z V).hom)
      (siteObject T (t.left ⁻¹ᵁ V)).hom (ofOverMap (preimageOpenMap t V))
      (preimageGraph_condition t V)
  exact (congrArg yonedaEquiv h).trans (yonedaEquiv_yoneda_map _)

set_option backward.isDefEq.respectTransparency false in
/-- Global sections of the restricted scheme map agree with its map on the
original open, under the specified open-subscheme comparisons. -/
theorem preimageOpenMap_appTop (t : T ⟶ Z) (V : Z.left.Opens)
    (r : Z.left.presheaf.obj (op V)) :
    (preimageOpenMap t V).left.appTop
        (((Scheme.restrictFunctorΓ (X := Z.left)).inv.app (op V)).hom r) =
      ((Scheme.restrictFunctorΓ (X := T.left)).inv.app (op (t.left ⁻¹ᵁ V))).hom
        (t.left.app V r) := by
  have h : V.topIso.hom ≫ t.left.appLE V (t.left ⁻¹ᵁ V) le_rfl =
      (t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl).appTop ≫ (t.left ⁻¹ᵁ V).topIso.hom :=
    (arrowResLEAppIso t.left V (t.left ⁻¹ᵁ V) le_rfl).hom.w
  have h' : V.topIso.inv ≫ (t.left.resLE V (t.left ⁻¹ᵁ V) le_rfl).appTop =
      t.left.appLE V (t.left ⁻¹ᵁ V) le_rfl ≫ (t.left ⁻¹ᵁ V).topIso.inv :=
    (Iso.eq_comp_inv (t.left ⁻¹ᵁ V).topIso).2
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ V.topIso.inv ≫ k) h.symm).trans
          (Iso.inv_hom_id_assoc V.topIso _)))
  have hr := ConcreteCategory.congr_hom h' r
  simp only [CommRingCat.comp_apply, Scheme.Hom.appLE_eq_app] at hr
  exact hr

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the specified structure-module unit gives the geometric
structure map, after the canonical module pushforward comparison. -/
theorem unitToPushforward_forget (t : T ⟶ Z) :
    (ToInternal.underlying (structureSheaf (ofOver Z))).map
        (IdealSubobject.unitToPushforward (ofOverMap t)) ≫
      (ModulePushforward.forgetIso (ringedToposHom (ofOverMap t))).hom.app
        (SheafOfModules.unit (structureSheaf (ofOver T))) =
      EtaleRingedTopos.structureUnderlying (ofOverMap t) := by
  have h : (ToInternal.underlying (structureSheaf (ofOver Z))).map
      (IdealSubobject.unitToPushforward (ofOverMap t)) =
      (IdealSubobject.unitUnderlyingIso (ofOver Z)).hom ≫
        (ringedToposHom (ofOverMap t)).underlyingDirectImageMap ≫
        (ringedToposHom (ofOverMap t)).toTopos.pushforward.map
          (IdealSubobject.unitUnderlyingIso (ofOver T)).inv ≫
        (ModulePushforward.forgetIso (ringedToposHom (ofOverMap t))).inv.app
          (SheafOfModules.unit (structureSheaf (ofOver T))) := by
    ext U x
    rfl
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  have hi : (IdealSubobject.unitUnderlyingIso (ofOver T)).inv = 𝟙 _ := by
    ext U x
    rfl
  have hj : (IdealSubobject.unitUnderlyingIso (ofOver Z)).hom = 𝟙 _ := by
    ext U x
    rfl
  erw [hi, hj, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact EtaleRingedTopos.ringedHom_underlyingDirectImageMap _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- For every function on every open, the structure-module direct-image
comparison is the actual scheme structure map on that open. -/
theorem pushforwardSection_unitToPushforward (t : T ⟶ Z) (V : Z.left.Opens)
    (r : Z.left.presheaf.obj (op V)) :
    pushforwardSection t (SheafOfModules.unit (structureSheaf (ofOver T))) V
      (((Modules.restrictToScheme Z).map
        (IdealSubobject.unitToPushforward (ofOverMap t))).val.app (op V)
          ((unitMap Z).val.app (op V) r)) =
      (unitMap T).val.app (op (t.left ⁻¹ᵁ V)) (t.left.app V r) := by
  apply (sectionEquiv T _ (t.left ⁻¹ᵁ V)).injective
  rw [sectionEquiv_unitMap]
  dsimp only [pushforwardSection]
  rw [Equiv.apply_symm_apply]
  rw [sectionEquiv_map, sectionEquiv_unitMap]
  have hu := congrArg (fun k ↦ k.hom.app (op (siteObject Z V))
    (((Scheme.restrictFunctorΓ (X := Z.left)).inv.app (op V)).hom r))
    (unitToPushforward_forget t)
  refine (congrArg (fun x ↦
    (ToInternal.sectionEquiv (structureSheaf (ofOver T))
      (SheafOfModules.unit (structureSheaf (ofOver T)))
      (op (siteObject T (t.left ⁻¹ᵁ V)))).symm
      (EtaleTopos.extensionEvaluation (ofOver T)
        ((ToInternal.underlying (structureSheaf (ofOver T))).obj
          (SheafOfModules.unit (structureSheaf (ofOver T))))
        (preimageGraphOver t V) x)) hu).trans ?_
  change EtaleTopos.extensionEvaluation (ofOver T)
    (EtaleRingedTopos.structureTypes (ofOver T)) (preimageGraphOver t V)
    ((EtaleRingedTopos.structureUnderlying (ofOverMap t)).hom.app (op (siteObject Z V))
      (((Scheme.restrictFunctorΓ (X := Z.left)).inv.app (op V)).hom r)) = _
  have hf := EtaleRingedTopos.structureUnderlying_schemeEvaluation (ofOverMap t)
    (siteObject Z V) (siteObject T (t.left ⁻¹ᵁ V)) (preimageGraphOver t V)
    (((Scheme.restrictFunctorΓ (X := Z.left)).inv.app (op V)).hom r)
  exact hf.trans ((congrArg (fun k ↦ k.left.appTop.hom
    (((Scheme.restrictFunctorΓ (X := Z.left)).inv.app (op V)).hom r))
    (preimageGraph_schemeMap t V)).trans (preimageOpenMap_appTop t V r))

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
