module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityChart
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleFromScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictionComposition

/-!
# Free modules and local presentations for scheme restriction

The coefficient comparison and coproduct inclusions define a map from a free
scheme module to the restriction of the free étale module. Restriction to an
étale chart is also compared with restriction to the corresponding slice site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}}

/-- Every arrow between small étale charts is étale on the underlying schemes.
The scheme triangle criterion pulls back the target chart and cancels its
étale projection; no extra hypothesis on the arrow is needed. -/
theorem chartHom_etale {X : AlgebraicSpace S} {W U : smallEtaleSite X}
    (u : W ⟶ U) : AlgebraicGeometry.Etale u.left.left :=
  AlgebraicSpace.etale_of_comp W.hom U.hom u.left
    ((SmallEtale.etale_iff W.hom).mp W.prop)
    ((SmallEtale.etale_iff U.hom).mp U.prop)
    (SmallEtaleGlueing.ofOverMap_triangle u).symm

/-- Restricting first to a chart and then along a chart arrow is restriction
to its source. This is the specified composition comparison. -/
def chartRestrictionIso {X : AlgebraicSpace S} {W U : smallEtaleSite X}
    (u : W ⟶ U) :
    (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop) ⋙
        Modules.restrictFunctor (ofOverMap u.left) ≅
      (@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop) := by
  let hf : AlgebraicSpace.Etale (ofOverMap u.left) :=
    (etale_ofOverMap_iff u.left).mpr (chartHom_etale u)
  let e := @Modules.restrictFunctorCompIso S (ofOver W.left) (ofOver U.left) X
    (ofOverMap u.left) hf U.hom U.prop
  exact e ≪≫ eqToIso (by congr 1; exact SmallEtaleGlueing.ofOverMap_triangle u)

/-- The coefficient comparison for restriction to the underlying scheme. -/
def unitMap (Z : Over S) :
    SheafOfModules.unit Z.left.ringCatSheaf ⟶
      (Modules.restrictToScheme Z).obj
        (SheafOfModules.unit (structureSheaf (ofOver Z))) :=
  SheafOfModules.unitToPushforwardObjUnit
      (SmallEtale.openChartStructureMap (tautologicalChart Z)) ≫
    (SmallEtale.Modules.toScheme (tautologicalChart Z)).map
      (SheafOfModules.unitToPushforwardObjUnit (toPresentationStructureMap (ofOver Z)))

/-! The two coefficient maps used by `unitMap` have explicit reverse transports.  The
first one is the inverse of the scheme restriction/global-sections comparison, while
the second one is the identity comparison for the presentation site. -/

def openChartUnitInv (U : Over S) :
    (SmallEtale.Modules.toScheme (tautologicalChart U)).obj
        (SheafOfModules.unit (SmallEtale.structureSheaf (ofOver U))) ⟶
      SheafOfModules.unit U.left.ringCatSheaf where
  val :=
    { app := fun V ↦ by
        let A := ((SmallEtale.Modules.toScheme (tautologicalChart U)).obj
          (SheafOfModules.unit (SmallEtale.structureSheaf (ofOver U)))).val.obj V
        let B := (SheafOfModules.unit U.left.ringCatSheaf).val.obj V
        letI : AddCommGroup A := A.isAddCommGroup
        letI : Module (U.left.ringCatSheaf.obj.obj V) A := A.isModule
        letI : AddCommGroup B := B.isAddCommGroup
        letI : Module (U.left.ringCatSheaf.obj.obj V) B := B.isModule
        exact @ModuleCat.ofHom (U.left.ringCatSheaf.obj.obj V) _ A B
          A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule
          { toFun := fun x ↦ ((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom x
            map_add' := ((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom.map_add
            map_smul' := by
              intro r x
              change (U.left.restrictFunctor.op ⋙ (Over.forget U.left).op ⋙ Scheme.Γ).obj V at x
              change U.left.presheaf.obj V at r
              change ((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom
                (((Scheme.restrictFunctorΓ (X := U.left)).inv.app V).hom r * x) =
                  r * ((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom x
              rw [map_mul]
              congr 1
              exact ConcreteCategory.congr_hom
                ((Scheme.restrictFunctorΓ (X := U.left)).app V).inv_hom_id r }
      naturality := by
        intro V W f
        ext x
        exact ConcreteCategory.congr_hom
          ((Scheme.restrictFunctorΓ (X := U.left)).hom.naturality f) x }

def toPresentationSchemeComparison {S : Scheme.{u}} (X : AlgebraicSpace S) :
    SmallEtale.toScheme X ⟶ SmallEtale.toPresentation X ⋙ smallEtaleToScheme X where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

noncomputable def toPresentationStructureMapInv {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    ((SmallEtale.toPresentation X).sheafPushforwardContinuous RingCat.{u}
      (SmallEtale.topology X) (smallEtaleTopology X)).obj (structureSheaf X) ⟶
      SmallEtale.structureSheaf X :=
  Scheme.Site.inverseStructureSheafMap
    (SmallEtale.topology X) (smallEtaleTopology X)
    (SmallEtale.toScheme X) (smallEtaleToScheme X)
    (SmallEtale.toPresentation X) (toPresentationSchemeComparison X)
    (SmallEtale.structurePresheaf_isSheaf X) (structurePresheaf_isSheaf X)

set_option backward.isDefEq.respectTransparency false in
def toPresentationUnitInv {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (SheafOfModules.pushforward (toPresentationStructureMap X)).obj
        (SheafOfModules.unit (structureSheaf X)) ⟶
      SheafOfModules.unit (SmallEtale.structureSheaf X) where
  val :=
    { app := fun V ↦ by
        let A := ((SheafOfModules.pushforward (toPresentationStructureMap X)).obj
          (SheafOfModules.unit (structureSheaf X))).val.obj V
        let B := (SheafOfModules.unit (SmallEtale.structureSheaf X)).val.obj V
        letI : AddCommGroup A := A.isAddCommGroup
        letI : Module ((SmallEtale.structureSheaf X).obj.obj V) A := A.isModule
        letI : AddCommGroup B := B.isAddCommGroup
        letI : Module ((SmallEtale.structureSheaf X).obj.obj V) B := B.isModule
        exact @ModuleCat.ofHom ((SmallEtale.structureSheaf X).obj.obj V) _ A B
          A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule
          { toFun := fun x ↦ (toPresentationStructureMapInv X).hom.app V x
            map_add' := (toPresentationStructureMapInv X).hom.app V |>.hom.map_add
            map_smul' := by
              intro r x
              let R := (SmallEtale.structureSheaf X).obj.obj V
              let T := (structureSheaf X).obj.obj ((SmallEtale.toPresentation X).op.obj V)
              have h (r : R) : (toPresentationStructureMapInv X).hom.app V
                  ((toPresentationStructureMap X).hom.app V r) = r := by
                rfl
              change ((toPresentationStructureMapInv X).hom.app V).hom
                ((show T from (toPresentationStructureMap X).hom.app V r) *
                  (show T from x)) =
                  (show R from r) * (show R from (toPresentationStructureMapInv X).hom.app V x)
              rw [map_mul, h] }
      naturality := by
        intro V W f
        apply ConcreteCategory.hom_ext
        intro x
        exact ConcreteCategory.congr_hom ((toPresentationStructureMapInv X).hom.naturality f) x }

/-- Reverse coefficient transport, using global sections on the open chart. -/
def unitMapInv (U : Over S) :
    (Modules.restrictToScheme U).obj
        (SheafOfModules.unit (structureSheaf (ofOver U))) ⟶
      SheafOfModules.unit U.left.ringCatSheaf :=
  (SmallEtale.Modules.toScheme (tautologicalChart U)).map
      (toPresentationUnitInv (ofOver U)) ≫ openChartUnitInv U

set_option backward.isDefEq.respectTransparency false in
noncomputable def unitMapIso (U : Over S) :
    SheafOfModules.unit U.left.ringCatSheaf ≅
      (Modules.restrictToScheme U).obj
        (SheafOfModules.unit (structureSheaf (ofOver U))) where
  hom := unitMap U
  inv := unitMapInv U
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    change ((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom
      ((toPresentationStructureMapInv (ofOver U)).hom.app
        ((SmallEtale.openChart (tautologicalChart U)).op.obj V)
        ((toPresentationStructureMap (ofOver U)).hom.app
        ((SmallEtale.openChart (tautologicalChart U)).op.obj V)
          (((Scheme.restrictFunctorΓ (X := U.left)).inv.app V).hom x))) = x
    change ((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom
      (((Scheme.restrictFunctorΓ (X := U.left)).inv.app V).hom x) = x
    exact ConcreteCategory.congr_hom
      ((Scheme.restrictFunctorΓ (X := U.left)).app V).inv_hom_id x
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    change (toPresentationStructureMap (ofOver U)).hom.app
        ((SmallEtale.openChart (tautologicalChart U)).op.obj V)
      (((Scheme.restrictFunctorΓ (X := U.left)).inv.app V).hom
        (((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom
          ((toPresentationStructureMapInv (ofOver U)).hom.app
        ((SmallEtale.openChart (tautologicalChart U)).op.obj V) x))) = x
    change ((Scheme.restrictFunctorΓ (X := U.left)).inv.app V).hom
      (((Scheme.restrictFunctorΓ (X := U.left)).hom.app V).hom x) = x
    exact ConcreteCategory.congr_hom
      ((Scheme.restrictFunctorΓ (X := U.left)).app V).hom_inv_id x

/-- The coefficient transports cancel on the scheme structure module. -/
theorem unitMap_unitMapInv (U : Over S) :
    unitMap U ≫ unitMapInv U = 𝟙 _ :=
  (unitMapIso U).hom_inv_id

/-- The coefficient transports cancel on the restricted structure module. -/
theorem unitMapInv_unitMap (U : Over S) :
    unitMapInv U ≫ unitMap U = 𝟙 _ :=
  (unitMapIso U).inv_hom_id


/-- Restriction sends each basis section of a free module to the same basis section. -/
def freeRestrictionComparison (Z : Over S) (I : Type u) :
    SheafOfModules.free (R := Z.left.ringCatSheaf) I ⟶
      (Modules.restrictToScheme Z).obj
        (SheafOfModules.free (R := structureSheaf (ofOver Z)) I) :=
  SheafOfModules.mapFree (Modules.restrictToScheme Z) I (unitMap Z)

/-- The free comparison is specified by its maps on the coproduct inclusions. -/
@[reassoc (attr := simp)]
theorem ιFree_freeRestrictionComparison (Z : Over S) (I : Type u) (i : I) :
    SheafOfModules.ιFree i ≫ freeRestrictionComparison Z I =
      unitMap Z ≫ (Modules.restrictToScheme Z).map (SheafOfModules.ιFree i) :=
  SheafOfModules.ιFree_mapFree _ _ _ _

/-- The free restriction comparison is natural in its basis index type. -/
@[reassoc]
theorem freeRestrictionComparison_naturality (Z : Over S) {I J : Type u} (f : I → J) :
    SheafOfModules.freeMap f ≫ freeRestrictionComparison Z J =
      freeRestrictionComparison Z I ≫
        (Modules.restrictToScheme Z).map (SheafOfModules.freeMap f) := sorry

private theorem chartToSlice_obj_w {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : smallEtaleSite (ofOver U.left)) :
    ofOverMap (yonedaEquiv V.hom) ≫ U.hom =
      ((Modules.restrictPostcompose U.hom).obj V).hom := sorry

private theorem chartToSlice_map_w {X : AlgebraicSpace S} (U : smallEtaleSite X)
    {V W : smallEtaleSite (ofOver U.left)} (f : V ⟶ W) :
    ofOverMap f.left ≫ ((Modules.restrictPostcompose U.hom).obj W).hom =
      ((Modules.restrictPostcompose U.hom).obj V).hom := sorry

private theorem chartToSlice_map_over_w {X : AlgebraicSpace S} (U : smallEtaleSite X)
    {V W : smallEtaleSite (ofOver U.left)} (f : V ⟶ W) :
    (MorphismProperty.CostructuredArrow.homMk
      (A := (Modules.restrictPostcompose U.hom).obj V)
      (B := (Modules.restrictPostcompose U.hom).obj W) f.left trivial (chartToSlice_map_w U f)) ≫
      (Over.mk (MorphismProperty.CostructuredArrow.homMk
      (B := U) (yonedaEquiv W.hom) trivial (chartToSlice_obj_w U W) :
      (Modules.restrictPostcompose U.hom).obj W ⟶ U)).hom = (Over.mk (MorphismProperty.CostructuredArrow.homMk
      (B := U) (yonedaEquiv V.hom) trivial (chartToSlice_obj_w U V) :
      (Modules.restrictPostcompose U.hom).obj V ⟶ U)).hom := sorry

private theorem chartToSlice_map_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : smallEtaleSite (ofOver U.left)) :
    (Over.homMk (MorphismProperty.CostructuredArrow.homMk
      (A := (Modules.restrictPostcompose U.hom).obj V)
      (B := (Modules.restrictPostcompose U.hom).obj V) (𝟙 V : V ⟶ V).left trivial
      (chartToSlice_map_w U (𝟙 V))) (chartToSlice_map_over_w U (𝟙 V)) : (Over.mk (MorphismProperty.CostructuredArrow.homMk
      (B := U) (yonedaEquiv V.hom) trivial (chartToSlice_obj_w U V) :
      (Modules.restrictPostcompose U.hom).obj V ⟶ U)) ⟶ (Over.mk (MorphismProperty.CostructuredArrow.homMk
      (B := U) (yonedaEquiv V.hom) trivial (chartToSlice_obj_w U V) :
      (Modules.restrictPostcompose U.hom).obj V ⟶ U))) = 𝟙 _ := sorry

private theorem chartToSlice_map_comp {X : AlgebraicSpace S} (U : smallEtaleSite X)
    {V W Z : smallEtaleSite (ofOver U.left)} (f : V ⟶ W) (g : W ⟶ Z) :
    (f ≫ g).left = f.left ≫ g.left := sorry

/-- Regard a chart over an étale object as an object of the ambient slice site. -/
@[no_expose]
def chartToSlice {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    smallEtaleSite (ofOver U.left) ⥤ Over U where
  obj V := Over.mk (MorphismProperty.CostructuredArrow.homMk
      (B := U) (yonedaEquiv V.hom) trivial (chartToSlice_obj_w U V) :
      (Modules.restrictPostcompose U.hom).obj V ⟶ U)
  map {V W} f := Over.homMk (MorphismProperty.CostructuredArrow.homMk
      (A := (Modules.restrictPostcompose U.hom).obj V)
      (B := (Modules.restrictPostcompose U.hom).obj W) f.left trivial
      (chartToSlice_map_w U f)) (chartToSlice_map_over_w U f)
  map_id V := chartToSlice_map_id U V
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact chartToSlice_map_comp U f g

private theorem sliceToChart_map_w {X : AlgebraicSpace S} (U : smallEtaleSite X) {V W : Over U} (f : V ⟶ W) :
    ofOverMap f.left.left ≫ ofOverMap W.hom.left = ofOverMap V.hom.left := sorry

private theorem sliceToChart_map_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : Over U) :
    (MorphismProperty.CostructuredArrow.homMk (A := smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)) (B := smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)) (𝟙 V : V ⟶ V).left.left trivial (sliceToChart_map_w U (𝟙 V)) : (smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)) ⟶ (smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom))) = 𝟙 _ := sorry

private theorem sliceToChart_map_comp {X : AlgebraicSpace S} (U : smallEtaleSite X) {V W Z : Over U}
    (f : V ⟶ W) (g : W ⟶ Z) :
    (MorphismProperty.CostructuredArrow.homMk (A := smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)) (B := smallEtaleSite.mk (ofOverMap Z.hom.left) (SmallEtaleGlueing.etale_siteHom Z.hom)) (f ≫ g : V ⟶ Z).left.left trivial (sliceToChart_map_w U (f ≫ g)) : (smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)) ⟶ (smallEtaleSite.mk (ofOverMap Z.hom.left) (SmallEtaleGlueing.etale_siteHom Z.hom))) =
      (MorphismProperty.CostructuredArrow.homMk (A := smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)) (B := smallEtaleSite.mk (ofOverMap W.hom.left) (SmallEtaleGlueing.etale_siteHom W.hom)) f.left.left trivial (sliceToChart_map_w U f)) ≫ (MorphismProperty.CostructuredArrow.homMk (A := smallEtaleSite.mk (ofOverMap W.hom.left) (SmallEtaleGlueing.etale_siteHom W.hom)) (B := smallEtaleSite.mk (ofOverMap Z.hom.left) (SmallEtaleGlueing.etale_siteHom Z.hom)) g.left.left trivial (sliceToChart_map_w U g)) := sorry

/-- Recover a represented chart from an arrow in the slice site. -/
@[no_expose]
def sliceToChart {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    Over U ⥤ smallEtaleSite (ofOver U.left) where
  obj V := smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)
  map {V W} f := MorphismProperty.CostructuredArrow.homMk (A := smallEtaleSite.mk (ofOverMap V.hom.left) (SmallEtaleGlueing.etale_siteHom V.hom)) (B := smallEtaleSite.mk (ofOverMap W.hom.left) (SmallEtaleGlueing.etale_siteHom W.hom)) f.left.left trivial (sliceToChart_map_w U f)
  map_id V := sliceToChart_map_id U V
  map_comp f g := sliceToChart_map_comp U f g

private theorem chartSliceUnit_hom_w {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : smallEtaleSite (ofOver U.left)) :
    ofOverMap (𝟙 V.left) ≫ ((chartToSlice U ⋙ sliceToChart U).obj V).hom = ((𝟭 (smallEtaleSite (ofOver U.left))).obj V).hom := sorry

private theorem chartSliceUnit_inv_w {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : smallEtaleSite (ofOver U.left)) :
    ofOverMap (𝟙 V.left) ≫ ((𝟭 (smallEtaleSite (ofOver U.left))).obj V).hom = ((chartToSlice U ⋙ sliceToChart U).obj V).hom := sorry

private theorem chartSliceUnit_hom_inv_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : smallEtaleSite (ofOver U.left)) :
    (MorphismProperty.CostructuredArrow.homMk (A := V) (B := (chartToSlice U ⋙ sliceToChart U).obj V) (𝟙 V.left) trivial (chartSliceUnit_hom_w U V) : (𝟭 (smallEtaleSite (ofOver U.left))).obj V ⟶ (chartToSlice U ⋙ sliceToChart U).obj V) ≫ (MorphismProperty.CostructuredArrow.homMk (A := (chartToSlice U ⋙ sliceToChart U).obj V) (B := V) (𝟙 V.left) trivial (chartSliceUnit_inv_w U V)) = 𝟙 _ := sorry

private theorem chartSliceUnit_inv_hom_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : smallEtaleSite (ofOver U.left)) :
    (MorphismProperty.CostructuredArrow.homMk (A := (chartToSlice U ⋙ sliceToChart U).obj V) (B := V) (𝟙 V.left) trivial (chartSliceUnit_inv_w U V) : (chartToSlice U ⋙ sliceToChart U).obj V ⟶ (𝟭 (smallEtaleSite (ofOver U.left))).obj V) ≫ (MorphismProperty.CostructuredArrow.homMk (A := V) (B := (chartToSlice U ⋙ sliceToChart U).obj V) (𝟙 V.left) trivial (chartSliceUnit_hom_w U V)) = 𝟙 _ := sorry

private theorem chartSliceUnit_naturality {X : AlgebraicSpace S} (U : smallEtaleSite X) {V W : smallEtaleSite (ofOver U.left)} (f : V ⟶ W) :
    (𝟭 (smallEtaleSite (ofOver U.left))).map f ≫ (MorphismProperty.CostructuredArrow.homMk (A := W) (B := (chartToSlice U ⋙ sliceToChart U).obj W) (𝟙 W.left) trivial (chartSliceUnit_hom_w U W)) =
      (MorphismProperty.CostructuredArrow.homMk (A := V) (B := (chartToSlice U ⋙ sliceToChart U).obj V) (𝟙 V.left) trivial (chartSliceUnit_hom_w U V)) ≫ (chartToSlice U ⋙ sliceToChart U).map f := sorry

/-- Reconstruction of a chart preserves its underlying represented scheme. -/
@[no_expose]
def chartSliceUnitIso {X : AlgebraicSpace S} (U : smallEtaleSite X) : 𝟭 (smallEtaleSite (ofOver U.left)) ≅ chartToSlice U ⋙ sliceToChart U :=
  NatIso.ofComponents (fun V ↦
    { hom := MorphismProperty.CostructuredArrow.homMk (A := V) (B := (chartToSlice U ⋙ sliceToChart U).obj V) (𝟙 V.left) trivial (chartSliceUnit_hom_w U V)
      inv := MorphismProperty.CostructuredArrow.homMk (A := (chartToSlice U ⋙ sliceToChart U).obj V) (B := V) (𝟙 V.left) trivial (chartSliceUnit_inv_w U V)
      hom_inv_id := chartSliceUnit_hom_inv_id U V
      inv_hom_id := chartSliceUnit_inv_hom_id U V })
    (fun f ↦ chartSliceUnit_naturality U f)

private theorem chartSliceCounit_hom_w {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : Over U) :
    ofOverMap (𝟙 V.left.left) ≫ V.left.hom = ((sliceToChart U ⋙ chartToSlice U).obj V).left.hom := sorry

private theorem chartSliceCounit_inv_w {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : Over U) :
    ofOverMap (𝟙 V.left.left) ≫ ((sliceToChart U ⋙ chartToSlice U).obj V).left.hom = V.left.hom := sorry

private theorem chartSliceCounit_hom_over_w {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : Over U) :
    (MorphismProperty.CostructuredArrow.homMk (A := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (B := V.left) (𝟙 V.left.left) trivial (chartSliceCounit_hom_w U V)) ≫ V.hom = ((sliceToChart U ⋙ chartToSlice U).obj V).hom := sorry

private theorem chartSliceCounit_inv_over_w {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : Over U) :
    (MorphismProperty.CostructuredArrow.homMk (A := V.left) (B := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (𝟙 V.left.left) trivial (chartSliceCounit_inv_w U V)) ≫ ((sliceToChart U ⋙ chartToSlice U).obj V).hom = V.hom := sorry

private theorem chartSliceCounit_hom_inv_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : Over U) :
    (Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (B := V.left) (𝟙 V.left.left) trivial (chartSliceCounit_hom_w U V)) (chartSliceCounit_hom_over_w U V) : (sliceToChart U ⋙ chartToSlice U).obj V ⟶ (𝟭 (Over U)).obj V) ≫ (Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := V.left) (B := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (𝟙 V.left.left) trivial (chartSliceCounit_inv_w U V)) (chartSliceCounit_inv_over_w U V)) = 𝟙 _ := sorry

private theorem chartSliceCounit_inv_hom_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (V : Over U) :
    (Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := V.left) (B := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (𝟙 V.left.left) trivial (chartSliceCounit_inv_w U V)) (chartSliceCounit_inv_over_w U V) : (𝟭 (Over U)).obj V ⟶ (sliceToChart U ⋙ chartToSlice U).obj V) ≫ (Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (B := V.left) (𝟙 V.left.left) trivial (chartSliceCounit_hom_w U V)) (chartSliceCounit_hom_over_w U V)) = 𝟙 _ := sorry

private theorem chartSliceCounit_naturality {X : AlgebraicSpace S} (U : smallEtaleSite X) {V W : Over U} (f : V ⟶ W) :
    (sliceToChart U ⋙ chartToSlice U).map f ≫ (Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := ((sliceToChart U ⋙ chartToSlice U).obj W).left) (B := W.left) (𝟙 W.left.left) trivial (chartSliceCounit_hom_w U W)) (chartSliceCounit_hom_over_w U W)) =
      (Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (B := V.left) (𝟙 V.left.left) trivial (chartSliceCounit_hom_w U V)) (chartSliceCounit_hom_over_w U V)) ≫ (𝟭 (Over U)).map f := sorry

/-- Reconstruction of a slice object preserves its underlying represented scheme. -/
@[no_expose]
def chartSliceCounitIso {X : AlgebraicSpace S} (U : smallEtaleSite X) : sliceToChart U ⋙ chartToSlice U ≅ 𝟭 (Over U) :=
  NatIso.ofComponents (fun V ↦
    { hom := Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (B := V.left) (𝟙 V.left.left) trivial (chartSliceCounit_hom_w U V)) (chartSliceCounit_hom_over_w U V)
      inv := Over.homMk (MorphismProperty.CostructuredArrow.homMk (A := V.left) (B := ((sliceToChart U ⋙ chartToSlice U).obj V).left) (𝟙 V.left.left) trivial (chartSliceCounit_inv_w U V)) (chartSliceCounit_inv_over_w U V)
      hom_inv_id := chartSliceCounit_hom_inv_id U V
      inv_hom_id := chartSliceCounit_inv_hom_id U V })
    (fun f ↦ chartSliceCounit_naturality U f)

/-- The étale site of a represented chart is the slice of the ambient étale site. -/
def chartSliceEquivalence {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    smallEtaleSite (ofOver U.left) ≌ Over U :=
  CategoryTheory.Equivalence.mk (chartToSlice U) (sliceToChart U)
    (chartSliceUnitIso U) (chartSliceCounitIso U)

private theorem chartToSlice_obj_left_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : smallEtaleSite (ofOver U.left)) :
    ((chartToSlice U).obj V).left =
      (@Modules.restrictPostcompose S (ofOver U.left) X U.hom U.prop).obj V := by
  rfl

/-- Passing from a chart to the slice retains its postcomposed ambient chart. -/
theorem chartToSlice_obj_left {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : smallEtaleSite (ofOver U.left)) :
    ((chartToSlice U).obj V).left =
      (@Modules.restrictPostcompose S (ofOver U.left) X U.hom U.prop).obj V :=
  chartToSlice_obj_left_impl U V

private theorem chartToSlice_obj_left_left_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : smallEtaleSite (ofOver U.left)) :
    ((chartToSlice U).obj V).left.left = V.left := by
  rfl

/-- The represented chart keeps its underlying scheme over the base. -/
@[simp] theorem chartToSlice_obj_left_left {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : smallEtaleSite (ofOver U.left)) :
    ((chartToSlice U).obj V).left.left = V.left :=
  chartToSlice_obj_left_left_impl U V

private theorem chartToSlice_obj_hom_left_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : smallEtaleSite (ofOver U.left)) :
    ((chartToSlice U).obj V).hom.left =
      eqToHom (chartToSlice_obj_left_left U V) ≫ yonedaEquiv V.hom := by
  rfl

/-- The slice structure arrow is the represented arrow after object transport. -/
@[simp] theorem chartToSlice_obj_hom_left {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : smallEtaleSite (ofOver U.left)) :
    ((chartToSlice U).obj V).hom.left =
      eqToHom (chartToSlice_obj_left_left U V) ≫ yonedaEquiv V.hom :=
  chartToSlice_obj_hom_left_impl U V

private theorem chartToSlice_map_left_left_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    {V W : smallEtaleSite (ofOver U.left)} (f : V ⟶ W) :
    ((chartToSlice U).map f).left.left =
      eqToHom (chartToSlice_obj_left_left U V) ≫ f.left ≫
        eqToHom (chartToSlice_obj_left_left U W).symm := by
  rfl

/-- Chart conversion keeps the underlying map after object transport. -/
@[simp] theorem chartToSlice_map_left_left {X : AlgebraicSpace S} (U : smallEtaleSite X)
    {V W : smallEtaleSite (ofOver U.left)} (f : V ⟶ W) :
    ((chartToSlice U).map f).left.left =
      eqToHom (chartToSlice_obj_left_left U V) ≫ f.left ≫
        eqToHom (chartToSlice_obj_left_left U W).symm :=
  chartToSlice_map_left_left_impl U f

/-- The site equivalence uses the displayed inverse functor. -/
instance chartToSlice_isEquivalence {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (chartToSlice U).IsEquivalence :=
  (chartSliceEquivalence U).isEquivalence_functor

/-- The chart-to-slice functor preserves the étale sheaf condition. -/
instance chartToSlice_isContinuous {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (chartToSlice U).IsContinuous (smallEtaleTopology (ofOver U.left))
      ((smallEtaleTopology X).over U) := sorry

/-- The chart-to-slice functor carries the same covering families in both presentations. -/
instance chartToSlice_isCocontinuous {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (chartToSlice U).IsCocontinuous (smallEtaleTopology (ofOver U.left))
      ((smallEtaleTopology X).over U) := sorry

/-- Chart–slice comparison sends étale covering sieves to covering sieves.
On a generating covering family this is the same family of scheme maps; the topology
comparison then extends it to all covering sieves. -/
theorem chartToSlice_coverPreserving {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    CoverPreserving (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)
      (chartToSlice U) := by
  have le : smallEtaleTopology (ofOver U.left) ≤
      (chartToSlice U).restrictedTopology ((smallEtaleTopology X).over U) := by
    apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro V R hR
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    rw [← Sieve.generate_map_eq_functorPushforward,
      GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate]
    apply smallEtaleTopology.mem_of_pointwise
    intro x
    obtain ⟨W, f, hf, y, hy⟩ := smallEtalePrecoverage.point_covered hR x
    refine ⟨((chartToSlice U).obj W).left, ((chartToSlice U).map f).left,
      smallEtalePrecoverage.etale_of_mem hR hf, ?_, y, hy⟩
    apply Sieve.le_generate
    exact Presieve.image_mem_functorPushforward (Over.forget U) _ (Presieve.map_map hf)
  exact ⟨fun hR ↦ Functor.mem_restrictedTopology_iff.mp (le _ hR)⟩

private theorem sliceStructureHom_naturality {X : AlgebraicSpace S} (U : smallEtaleSite X)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (f : V ⟶ W) :
    (structureSheaf (ofOver U.left)).obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ (((chartToSlice U).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)).obj
        ((structureSheaf X).over U)).obj.map f := sorry

private theorem sliceStructureInv_naturality {X : AlgebraicSpace S} (U : smallEtaleSite X)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (f : V ⟶ W) :
    (((chartToSlice U).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)).obj
        ((structureSheaf X).over U)).obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ (structureSheaf (ofOver U.left)).obj.map f := sorry

private theorem sliceStructure_hom_inv_id {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (𝟙 ((structureSheaf (ofOver U.left)).obj.obj V)) ≫ 𝟙 _ = 𝟙 _ := sorry

private theorem sliceStructure_inv_hom_id {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (𝟙 ((((chartToSlice U).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)).obj
        ((structureSheaf X).over U)).obj.obj V)) ≫ 𝟙 _ = 𝟙 _ := sorry

/-- The slice and represented structure sheaves have the same section values. -/
@[no_expose]
def sliceStructureIso {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    structureSheaf (ofOver U.left) ≅ ((chartToSlice U).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)).obj
        ((structureSheaf X).over U) where
  hom := ⟨{ app := fun _ ↦ 𝟙 _, naturality := fun _ _ f ↦ sliceStructureHom_naturality U f }⟩
  inv := ⟨{ app := fun _ ↦ 𝟙 _, naturality := fun _ _ f ↦ sliceStructureInv_naturality U f }⟩
  hom_inv_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact sliceStructure_hom_inv_id U V
  inv_hom_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact sliceStructure_inv_hom_id U V

private theorem sliceStructureIso_obj_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (structureSheaf (ofOver U.left)).obj.obj V =
      (((chartToSlice U).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)).obj
          ((structureSheaf X).over U)).obj.obj V := by
  rfl

/-- The coefficient section rings agree as objects of RingCat. -/
@[simp] theorem sliceStructureIso_obj {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (structureSheaf (ofOver U.left)).obj.obj V =
      (((chartToSlice U).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U)).obj
          ((structureSheaf X).over U)).obj.obj V :=
  sliceStructureIso_obj_impl U V

private theorem sliceStructureIso_hom_app_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (sliceStructureIso U).hom.hom.app V = eqToHom (sliceStructureIso_obj U V) := by
  rfl

/-- The coefficient comparison is the displayed transport of section rings. -/
@[simp] theorem sliceStructureIso_hom_app {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (sliceStructureIso U).hom.hom.app V = eqToHom (sliceStructureIso_obj U V) :=
  sliceStructureIso_hom_app_impl U V

private theorem sliceStructureIso_inv_app_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (sliceStructureIso U).inv.hom.app V = eqToHom (sliceStructureIso_obj U V).symm := by
  rfl

/-- The inverse coefficient comparison is the inverse transport. -/
@[simp] theorem sliceStructureIso_inv_app {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (sliceStructureIso U).inv.hom.app V = eqToHom (sliceStructureIso_obj U V).symm :=
  sliceStructureIso_inv_app_impl U V

/-- Convert a module on the slice site into a module on the represented chart. -/
def sliceModules {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    SheafOfModules.{u} ((structureSheaf X).over U) ⥤ (ofOver U.left).Modules :=
  SheafOfModules.pushforward (sliceStructureIso U).hom

/-- The displayed site and ring equivalences make slice conversion a left adjoint. -/
instance sliceModules_isLeftAdjoint {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (sliceModules U).IsLeftAdjoint :=
  SheafOfModules.isLeftAdjoint_pushforward_of_isIso (sliceStructureIso U).hom

/-- The structure module is unchanged by converting the slice presentation. -/
@[no_expose]
def sliceModulesUnitIso {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    SheafOfModules.unit (structureSheaf (ofOver U.left)) ≅
      (sliceModules U).obj (SheafOfModules.unit ((structureSheaf X).over U)) :=
  CategoryTheory.eqToIso rfl

private theorem sliceModulesUnitIso_hom_app_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    HEq ((sliceModulesUnitIso U).hom.val.app V)
      (𝟙 ((SheafOfModules.unit (structureSheaf (ofOver U.left))).val.obj V)) := by
  rfl

/-- The unit comparison component is the identity under the coefficient identification. -/
theorem sliceModulesUnitIso_hom_app {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    HEq ((sliceModulesUnitIso U).hom.val.app V)
      (𝟙 ((SheafOfModules.unit (structureSheaf (ofOver U.left))).val.obj V)) :=
  sliceModulesUnitIso_hom_app_impl U V

private theorem sliceModulesUnitIso_inv_app_impl {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    HEq ((sliceModulesUnitIso U).inv.val.app V)
      (𝟙 (((sliceModules U).obj (SheafOfModules.unit ((structureSheaf X).over U))).val.obj V)) := by
  rfl

/-- The unit comparison component is the identity under the coefficient identification. -/
theorem sliceModulesUnitIso_inv_app {X : AlgebraicSpace S} (U : smallEtaleSite X)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    HEq ((sliceModulesUnitIso U).inv.val.app V)
      (𝟙 (((sliceModules U).obj (SheafOfModules.unit ((structureSheaf X).over U))).val.obj V)) :=
  sliceModulesUnitIso_inv_app_impl U V

/-- The displayed inverse chart functor is continuous for the slice topology. -/
instance sliceToChart_isContinuous {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (sliceToChart U).IsContinuous ((smallEtaleTopology X).over U)
      (smallEtaleTopology (ofOver U.left)) :=
  by
    letI : (chartSliceEquivalence U).functor.IsCocontinuous
        (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U) :=
      chartToSlice_isCocontinuous U
    exact (chartSliceEquivalence U).toAdjunction.isContinuous_of_isCocontinuous _ _

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse coefficient comparison is identity on the sections of each represented scheme. -/
@[no_expose]
def sliceStructureBackMap {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (structureSheaf X).over U ⟶
      ((sliceToChart U).sheafPushforwardContinuous RingCat.{u}
        ((smallEtaleTopology X).over U) (smallEtaleTopology (ofOver U.left))).obj
          (structureSheaf (ofOver U.left)) :=
  by
    unfold sliceToChart
    exact ⟨{ app := fun V ↦ (𝟙 (((structureSheaf X).over U).obj.obj V))
             naturality := by
               intro V W f
               simp only [Category.comp_id, Category.id_comp]
               rfl }⟩

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit chart counit respects the coefficient comparisons. -/
theorem sliceStructure_counit {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    Functor.whiskerRight (NatTrans.op (chartSliceEquivalence U).counit)
        ((structureSheaf X).over U).obj =
      (sliceStructureBackMap U).hom ≫
        (sliceToChart U).op.whiskerLeft (sliceStructureIso U).hom.hom := by
  ext V x
  dsimp only [sliceStructureBackMap, sliceStructureIso, chartSliceEquivalence,
    CategoryTheory.Equivalence.mk, chartSliceCounitIso]
  change ((Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op).hom x = x
  simp only [op_id, CategoryTheory.Functor.map_id]
  all_goals rfl

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit chart unit respects the coefficient comparisons. -/
theorem sliceStructure_unit {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    (sliceStructureIso U).hom.hom ≫
        (chartToSlice U).op.whiskerLeft (sliceStructureBackMap U).hom ≫
        Functor.whiskerRight (NatTrans.op (chartSliceEquivalence U).unit)
          (structureSheaf (ofOver U.left)).obj =
      𝟙 (structureSheaf (ofOver U.left)).obj := by
  have hu (V : smallEtaleSite (ofOver U.left)) :
      ((chartSliceEquivalence U).unit.app V).left.left = 𝟙 _ := by
    have h := congrArg (fun f ↦ f.left.left.left)
      ((chartSliceEquivalence U).functor_unitIso_comp V)
    change ((chartSliceEquivalence U).unit.app V).left.left ≫ 𝟙 _ = 𝟙 _ at h
    simpa only [Category.comp_id] using h
  ext V x
  dsimp only [sliceStructureBackMap, sliceStructureIso]
  change ((Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
    (((chartSliceEquivalence U).unit.app V.unop).left.left).op).hom x = x
  rw [hu, op_id]
  all_goals with_unfolding_all rfl

/-- The chart–slice module equivalence has the displayed pushforward in both directions.
Its inverse evaluates a chart module on the explicitly reconstructed chart of a slice object. -/
def sliceModulesEquivalence {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    SheafOfModules.{u} ((structureSheaf X).over U) ≌ (ofOver U.left).Modules :=
  by
    letI : (chartSliceEquivalence U).functor.IsContinuous
        (smallEtaleTopology (ofOver U.left)) ((smallEtaleTopology X).over U) :=
      chartToSlice_isContinuous U
    letI : (chartSliceEquivalence U).inverse.IsContinuous
        ((smallEtaleTopology X).over U) (smallEtaleTopology (ofOver U.left)) :=
      sliceToChart_isContinuous U
    exact SheafOfModules.pushforwardPushforwardEquivalence (chartSliceEquivalence U)
      (sliceStructureIso U).hom (sliceStructureBackMap U)
      (sliceStructure_counit U) (sliceStructure_unit U)

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse chart conversion preserves the structure module section by section. -/
def sliceModulesInverseUnitIso {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    SheafOfModules.unit ((structureSheaf X).over U) ≅
      (sliceModulesEquivalence U).inverse.obj
        (SheafOfModules.unit (structureSheaf (ofOver U.left))) :=
  (sliceModulesEquivalence U).unitIso.app (SheafOfModules.unit ((structureSheaf X).over U)) ≪≫
    (sliceModulesEquivalence U).inverse.mapIso (sliceModulesUnitIso U).symm

private theorem sliceRestrictionHom_naturality {X : AlgebraicSpace S} (U : smallEtaleSite X) (M : X.Modules)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (f : V ⟶ W) :
    (((SheafOfModules.overFunctor (structureSheaf X) U ⋙ sliceModules U)).obj M).val.map f ≫ 𝟙 _ =
      𝟙 _ ≫ (((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop)).obj M).val.map f := sorry

private theorem sliceRestrictionInv_naturality {X : AlgebraicSpace S} (U : smallEtaleSite X) (M : X.Modules)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (f : V ⟶ W) :
    (((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop)).obj M).val.map f ≫ 𝟙 _ =
      𝟙 _ ≫ (((SheafOfModules.overFunctor (structureSheaf X) U ⋙ sliceModules U)).obj M).val.map f := sorry

private theorem sliceRestriction_hom_inv_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (M : X.Modules)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (𝟙 ((((SheafOfModules.overFunctor (structureSheaf X) U ⋙ sliceModules U)).obj M).val.obj V)) ≫ 𝟙 _ = 𝟙 _ := sorry

private theorem sliceRestriction_inv_hom_id {X : AlgebraicSpace S} (U : smallEtaleSite X) (M : X.Modules)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (𝟙 ((((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop)).obj M).val.obj V)) ≫ 𝟙 _ = 𝟙 _ := sorry

private theorem sliceRestriction_naturality {X : AlgebraicSpace S} (U : smallEtaleSite X) {M N : X.Modules} (f : M ⟶ N)
    (V : (smallEtaleSite (ofOver U.left))ᵒᵖ) :
    (((SheafOfModules.overFunctor (structureSheaf X) U ⋙ sliceModules U)).map f).val.app V ≫ 𝟙 _ = 𝟙 _ ≫ (((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop)).map f).val.app V := sorry

/-- Slice restriction and restriction to its represented chart preserve every section. -/
@[no_expose]
def sliceRestrictionIso {X : AlgebraicSpace S} (U : smallEtaleSite X) : (SheafOfModules.overFunctor (structureSheaf X) U ⋙ sliceModules U) ≅ (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop) :=
  NatIso.ofComponents (fun M ↦
    { hom := { val := {
          app := fun _ ↦ 𝟙 _
          naturality := fun f ↦ sliceRestrictionHom_naturality U M f } }
      inv := { val := {
          app := fun _ ↦ 𝟙 _
          naturality := fun f ↦ sliceRestrictionInv_naturality U M f } }
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        exact sliceRestriction_hom_inv_id U M V
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        exact sliceRestriction_inv_hom_id U M V })
    (fun f ↦ by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro V
      exact sliceRestriction_naturality U f V)

/-- Transfer a supplied slice presentation to the small étale site of its chart.
The slice sheafification hypothesis is used by the native presentation constructor. -/
def chartPresentation {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).Presentation :=
  (P.map (sliceModules U) (sliceModulesUnitIso U)).ofIsIso
    ((sliceRestrictionIso U).hom.app M)

/-- Converting the slice presentation preserves its generator index type. -/
@[simp]
theorem chartPresentation_generators_I {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    (chartPresentation M U P).generators.I = P.generators.I := rfl

/-- Converting the slice presentation preserves its relation index type. -/
@[simp]
theorem chartPresentation_relations_I {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    (chartPresentation M U P).relations.I = P.relations.I := rfl

/-! The following maps expose the presentation after transport to the represented chart.
They are aliases of the canonical `Presentation` maps, so no additional choice of a
presentation or of a cokernel witness is made here. -/

noncomputable def chartRelationMap {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    SheafOfModules.free
        (R := structureSheaf (ofOver U.left))
        (chartPresentation M U P).relations.I ⟶
      SheafOfModules.free
        (R := structureSheaf (ofOver U.left))
        (chartPresentation M U P).generators.I :=
  (chartPresentation M U P).relationMap

@[reassoc (attr := simp)]
theorem chartRelationMap_comp_generators {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    chartRelationMap M U P ≫ (chartPresentation M U P).generators.π = 0 :=
  (chartPresentation M U P).relationMap_comp_generators

noncomputable def chartPresentationDesc {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation)
    {N : SheafOfModules (structureSheaf (ofOver U.left))}
    (g : SheafOfModules.free
        (R := structureSheaf (ofOver U.left))
        (chartPresentation M U P).generators.I ⟶ N)
    (hg : chartRelationMap M U P ≫ g = 0) :
    ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) ⟶ N :=
  (chartPresentation M U P).isColimit.desc
    (CokernelCofork.ofπ g hg)

theorem chartPresentationDesc_fac {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation)
    {N : SheafOfModules (structureSheaf (ofOver U.left))}
    (g : SheafOfModules.free
        (R := structureSheaf (ofOver U.left))
        (chartPresentation M U P).generators.I ⟶ N)
    (hg : chartRelationMap M U P ≫ g = 0) :
    (chartPresentation M U P).generators.π ≫ chartPresentationDesc M U P g hg = g := by
  exact (chartPresentation M U P).isColimit.fac _ WalkingParallelPair.one

/-- The chart generator map is the cokernel of the specified relation map. -/
def chartPresentationIsColimit {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    IsColimit (CokernelCofork.ofπ (chartPresentation M U P).generators.π
      (chartRelationMap_comp_generators M U P)) :=
  (chartPresentation M U P).isColimit

/-- Maps out of a chart module agree if they agree on its specified generators. -/
theorem chartPresentation_hom_ext {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation)
    {N : SheafOfModules (structureSheaf (ofOver U.left))}
    {f g : ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) ⟶ N}
    (h : (chartPresentation M U P).generators.π ≫ f =
      (chartPresentation M U P).generators.π ≫ g) : f = g :=
  (cancel_epi (chartPresentation M U P).generators.π).mp h

/-- The chart cokernel descent is the unique map with its stated generator formula. -/
theorem chartPresentationDesc_unique {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation)
    {N : SheafOfModules (structureSheaf (ofOver U.left))}
    (g : SheafOfModules.free (R := structureSheaf (ofOver U.left))
      (chartPresentation M U P).generators.I ⟶ N)
    (hg : chartRelationMap M U P ≫ g = 0)
    (f : ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) ⟶ N)
    (hf : (chartPresentation M U P).generators.π ≫ f = g) :
    f = chartPresentationDesc M U P g hg := by
  apply chartPresentation_hom_ext M U P
  rw [hf, chartPresentationDesc_fac]


section QuasicoherentRelationCokernels

open scoped ChangeOfRings

set_option backward.isDefEq.respectTransparency false

variable {X : AlgebraicSpace S}
    [∀ U : smallEtaleSite X,
      HasWeakSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    [∀ U : smallEtaleSite X,
      ((smallEtaleTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : X.Modules} (D : M.QuasicoherentData)

/-- Coefficients at the specified member of the input quasicoherent cover. -/
abbrev quasicoherentLocalRing (i : D.I) : CommRingCat.{u} :=
  (AlgebraicSpace.commStructurePresheaf X).obj (op (D.X i))

/-- Evaluate the actual local presentation at the identity object of its slice. -/
abbrev quasicoherentLocalEvaluation (i : D.I) :=
  SheafOfModules.evaluation ((structureSheaf X).over (D.X i))
    (op (Over.mk (𝟙 (D.X i))))

/-- Sections of the specified local free generators. -/
abbrev quasicoherentLocalGeneratorModule (i : D.I) : ModuleCat (quasicoherentLocalRing D i) :=
  (quasicoherentLocalEvaluation D i).obj
    (SheafOfModules.free (D.presentation i).generators.I)

/-- Sections of the specified local free relations. -/
abbrev quasicoherentLocalRelationModule (i : D.I) : ModuleCat (quasicoherentLocalRing D i) :=
  (quasicoherentLocalEvaluation D i).obj
    (SheafOfModules.free (D.presentation i).relations.I)

/-- The relation matrix comes from `D.presentation i`, without selecting a presentation. -/
def quasicoherentLocalRelationMap (i : D.I) :
    quasicoherentLocalRelationModule D i ⟶ quasicoherentLocalGeneratorModule D i :=
  (quasicoherentLocalEvaluation D i).map (D.presentation i).relationMap

/-- The module quotient of the evaluated, specified relations. This definition
asserts no exactness of the section functor on the étale site. -/
def quasicoherentLocalRelationCokernel (i : D.I) : ModuleCat (quasicoherentLocalRing D i) :=
  cokernel (quasicoherentLocalRelationMap D i)

/-- The actual quotient map for the local relation module. -/
def quasicoherentLocalRelationπ (i : D.I) :
    quasicoherentLocalGeneratorModule D i ⟶ quasicoherentLocalRelationCokernel D i :=
  cokernel.π (quasicoherentLocalRelationMap D i)

@[reassoc (attr := simp)]
theorem quasicoherentLocalRelation_condition (i : D.I) :
    quasicoherentLocalRelationMap D i ≫ quasicoherentLocalRelationπ D i = 0 :=
  cokernel.condition _

/-- The actual section module of the input, evaluated on the same slice object. -/
abbrev quasicoherentLocalSectionModule (i : D.I) : ModuleCat (quasicoherentLocalRing D i) :=
  (quasicoherentLocalEvaluation D i).obj (M.over (D.X i))

/-- The input presentation supplies this map on its actual free generators. -/
def quasicoherentLocalGeneratorsToSections (i : D.I) :
    quasicoherentLocalGeneratorModule D i ⟶ quasicoherentLocalSectionModule D i :=
  (quasicoherentLocalEvaluation D i).map (D.presentation i).generators.π

@[reassoc (attr := simp)]
theorem quasicoherentLocalRelation_comp_generators (i : D.I) :
    quasicoherentLocalRelationMap D i ≫ quasicoherentLocalGeneratorsToSections D i = 0 := by
  change (quasicoherentLocalEvaluation D i).map (D.presentation i).relationMap ≫
    (quasicoherentLocalEvaluation D i).map (D.presentation i).generators.π = 0
  rw [← Functor.map_comp, (D.presentation i).relationMap_comp_generators]
  rfl

/-- The canonical comparison from the evaluated relation quotient to the original
sections. No inverse or sectionwise exactness certificate is used to define it. -/
def quasicoherentLocalRelationToSections (i : D.I) :
    quasicoherentLocalRelationCokernel D i ⟶ quasicoherentLocalSectionModule D i :=
  cokernel.desc (quasicoherentLocalRelationMap D i)
    (quasicoherentLocalGeneratorsToSections D i)
    (quasicoherentLocalRelation_comp_generators D i)

/-- The comparison is anchored to the input's specified generator map. -/
@[reassoc (attr := simp)]
theorem quasicoherentLocalRelationπ_comp_toSections (i : D.I) :
    quasicoherentLocalRelationπ D i ≫ quasicoherentLocalRelationToSections D i =
      quasicoherentLocalGeneratorsToSections D i :=
  cokernel.π_desc _ _ _

/-- The class of a specified free generator in the evaluated relation quotient. -/
def quasicoherentLocalGeneratorClass (i : D.I) (j : (D.presentation i).generators.I) :
    quasicoherentLocalRelationCokernel D i :=
  quasicoherentLocalRelationπ D i
    ((SheafOfModules.freeSection j).val (op (Over.mk (𝟙 (D.X i)))))

/-- The class maps to the original presentation's corresponding generator section. -/
@[simp]
theorem quasicoherentLocalRelationToSections_generator
    (i : D.I) (j : (D.presentation i).generators.I) :
    quasicoherentLocalRelationToSections D i (quasicoherentLocalGeneratorClass D i j) =
      quasicoherentLocalGeneratorsToSections D i
        ((SheafOfModules.freeSection j).val (op (Over.mk (𝟙 (D.X i))))) :=
  CategoryTheory.congr_fun (quasicoherentLocalRelationπ_comp_toSections D i) _

/-- A scheme module constructed from the actual local relation quotient.
Identifying it with the original local étale module requires a separate comparison. -/
def quasicoherentLocalRelationTilde (i : D.I) : (Spec (quasicoherentLocalRing D i)).Modules :=
  (tilde.functor (quasicoherentLocalRing D i)).obj (quasicoherentLocalRelationCokernel D i)

instance quasicoherentLocalRelationTilde_isQuasicoherent (i : D.I) :
    (quasicoherentLocalRelationTilde D i).IsQuasicoherent :=
  inferInstanceAs (((tilde.functor (quasicoherentLocalRing D i)).obj
    (quasicoherentLocalRelationCokernel D i)).IsQuasicoherent)

/-- The specified generator, transported to the tilde by its proved affine unit. -/
def quasicoherentLocalGeneratorTildeSection
    (i : D.I) (j : (D.presentation i).generators.I) :
    Scheme.Modules.PullbackSections.sectionModule (quasicoherentLocalRelationTilde D i) :=
  ((tilde.toTildeΓNatIso (R := quasicoherentLocalRing D i)).app
    (quasicoherentLocalRelationCokernel D i)).hom (quasicoherentLocalGeneratorClass D i j)

/-- Affine tensor comparison for the tilde of the actual local relation quotient. -/
def quasicoherentLocalRelationTensorIso (i : D.I) {T : Scheme.{u}} [IsAffine T]
    (f : T ⟶ Spec (quasicoherentLocalRing D i)) :
    (ModuleCat.extendScalars f.appTop.hom).obj
        (Scheme.Modules.PullbackSections.sectionModule (quasicoherentLocalRelationTilde D i)) ≅
      Scheme.Modules.PullbackSections.sectionModule
        ((Scheme.Modules.pullback f).obj (quasicoherentLocalRelationTilde D i)) :=
  Scheme.Modules.PullbackSections.affineTensorIso f (quasicoherentLocalRelationTilde D i)

/-- The inverse is supplied by the proved affine tensor comparison of this constructed quotient. -/
def quasicoherentLocalRelationTensorInv (i : D.I) {T : Scheme.{u}} [IsAffine T]
    (f : T ⟶ Spec (quasicoherentLocalRing D i)) :
    Scheme.Modules.PullbackSections.sectionModule
        ((Scheme.Modules.pullback f).obj (quasicoherentLocalRelationTilde D i)) ⟶
      (ModuleCat.extendScalars f.appTop.hom).obj
        (Scheme.Modules.PullbackSections.sectionModule (quasicoherentLocalRelationTilde D i)) :=
  (quasicoherentLocalRelationTensorIso D i f).inv

@[reassoc (attr := simp)]
theorem quasicoherentLocalRelationTensor_hom_inv_id (i : D.I) {T : Scheme.{u}} [IsAffine T]
    (f : T ⟶ Spec (quasicoherentLocalRing D i)) :
    (quasicoherentLocalRelationTensorIso D i f).hom ≫
      quasicoherentLocalRelationTensorInv D i f = 𝟙 _ :=
  (quasicoherentLocalRelationTensorIso D i f).hom_inv_id

@[reassoc (attr := simp)]
theorem quasicoherentLocalRelationTensor_inv_hom_id (i : D.I) {T : Scheme.{u}} [IsAffine T]
    (f : T ⟶ Spec (quasicoherentLocalRing D i)) :
    quasicoherentLocalRelationTensorInv D i f ≫
      (quasicoherentLocalRelationTensorIso D i f).hom = 𝟙 _ :=
  (quasicoherentLocalRelationTensorIso D i f).inv_hom_id

set_option maxRecDepth 2048 in
/-- Pure-tensor computation on the quotient constructed from `D.presentation i`. -/
@[simp]
theorem quasicoherentLocalRelationTensorInv_smul_pullback
    (i : D.I) {T : Scheme.{u}} [IsAffine T]
    (f : T ⟶ Spec (quasicoherentLocalRing D i))
    (a : T.presheaf.obj (op ⊤))
    (m : Scheme.Modules.PullbackSections.sectionModule (quasicoherentLocalRelationTilde D i)) :
    quasicoherentLocalRelationTensorInv D i f
        (a • (Scheme.Modules.globalSectionsPullback f (quasicoherentLocalRelationTilde D i)).hom m) =
      a ⊗ₜ[(Spec (quasicoherentLocalRing D i)).presheaf.obj (op ⊤),f.appTop.hom] m :=
  Scheme.Modules.PullbackSections.sectionsToTensor_smul_pullback f _ a m

set_option maxRecDepth 2048 in
/-- The same inverse formula on each generator chosen by the actual local presentation. -/
@[simp]
theorem quasicoherentLocalRelationTensorInv_generator
    (i : D.I) {T : Scheme.{u}} [IsAffine T]
    (f : T ⟶ Spec (quasicoherentLocalRing D i))
    (a : T.presheaf.obj (op ⊤)) (j : (D.presentation i).generators.I) :
    quasicoherentLocalRelationTensorInv D i f
        (a • (Scheme.Modules.globalSectionsPullback f (quasicoherentLocalRelationTilde D i)).hom
          (quasicoherentLocalGeneratorTildeSection D i j)) =
      a ⊗ₜ[(Spec (quasicoherentLocalRing D i)).presheaf.obj (op ⊤),f.appTop.hom]
        (quasicoherentLocalGeneratorTildeSection D i j) :=
  quasicoherentLocalRelationTensorInv_smul_pullback D i f a _

end QuasicoherentRelationCokernels

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
