module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.CostructuredArrowTopology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.AbelianPushforward
public import ReasLib.CategoryTheory.Sites.AbelianSheaf
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe

/-!
# Primed comma sites and the higher-direct-image cohomology presheaf

For `f : X ⟶ Y` smooth (resp. flat) and `y` in the lisse-étale (resp. flat-fppf)
site of `Y`, the primed fibre product `(V ×_{y, Y} X)'` is the costructured
arrow category of the restricted site functor at `y`. The cohomology presheaf
sends `y` to global cohomology of `(pr')⁻¹ H` on that primed site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Abelian CategoryTheory.Limits
open Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

universe vC vD uC uD
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (J : GrothendieckTopology C) (U : C ⥤ D) {y y' : D} (φ : y ⟶ y')

private theorem primedMap_coverPreserving :
    CoverPreserving (cocontinuousOverTopology J U y)
      (cocontinuousOverTopology J U y') (CostructuredArrow.map φ) := by
  constructor
  intro Z R hR
  change (R.functorPushforward (CostructuredArrow.map φ)).functorPushforward
    (CostructuredArrow.proj U y') ∈ J Z.left
  rw [← Sieve.functorPushforward_comp]
  exact hR

set_option backward.isDefEq.respectTransparency false in
private theorem primedMap_isCocontinuous :
    (CostructuredArrow.map φ).IsCocontinuous
      (cocontinuousOverTopology J U y) (cocontinuousOverTopology J U y') := by
  constructor
  intro Z R hR
  change (R.functorPullback (CostructuredArrow.map φ)).functorPushforward
    (CostructuredArrow.proj U y) ∈ J Z.left
  apply J.superset_covering _ hR
  intro W k hk
  obtain ⟨B, g, t, hg, ht⟩ := hk
  let a := CostructuredArrow.homMk' Z g.left
  let i : (CostructuredArrow.map φ).obj
      (CostructuredArrow.mk (U.map g.left ≫ Z.hom)) ⟶ B :=
    CostructuredArrow.homMk (𝟙 _) (by
      simpa [Category.assoc] using (CostructuredArrow.w g).symm)
  refine ⟨_, a, t, ?_, ht⟩
  change R ((CostructuredArrow.map φ).map a)
  have hi : i ≫ g = (CostructuredArrow.map φ).map a := by
    apply CostructuredArrow.hom_ext
    simp [i, a]
  rw [← hi]
  exact R.downward_closed hg i

set_option backward.isDefEq.respectTransparency false in
private theorem primedMap_compatiblePreserving :
    CompatiblePreserving (cocontinuousOverTopology J U y')
      (CostructuredArrow.map φ) := by
  constructor
  intro F Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ e
  have hw : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left :=
    congrArg (fun k => k.left) e
  let W₀ := CostructuredArrow.mk (U.map f₁.left ≫ Y₁.hom)
  let a₁ : W₀ ⟶ Y₁ := CostructuredArrow.homMk f₁.left rfl
  let a₂ : W₀ ⟶ Y₂ := CostructuredArrow.homMk f₂.left (by
    change U.map f₂.left ≫ Y₂.hom = U.map f₁.left ≫ Y₁.hom
    calc
      _ = U.map (f₂.left ≫ g₂.left) ≫ Z.hom := by
        rw [U.map_comp, Category.assoc, CostructuredArrow.w g₂]
      _ = U.map (f₁.left ≫ g₁.left) ≫ Z.hom := by rw [hw]
      _ = _ := by rw [U.map_comp, Category.assoc, CostructuredArrow.w g₁])
  let i : (CostructuredArrow.map φ).obj W₀ ≅ W :=
    CostructuredArrow.isoMk (Iso.refl _) (by
      simpa [W₀, Category.assoc] using (CostructuredArrow.w f₁).symm)
  apply (F.obj.mapIso i.op).toEquiv.injective
  have he : a₁ ≫ g₁ = a₂ ≫ g₂ := CostructuredArrow.hom_ext _ _ hw
  have h₁ : i.hom ≫ f₁ = (CostructuredArrow.map φ).map a₁ := by
    apply CostructuredArrow.hom_ext
    simp [i, a₁]
  have h₂ : i.hom ≫ f₂ = (CostructuredArrow.map φ).map a₂ := by
    apply CostructuredArrow.hom_ext
    simp [i, a₂]
  simpa only [Iso.toEquiv_fun, Functor.mapIso_hom, Iso.op_hom,
    ← Functor.map_comp_apply, ← op_comp, h₁, h₂, Functor.comp_map,
    Functor.op_map, Functor.comp_obj, Functor.op_obj, Quiver.Hom.unop_op] using hx a₁ a₂ hg₁ hg₂ he

namespace PrimedCohomologyIdentity

open CategoryTheory.Localization CategoryTheory.Functor

section ExtIdentity

universe uE vE wE
variable {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
variable (F : E ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem mapExactFunctorIsoId (a : F ≅ 𝟭 E) {A0 B0 : E} {n : ℕ} (e : Ext.{wE} A0 B0 n) :
    e.mapExactFunctor F = ((Ext.mk₀ (a.hom.app A0)).comp e (zero_add n)).comp
      (Ext.mk₀ (a.inv.app B0)) (add_zero n) := by
  letI := HasDerivedCategory.standard E
  let k := NatIso.mapHomologicalComplex a (ComplexShape.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso E (ComplexShape.up ℤ)
  letI : NatTrans.CommShift k.hom ℤ := ⟨fun n => by
    ext K i
    simp [k, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]⟩
  let q := isoWhiskerRight k DerivedCategory.Q.{max uE vE} ≪≫
    (Functor.leftUnitor DerivedCategory.Q.{max uE vE}) ≪≫ (Functor.rightUnitor DerivedCategory.Q.{max uE vE}).symm
  letI : NatTrans.CommShift q.hom ℤ := by
    dsimp only [q, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom]
    infer_instance
  have hX : ((F.mapCochainComplexSingleFunctor 0).app A0).inv ≫
      k.hom.app ((CochainComplex.singleFunctor E 0).obj A0) =
        (CochainComplex.singleFunctor E 0).map (a.hom.app A0) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [k, Functor.mapCochainComplexSingleFunctor, CochainComplex.singleFunctor,
        CochainComplex.singleFunctors, HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.single_map_f_self,
        CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] <;> rfl
    · apply (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A0 i hi).eq_of_tgt
  have hY : k.inv.app ((CochainComplex.singleFunctor E 0).obj B0) ≫
      ((F.mapCochainComplexSingleFunctor 0).app B0).hom =
        (CochainComplex.singleFunctor E 0).map (a.inv.app B0) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [k, Functor.mapCochainComplexSingleFunctor, CochainComplex.singleFunctor,
        CochainComplex.singleFunctors, HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.single_map_f_self,
        CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] <;> rfl
    · apply (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (F.obj B0) i hi).eq_of_tgt
  apply Ext.ext
  change SmallShiftedHom.equiv _ DerivedCategory.Q.{max uE vE}
    ((F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (.up ℤ)).smallShiftedHomMap _ _ e) = _
  rw [LocalizerMorphism.equiv_smallShiftedHomMap _ DerivedCategory.Q.{max uE vE}
    DerivedCategory.Q.{max uE vE} _ _
    (𝟭 (DerivedCategory.{max uE vE} E)) q]
  dsimp only [q, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app,
    Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app,
    Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app,
    Iso.symm_hom, Iso.symm_inv]
  simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, CategoryTheory.Functor.id_map,
    ShiftedHom.map, CategoryTheory.Functor.commShiftIso_id_hom_app,
    isoWhiskerRight_hom, isoWhiskerRight_inv, whiskerRight_app]
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    ShiftedHom.comp_mk₀, CategoryTheory.Category.assoc]
  dsimp only [CategoryTheory.Functor.id, CategoryTheory.Functor.comp] at *
  erw [← CategoryTheory.Functor.map_comp_assoc, hX]
  simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  erw [← CategoryTheory.Functor.map_comp]
  exact congrArg (fun t =>
    DerivedCategory.Q.{max uE vE}.map ((CochainComplex.singleFunctor E 0).map
      (a.hom.app A0)) ≫ e.hom ≫
        (shiftFunctor (DerivedCategory.{max uE vE} E) (n : ℤ)).map
          (DerivedCategory.Q.{max uE vE}.map t)) hY

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem cancelMapExactFunctorIsoId (a : F ≅ 𝟭 E) {A0 B0 : E} {n : ℕ} (e : Ext.{wE} A0 B0 n) :
    (Ext.mk₀ (a.inv.app A0)).comp
      ((e.mapExactFunctor F).comp (Ext.mk₀ (a.hom.app B0)) (add_zero n)) (zero_add n) = e := by
  dsimp only [CategoryTheory.Functor.id] at a ⊢
  rw [mapExactFunctorIsoId _ a]
  dsimp only [CategoryTheory.Functor.id] at *
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Iso.inv_hom_id_app]
  dsimp only [CategoryTheory.Functor.id] at *
  rw [Ext.comp_mk₀_id]
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Iso.inv_hom_id_app]
  dsimp only [CategoryTheory.Functor.id] at *
  exact Ext.mk₀_id_comp e

end ExtIdentity

section ConstantCompatibility
universe vB uB vA uA
variable {Bc : Type uB} [Category.{vB} Bc] {Ac : Type uA} [Category.{vA} Ac]
variable (Jc : GrothendieckTopology Bc) (Vc : Bc ⥤ Bc)
  [Vc.IsContinuous Jc Jc] [Vc.IsCocontinuous Jc Jc]
  [∀ (P : Bcᵒᵖ ⥤ Ac), Vc.op.HasPointwiseRightKanExtension P]
  [HasWeakSheafify Jc Ac]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem constantCompatibilityIsoId (e : Vc ≅ 𝟭 Bc) (M : Ac) :
    (Vc.pushforwardContinuousSheafificationCompatibility Ac Jc Jc).hom.app
      ((Functor.const Bcᵒᵖ).obj M) =
    (Functor.sheafPushforwardContinuousId' e Ac Jc).inv.app
      ((constantSheaf Jc Ac).obj M) := by
  dsimp only [CategoryTheory.Functor.id] at e
  apply Sheaf.hom_ext
  apply sheafify_hom_ext Jc _ _
    (((Vc.sheafPushforwardContinuous Ac Jc Jc).obj ((constantSheaf Jc Ac).obj M)).property)
  change toSheafify Jc (Vc.op ⋙ (Functor.const Bcᵒᵖ).obj M) ≫ _ = _
  erw [CategoryTheory.Functor.toSheafify_pullbackSheafificationCompatibility]
  ext z
  simp only [CategoryTheory.Functor.whiskerLeft_app, NatTrans.comp_app,
    CategoryTheory.Functor.sheafPushforwardContinuousId'_inv_app_hom_app]
  change (toSheafify Jc ((Functor.const Bcᵒᵖ).obj M)).app
      (Opposite.op (Vc.obj z.unop)) =
    (toSheafify Jc ((Functor.const Bcᵒᵖ).obj M)).app z ≫
      (sheafify Jc ((Functor.const Bcᵒᵖ).obj M)).map ((e.hom.app z.unop).op)
  exact (CategoryTheory.Category.id_comp _).symm.trans
    ((toSheafify Jc ((Functor.const Bcᵒᵖ).obj M)).naturality
      ((e.hom.app z.unop).op))
end ConstantCompatibility

section CommaCompatibility
universe vCommaC vCommaD uCommaC uCommaD wA
variable {C0 : Type uCommaC} [Category.{vCommaC} C0] {D0 : Type uCommaD} [Category.{vCommaD} D0]
  (J0 : GrothendieckTopology C0) (U0 : C0 ⥤ D0) (y0 : D0)

set_option backward.defeqAttrib.useBackward true in
private def mapIdentityIso : CostructuredArrow.map (S := U0) (𝟙 y0) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun z => CostructuredArrow.isoMk (Iso.refl _)
      (by simp [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
        CategoryTheory.Category.comp_id]))
    (fun g => by ext; simp [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id])

variable [Functor.IsContinuous (CostructuredArrow.proj U0 y0)
  (cocontinuousOverTopology J0 U0 y0) J0]
variable [(CostructuredArrow.map (S := U0) (𝟙 y0)).IsContinuous
  (cocontinuousOverTopology J0 U0 y0) (cocontinuousOverTopology J0 U0 y0)]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackMapIsoId_hom (H : Sheaf J0 AddCommGrpCat.{wA}) :
    ((Functor.sheafPushforwardContinuousComp'
        (F := CostructuredArrow.map (S := U0) (𝟙 y0))
        (G := CostructuredArrow.proj U0 y0) (Iso.refl (CostructuredArrow.proj U0 y0)) AddCommGrpCat.{wA}
        (cocontinuousOverTopology J0 U0 y0) (cocontinuousOverTopology J0 U0 y0) J0).app H).hom =
      (Functor.sheafPushforwardContinuousId' (mapIdentityIso U0 y0)
        AddCommGrpCat.{wA} (cocontinuousOverTopology J0 U0 y0)).hom.app
        (((CostructuredArrow.proj U0 y0).sheafPushforwardContinuous
          AddCommGrpCat.{wA} (cocontinuousOverTopology J0 U0 y0) J0).obj H) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext z
  simp only [CategoryTheory.Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    CategoryTheory.Functor.sheafPushforwardContinuousId'_hom_app_hom_app]
  rfl

end CommaCompatibility

end PrimedCohomologyIdentity

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable [AlgebraicStack X] [AlgebraicStack Y]

/-- The primed fibre product `(V ×_{y, Y} X)'` of a lisse-étale object `y` along
a smooth morphism `f`. -/
abbrev lisseEtalePrimedSite (f : X ⟶ Y) [Smooth f] (y : lisseEtaleSite Y) :=
  CostructuredArrow (lisseEtaleMap f) y

/-- The projection `pr'` from `(V ×_{y, Y} X)'` to the lisse-étale site of `X`. -/
abbrev lisseEtalePrimedPr (f : X ⟶ Y) [Smooth f] (y : lisseEtaleSite Y) :
    lisseEtalePrimedSite f y ⥤ lisseEtaleSite X :=
  CostructuredArrow.proj (lisseEtaleMap f) y

/-- The Grothendieck topology on `(V ×_{y, Y} X)'` detected by `pr'`. -/
abbrev lisseEtalePrimedTopology (f : X ⟶ Y) [Smooth f] (y : lisseEtaleSite Y) :
    GrothendieckTopology (lisseEtalePrimedSite f y) :=
  cocontinuousOverTopology (lisseEtaleTopology X) (lisseEtaleMap f) y

/-- The pullback of an abelian sheaf along `pr'` to the primed lisse-étale
fibre product. -/
abbrev lisseEtalePrimedPullback (f : X ⟶ Y) [Smooth f] (y : lisseEtaleSite Y)
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u + 1}) :
    Sheaf (lisseEtalePrimedTopology f y) AddCommGrpCat.{u + 1} :=
  ((lisseEtalePrimedPr f y).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (lisseEtalePrimedTopology f y) (lisseEtaleTopology X)).obj H

/-- The primed fibre product `(V ×_{y, Y} X)'` of a flat-fppf object `y` along a
flat morphism `f`. -/
abbrev flatFppfPrimedSite (f : X ⟶ Y) [Flat f] (y : flatFppfSite Y) :=
  CostructuredArrow (flatFppfMap f) y

/-- The projection `pr'` from `(V ×_{y, Y} X)'` to the flat-fppf site of `X`. -/
abbrev flatFppfPrimedPr (f : X ⟶ Y) [Flat f] (y : flatFppfSite Y) :
    flatFppfPrimedSite f y ⥤ flatFppfSite X :=
  CostructuredArrow.proj (flatFppfMap f) y

/-- The Grothendieck topology on the primed flat-fppf fibre product. -/
abbrev flatFppfPrimedTopology (f : X ⟶ Y) [Flat f] (y : flatFppfSite Y) :
    GrothendieckTopology (flatFppfPrimedSite f y) :=
  cocontinuousOverTopology (flatFppfTopology X) (flatFppfMap f) y

/-- The pullback of an abelian sheaf along `pr'` to the primed flat-fppf fibre
product. -/
abbrev flatFppfPrimedPullback (f : X ⟶ Y) [Flat f] (y : flatFppfSite Y)
    (H : Sheaf (flatFppfTopology X) AddCommGrpCat.{u + 1}) :
    Sheaf (flatFppfPrimedTopology f y) AddCommGrpCat.{u + 1} :=
  ((flatFppfPrimedPr f y).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (flatFppfPrimedTopology f y) (flatFppfTopology X)).obj H

/-- Ext-groups of abelian sheaves on a primed lisse-étale fibre product land in
universe `u + 1`. -/
instance lisseEtalePrimedTopology.instHasExt
    (f : X ⟶ Y) [Smooth f] (y : lisseEtaleSite Y) :
    HasExt.{u + 1} (Sheaf (lisseEtalePrimedTopology f y) AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.hasExt _

/-- Ext-groups of abelian sheaves on a primed flat-fppf fibre product land in
universe `u + 1`. -/
instance flatFppfPrimedTopology.instHasExt
    (f : X ⟶ Y) [Flat f] (y : flatFppfSite Y) :
    HasExt.{u + 1} (Sheaf (flatFppfPrimedTopology f y) AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.hasExt _

/-- A morphism of lisse-étale objects induces a continuous functor of primed
fibre products. -/
instance lisseEtalePrimedMap.instIsContinuous
    (f : X ⟶ Y) [Smooth f] {y y' : lisseEtaleSite Y} (φ : y ⟶ y') :
    (CostructuredArrow.map φ).IsContinuous
      (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y') :=
  Functor.isContinuous_of_coverPreserving
    (primedMap_compatiblePreserving (lisseEtaleTopology X) (lisseEtaleMap f) φ)
    (primedMap_coverPreserving (lisseEtaleTopology X) (lisseEtaleMap f) φ)

/-- A morphism of lisse-étale objects induces a cocontinuous functor of primed
fibre products. -/
instance lisseEtalePrimedMap.instIsCocontinuous
    (f : X ⟶ Y) [Smooth f] {y y' : lisseEtaleSite Y} (φ : y ⟶ y') :
    (CostructuredArrow.map φ).IsCocontinuous
      (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y') :=
  primedMap_isCocontinuous (lisseEtaleTopology X) (lisseEtaleMap f) φ

/-- A morphism of flat-fppf objects induces a continuous functor of primed fibre
products. -/
instance flatFppfPrimedMap.instIsContinuous
    (f : X ⟶ Y) [Flat f] {y y' : flatFppfSite Y} (φ : y ⟶ y') :
    (CostructuredArrow.map φ).IsContinuous
      (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y') :=
  Functor.isContinuous_of_coverPreserving
    (primedMap_compatiblePreserving (flatFppfTopology X) (flatFppfMap f) φ)
    (primedMap_coverPreserving (flatFppfTopology X) (flatFppfMap f) φ)

/-- A morphism of flat-fppf objects induces a cocontinuous functor of primed
fibre products. -/
instance flatFppfPrimedMap.instIsCocontinuous
    (f : X ⟶ Y) [Flat f] {y y' : flatFppfSite Y} (φ : y ⟶ y') :
    (CostructuredArrow.map φ).IsCocontinuous
      (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y') :=
  primedMap_isCocontinuous (flatFppfTopology X) (flatFppfMap f) φ

/-- Pointwise right Kan extensions along the opposite of a primed lisse-étale
comparison exist on abelian presheaves. -/
instance lisseEtalePrimedMap.instHasPointwiseRightKanExtension
    (f : X ⟶ Y) [Smooth f] {y y' : lisseEtaleSite Y} (φ : y ⟶ y')
    (P : (lisseEtalePrimedSite f y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (CostructuredArrow.map φ).op.HasPointwiseRightKanExtension P :=
  fun _ ↦ inferInstance

/-- Pointwise right Kan extensions along the opposite of a primed flat-fppf
comparison exist on abelian presheaves. -/
instance flatFppfPrimedMap.instHasPointwiseRightKanExtension
    (f : X ⟶ Y) [Flat f] {y y' : flatFppfSite Y} (φ : y ⟶ y')
    (P : (flatFppfPrimedSite f y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (CostructuredArrow.map φ).op.HasPointwiseRightKanExtension P :=
  fun _ ↦ inferInstance

/-- Continuous pushforward along a primed lisse-étale comparison preserves finite
limits. -/
instance lisseEtalePrimedMap.instSheafPushforwardContinuousPreservesFiniteLimits
    (f : X ⟶ Y) [Smooth f] {y y' : lisseEtaleSite Y} (φ : y ⟶ y') :
    PreservesFiniteLimits
      ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y')) :=
  by
    apply preservesFiniteLimits_of_reflects_of_preserves _
      (sheafToPresheaf _ AddCommGrpCat.{u + 1})

/-- Continuous pushforward along a primed lisse-étale comparison preserves finite
colimits. -/
instance lisseEtalePrimedMap.instSheafPushforwardContinuousPreservesFiniteColimits
    (f : X ⟶ Y) [Smooth f] {y y' : lisseEtaleSite Y} (φ : y ⟶ y') :
    PreservesFiniteColimits
      ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y')) :=
  by
    let adj := (CostructuredArrow.map φ).sheafAdjunctionCocontinuous
      AddCommGrpCat.{u + 1} (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y')
    letI : PreservesColimitsOfSize.{0, 0} _ := adj.leftAdjoint_preservesColimits
    infer_instance

/-- Continuous pushforward along a primed flat-fppf comparison preserves finite
limits. -/
instance flatFppfPrimedMap.instSheafPushforwardContinuousPreservesFiniteLimits
    (f : X ⟶ Y) [Flat f] {y y' : flatFppfSite Y} (φ : y ⟶ y') :
    PreservesFiniteLimits
      ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y')) :=
  by
    apply preservesFiniteLimits_of_reflects_of_preserves _
      (sheafToPresheaf _ AddCommGrpCat.{u + 1})

/-- Continuous pushforward along a primed flat-fppf comparison preserves finite
colimits. -/
instance flatFppfPrimedMap.instSheafPushforwardContinuousPreservesFiniteColimits
    (f : X ⟶ Y) [Flat f] {y y' : flatFppfSite Y} (φ : y ⟶ y') :
    PreservesFiniteColimits
      ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y')) :=
  by
    let adj := (CostructuredArrow.map φ).sheafAdjunctionCocontinuous
      AddCommGrpCat.{u + 1} (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y')
    letI : PreservesColimitsOfSize.{0, 0} _ := adj.leftAdjoint_preservesColimits
    infer_instance

/-- Composing `CostructuredArrow.map φ` with `pr'` at the target recovers `pr'`
at the source. -/
def lisseEtalePrimedPr_comp_map (f : X ⟶ Y) [Smooth f]
    {y y' : lisseEtaleSite Y} (φ : y ⟶ y') :
    CostructuredArrow.map φ ⋙ lisseEtalePrimedPr f y' ≅ lisseEtalePrimedPr f y :=
  Iso.refl _

/-- Composing `CostructuredArrow.map φ` with `pr'` at the target recovers `pr'`
at the source. -/
def flatFppfPrimedPr_comp_map (f : X ⟶ Y) [Flat f]
    {y y' : flatFppfSite Y} (φ : y ⟶ y') :
    CostructuredArrow.map φ ⋙ flatFppfPrimedPr f y' ≅ flatFppfPrimedPr f y :=
  Iso.refl _

/-- Pulling `(pr')⁻¹ H` back along `CostructuredArrow.map φ` recovers the primed
pullback at the source object. -/
def lisseEtalePrimedPullbackMapIso (f : X ⟶ Y) [Smooth f]
    {y y' : lisseEtaleSite Y} (φ : y ⟶ y')
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u + 1}) :
    ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y')).obj
      (lisseEtalePrimedPullback f y' H) ≅
      lisseEtalePrimedPullback f y H :=
  (Functor.sheafPushforwardContinuousComp' (lisseEtalePrimedPr_comp_map f φ)
      AddCommGrpCat.{u + 1} (lisseEtalePrimedTopology f y)
      (lisseEtalePrimedTopology f y') (lisseEtaleTopology X)).app H

/-- Pulling `(pr')⁻¹ H` back along `CostructuredArrow.map φ` recovers the primed
pullback at the source object. -/
def flatFppfPrimedPullbackMapIso (f : X ⟶ Y) [Flat f]
    {y y' : flatFppfSite Y} (φ : y ⟶ y')
    (H : Sheaf (flatFppfTopology X) AddCommGrpCat.{u + 1}) :
    ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y')).obj
      (flatFppfPrimedPullback f y' H) ≅
      flatFppfPrimedPullback f y H :=
  (Functor.sheafPushforwardContinuousComp' (flatFppfPrimedPr_comp_map f φ)
      AddCommGrpCat.{u + 1} (flatFppfPrimedTopology f y)
      (flatFppfPrimedTopology f y') (flatFppfTopology X)).app H

/-- The constant sheaf of integers is preserved by primed lisse-étale
comparison functors. -/
def lisseEtalePrimedConstantPullbackIso (f : X ⟶ Y) [Smooth f]
    {y y' : lisseEtaleSite Y} (φ : y ⟶ y') :
    ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y')).obj
      ((constantSheaf (lisseEtalePrimedTopology f y') AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift ℤ))) ≅
      (constantSheaf (lisseEtalePrimedTopology f y) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift ℤ)) :=
  ((Functor.pushforwardContinuousSheafificationCompatibility (CostructuredArrow.map φ)
        AddCommGrpCat.{u + 1} (lisseEtalePrimedTopology f y)
        (lisseEtalePrimedTopology f y')).app
      ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).symm ≪≫
    (presheafToSheaf (lisseEtalePrimedTopology f y) AddCommGrpCat.{u + 1}).mapIso
      ((Functor.constCompWhiskeringLeftIso
          (lisseEtalePrimedSite f y)ᵒᵖ (CostructuredArrow.map φ).op).app
        (AddCommGrpCat.of (ULift ℤ)))

/-- The constant sheaf of integers is preserved by primed flat-fppf comparison
functors. -/
def flatFppfPrimedConstantPullbackIso (f : X ⟶ Y) [Flat f]
    {y y' : flatFppfSite Y} (φ : y ⟶ y') :
    ((CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y')).obj
      ((constantSheaf (flatFppfPrimedTopology f y') AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift ℤ))) ≅
      (constantSheaf (flatFppfPrimedTopology f y) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift ℤ)) :=
  ((Functor.pushforwardContinuousSheafificationCompatibility (CostructuredArrow.map φ)
        AddCommGrpCat.{u + 1} (flatFppfPrimedTopology f y)
        (flatFppfPrimedTopology f y')).app
      ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).symm ≪≫
    (presheafToSheaf (flatFppfPrimedTopology f y) AddCommGrpCat.{u + 1}).mapIso
      ((Functor.constCompWhiskeringLeftIso
          (flatFppfPrimedSite f y)ᵒᵖ (CostructuredArrow.map φ).op).app
        (AddCommGrpCat.of (ULift ℤ)))

/-- Restriction of primed-site cohomology along a morphism of lisse-étale
objects. -/
def lisseEtalePrimedCohomologyMap (f : X ⟶ Y) [Smooth f]
    {y y' : lisseEtaleSite Y} (φ : y ⟶ y')
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u + 1}) (p : ℕ) :
    ((lisseEtalePrimedPullback f y' H).H p) →+
      ((lisseEtalePrimedPullback f y H).H p) :=
  let Gu :=
    (CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (lisseEtalePrimedTopology f y) (lisseEtalePrimedTopology f y')
  ((Ext.mk₀ (lisseEtalePrimedConstantPullbackIso f φ).inv).precomp
      (lisseEtalePrimedPullback f y H) (zero_add p)).comp
    (((Ext.mk₀ (lisseEtalePrimedPullbackMapIso f φ H).hom).postcomp
        (Gu.obj
          ((constantSheaf (lisseEtalePrimedTopology f y') AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift ℤ)))) (add_zero p)).comp
      (Gu.mapExtAddHom
        ((constantSheaf (lisseEtalePrimedTopology f y') AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift ℤ)))
        (lisseEtalePrimedPullback f y' H) p))

/-- Restriction of primed-site cohomology along a morphism of flat-fppf
objects. -/
def flatFppfPrimedCohomologyMap (f : X ⟶ Y) [Flat f]
    {y y' : flatFppfSite Y} (φ : y ⟶ y')
    (H : Sheaf (flatFppfTopology X) AddCommGrpCat.{u + 1}) (p : ℕ) :
    ((flatFppfPrimedPullback f y' H).H p) →+
      ((flatFppfPrimedPullback f y H).H p) :=
  let Gu :=
    (CostructuredArrow.map φ).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (flatFppfPrimedTopology f y) (flatFppfPrimedTopology f y')
  ((Ext.mk₀ (flatFppfPrimedConstantPullbackIso f φ).inv).precomp
      (flatFppfPrimedPullback f y H) (zero_add p)).comp
    (((Ext.mk₀ (flatFppfPrimedPullbackMapIso f φ H).hom).postcomp
        (Gu.obj
          ((constantSheaf (flatFppfPrimedTopology f y') AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift ℤ)))) (add_zero p)).comp
      (Gu.mapExtAddHom
        ((constantSheaf (flatFppfPrimedTopology f y') AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift ℤ)))
        (flatFppfPrimedPullback f y' H) p))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the identity induces the identity on primed lisse-étale cohomology. -/
theorem lisseEtalePrimedCohomologyMap_id (f : X ⟶ Y) [Smooth f] (y : lisseEtaleSite Y)
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u + 1}) (p : ℕ) :
    lisseEtalePrimedCohomologyMap f (𝟙 y) H p = AddMonoidHom.id _ := by
  let a := CategoryTheory.Functor.sheafPushforwardContinuousId'
    (PrimedCohomologyIdentity.mapIdentityIso (lisseEtaleMap f) y) AddCommGrpCat.{u + 1}
    (lisseEtalePrimedTopology f y)
  have hC : (lisseEtalePrimedConstantPullbackIso f (𝟙 y)).inv = a.inv.app _ := by
    change (presheafToSheaf (lisseEtalePrimedTopology f y) AddCommGrpCat.{u + 1}).map
      (𝟙 _) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
    exact PrimedCohomologyIdentity.constantCompatibilityIsoId _ _ (PrimedCohomologyIdentity.mapIdentityIso (lisseEtaleMap f) y) _
  have hH : (lisseEtalePrimedPullbackMapIso f (𝟙 y) H).hom = a.hom.app _ :=
    PrimedCohomologyIdentity.pullbackMapIsoId_hom (lisseEtaleTopology X) (lisseEtaleMap f) y H
  ext e : 1
  change (Ext.mk₀ _).comp ((e.mapExactFunctor _).comp (Ext.mk₀ _) (add_zero p))
    (zero_add p) = e
  erw [hC, hH]
  exact PrimedCohomologyIdentity.cancelMapExactFunctorIsoId _ a e

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the identity induces the identity on primed flat-fppf cohomology. -/
theorem flatFppfPrimedCohomologyMap_id (f : X ⟶ Y) [Flat f] (y : flatFppfSite Y)
    (H : Sheaf (flatFppfTopology X) AddCommGrpCat.{u + 1}) (p : ℕ) :
    flatFppfPrimedCohomologyMap f (𝟙 y) H p = AddMonoidHom.id _ := by
  let a := CategoryTheory.Functor.sheafPushforwardContinuousId'
    (PrimedCohomologyIdentity.mapIdentityIso (flatFppfMap f) y) AddCommGrpCat.{u + 1}
    (flatFppfPrimedTopology f y)
  have hC : (flatFppfPrimedConstantPullbackIso f (𝟙 y)).inv = a.inv.app _ := by
    change (presheafToSheaf (flatFppfPrimedTopology f y) AddCommGrpCat.{u + 1}).map
      (𝟙 _) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
    exact PrimedCohomologyIdentity.constantCompatibilityIsoId _ _ (PrimedCohomologyIdentity.mapIdentityIso (flatFppfMap f) y) _
  have hH : (flatFppfPrimedPullbackMapIso f (𝟙 y) H).hom = a.hom.app _ :=
    PrimedCohomologyIdentity.pullbackMapIsoId_hom (flatFppfTopology X) (flatFppfMap f) y H
  ext e : 1
  change (Ext.mk₀ _).comp ((e.mapExactFunctor _).comp (Ext.mk₀ _) (add_zero p))
    (zero_add p) = e
  erw [hC, hH]
  exact PrimedCohomologyIdentity.cancelMapExactFunctorIsoId _ a e

/-- The presheaf sending a lisse-étale object `y` of `Y` to
`H^p((V ×_{y, Y} X)', (pr')⁻¹ H)`. -/
def lisseEtaleHigherDirectImagePresheaf (f : X ⟶ Y) [Smooth f]
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u + 1}) (p : ℕ) :
    (lisseEtaleSite Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj y := AddCommGrpCat.of ((lisseEtalePrimedPullback f y.unop H).H p)
  map g := AddCommGrpCat.ofHom (lisseEtalePrimedCohomologyMap f g.unop H p)
  map_id y := by
    change AddCommGrpCat.ofHom (lisseEtalePrimedCohomologyMap f (𝟙 y.unop) H p) = 𝟙 _
    rw [lisseEtalePrimedCohomologyMap_id]
    rfl
  map_comp := sorry

/-- The value of `lisseEtaleHigherDirectImagePresheaf f H p` at `y` is global
cohomology of the primed pullback of `H`. -/
theorem lisseEtaleHigherDirectImagePresheaf_obj (f : X ⟶ Y) [Smooth f]
    (H : Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u + 1}) (p : ℕ)
    (y : lisseEtaleSite Y) :
    (lisseEtaleHigherDirectImagePresheaf f H p).obj (op y) =
      AddCommGrpCat.of ((lisseEtalePrimedPullback f y H).H p) :=
  rfl

/-- The presheaf sending a flat-fppf object `y` of `Y` to
`H^p((V ×_{y, Y} X)', (pr')⁻¹ H)`. -/
def flatFppfHigherDirectImagePresheaf (f : X ⟶ Y) [Flat f]
    (H : Sheaf (flatFppfTopology X) AddCommGrpCat.{u + 1}) (p : ℕ) :
    (flatFppfSite Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj y := AddCommGrpCat.of ((flatFppfPrimedPullback f y.unop H).H p)
  map g := AddCommGrpCat.ofHom (flatFppfPrimedCohomologyMap f g.unop H p)
  map_id y := by
    change AddCommGrpCat.ofHom (flatFppfPrimedCohomologyMap f (𝟙 y.unop) H p) = 𝟙 _
    rw [flatFppfPrimedCohomologyMap_id]
    rfl
  map_comp := sorry

/-- The value of `flatFppfHigherDirectImagePresheaf f H p` at `y` is global
cohomology of the primed pullback of `H`. -/
theorem flatFppfHigherDirectImagePresheaf_obj (f : X ⟶ Y) [Flat f]
    (H : Sheaf (flatFppfTopology X) AddCommGrpCat.{u + 1}) (p : ℕ)
    (y : flatFppfSite Y) :
    (flatFppfHigherDirectImagePresheaf f H p).obj (op y) =
      AddCommGrpCat.of ((flatFppfPrimedPullback f y H).H p) :=
  rfl

end AlgebraicGeometry.AlgebraicStack
