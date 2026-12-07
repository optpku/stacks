module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Pi.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Ambient
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Module.InverseImage.Exact
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.CategoryTheory.Sites.Family.Localization
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.DirectSum

/-!
# Ringed localization at a semi-representable family

The ringed site `(C / K, O_K)` with `O_K = j⁻¹ O_C` is built on the unringed site
`OverSite K`, together with the product decomposition of modules
and the morphisms of ringed topoi `j` and `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.SemiRepresentableFamily

noncomputable section

universe ι u v w z

namespace RingedSite.Localization.AtSR

open SemiRepresentableFamily (OverSite overTopology overIncl overMap forget_comp_incl overMap_comp_incl)

variable {X : RingedSite.{u, v, w}}

/-- The structure sheaf `O_K = j⁻¹ O_C` of the localization of a ringed site at
`K : SR(C)`. -/
abbrev ringSheaf (K : Limits.FormalCoproduct.{ι} X.carrier) :
    Sheaf (overTopology X.siteTopology K) RingCat.{w} :=
  Cocontinuous.inverseImageRingSheaf (SemiRepresentableFamily.forget K) X.structureSheaf

/-- The ringed site `(C / K, O_K)` obtained by localizing a ringed site at a
semi-representable family. -/
def site (K : Limits.FormalCoproduct.{ι} X.carrier) :
    RingedSite.{max ι u v, max ι u v, w} :=
  ofRingSheaf (overTopology X.siteTopology K) (ringSheaf K)

/-- The structure sheaf of `site K` is the continuous inverse image `j⁻¹ O_C`. -/
theorem structureSheaf_spec (K : Limits.FormalCoproduct.{ι} X.carrier) :
    (site K).structureSheaf = ringSheaf K :=
  rfl

/-- The comparison `incl^* O_K ≅ O.over (K.obj i)` induced by
`forget_comp_incl : overIncl i ⋙ forget K ≅ Over.forget (K.obj i)`. -/
def componentRingIso (K : Limits.FormalCoproduct.{ι} X.carrier) (i : K.I) :
    X.structureSheaf.over (K.obj i) ≅
      (@Functor.sheafPushforwardContinuous _ _ _ _ (overIncl K i) RingCat.{w} _
        (X.siteTopology.over (K.obj i)) (overTopology X.siteTopology K)
        (CategoryTheory.Sigma.incl_isContinuous
          (fun index : K.I ↦ X.siteTopology.over (K.obj index)) i)).obj (ringSheaf K) :=
  (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (forget_comp_incl K i) RingCat.{w} _
    (X.siteTopology.over (K.obj i)) (overTopology X.siteTopology K) X.siteTopology
    (CategoryTheory.Sigma.incl_isContinuous
      (fun index : K.I ↦ X.siteTopology.over (K.obj index)) i)
    inferInstance inferInstance).symm.app X.structureSheaf

/-- The coefficient map for component restriction is the identity on the
ring of sections at each slice object. -/
theorem componentRingIso_hom_app (K : Limits.FormalCoproduct.{ι} X.carrier)
    (i : K.I) (V : (Over (K.obj i))ᵒᵖ) :
    ((componentRingIso K i).hom.hom.app V).hom =
      RingHom.id (X.structureSheaf.obj.obj (op V.unop.left)) := by
  change (X.structureSheaf.obj.map (𝟙 _)).hom = _
  simp only [CategoryTheory.Functor.map_id]
  rfl

/-- Restriction of modules on `(C / K, O_K)` to the slice summand `C / K.obj i`,
using `forget_comp_incl` as the coefficient map. -/
def component (K : Limits.FormalCoproduct.{ι} X.carrier) (i : K.I) :
    SheafOfModules.{z} (ringSheaf K) ⥤
      SheafOfModules.{z} (X.structureSheaf.over (K.obj i)) :=
  @SheafOfModules.pushforward _ _ _ _
    (X.siteTopology.over (K.obj i)) (overTopology X.siteTopology K) (overIncl K i) _ _
    (CategoryTheory.Sigma.incl_isContinuous
      (fun index : K.I ↦ X.siteTopology.over (K.obj index)) i)
    (componentRingIso K i).hom

/-- The product-decomposition functor `Mod(O_K) ⥤ ∏ᵢ Mod(O_{U_i})`. -/
def modulesEquivFunctor (K : Limits.FormalCoproduct.{ι} X.carrier) :
    SheafOfModules.{z} (ringSheaf K) ⥤
      ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i)) where
  obj M i := (component K i).obj M
  map f i := (component K i).map f
  map_id M := by
    funext i
    exact (component K i).map_id M
  map_comp f g := by
    funext i
    exact (component K i).map_comp f g

/-- The restriction map of a glued presheaf of modules along a morphism of `C / K`. -/
def glueHom (K : Limits.FormalCoproduct.{ι} X.carrier)
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i))) :
    ∀ {x y : OverSite K} (f : CategoryTheory.Sigma.SigmaHom y x),
      (F x.1).val.obj (op x.2) ⟶
        (_root_.ModuleCat.restrictScalars (((ringSheaf K).obj).map
          (Quiver.Hom.op (f : y ⟶ x))).hom).obj
          ((F y.1).val.obj (op y.2))
  | _, _, .mk g => (F _).val.map g.op

/-- Underlying presheaf of modules obtained by gluing an `I`-indexed family of
modules on the slice sites `C / K.obj i`. -/
def glueVal (K : Limits.FormalCoproduct.{ι} X.carrier)
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i))) :
    PresheafOfModules.{z} (ringSheaf K).obj where
  obj U := (F U.unop.1).val.obj (op U.unop.2)
  map {U V} f := glueHom K F (Quiver.Hom.unop f)
  map_id U := by
    rcases U with ⟨⟨i, U⟩⟩
    exact (F i).val.map_id (op U)
  map_comp := by
    intro U V W f g
    rcases U with ⟨⟨i, U⟩⟩
    rcases V with ⟨⟨j, V⟩⟩
    rcases W with ⟨⟨k, W⟩⟩
    rcases f with ⟨f⟩
    cases f with | mk f =>
      rcases g with ⟨g⟩
      cases g with | mk g =>
        exact (F i).val.map_comp f.op g.op

/-- Glue an `I`-indexed family of modules on the slices `C / K.obj i` to a module on
`(C / K, O_K)`. -/
def glue (K : Limits.FormalCoproduct.{ι} X.carrier)
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i))) :
    SheafOfModules.{z} (ringSheaf K) where
  val := glueVal K F
  isSheaf := by
    let F' : ∀ i : K.I, Sheaf (X.siteTopology.over (K.obj i)) AddCommGrpCat.{z} :=
      fun i ↦ ⟨(F i).val.presheaf, (F i).isSheaf⟩
    let e : (glueVal K F).presheaf ≅
        CategoryTheory.Sigma.gluePresheaf (fun i : K.I ↦ X.siteTopology.over (K.obj i)) F' :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
        intro U V f
        rcases U with ⟨⟨i, U⟩⟩
        rcases V with ⟨⟨j, V⟩⟩
        rcases f with ⟨f⟩
        cases f with | mk f =>
          simp [glueVal, glueHom, CategoryTheory.Sigma.gluePresheaf,
            CategoryTheory.Sigma.glueMap, PresheafOfModules.presheaf, F'])
    exact (Presheaf.isSheaf_of_iso_iff e).mpr
      (CategoryTheory.Sigma.gluePresheaf_isSheaf
        (fun i : K.I ↦ X.siteTopology.over (K.obj i)) F')

/-- A morphism of families of slice modules induces a morphism of the glued modules. -/
def glueMap (K : Limits.FormalCoproduct.{ι} X.carrier)
    {F G : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i))}
    (f : F ⟶ G) : glue K F ⟶ glue K G where
  val :=
    { app := fun U ↦ (f U.unop.1).val.app (op U.unop.2)
      naturality := by
        intro U V g
        rcases U with ⟨⟨i, U⟩⟩
        rcases V with ⟨⟨j, V⟩⟩
        rcases g with ⟨g⟩
        cases g with | mk g =>
          exact (f i).val.naturality g.op }

/-- The inverse product-decomposition functor `∏ᵢ Mod(O_{U_i}) ⥤ Mod(O_K)`. -/
def modulesEquivInverse (K : Limits.FormalCoproduct.{ι} X.carrier) :
    (∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i))) ⥤
      SheafOfModules.{z} (ringSheaf K) where
  obj F := glue K F
  map f := glueMap K f
  map_id F := by
    ext U x
    rfl
  map_comp f g := by
    ext U x
    rfl

/-- The identity-on-objects comparison from a module on `C / K` to the glue of its
slice restrictions. -/
def modulesUnitApp (K : Limits.FormalCoproduct.{ι} X.carrier)
    (M : SheafOfModules.{z} (ringSheaf K)) :
    M ⟶ (modulesEquivInverse K).obj ((modulesEquivFunctor K).obj M) where
  val :=
    { app := fun U ↦
        (_root_.ModuleCat.restrictScalarsId'App
          (((componentRingIso K U.unop.1).hom.hom.app (op U.unop.2)).hom)
          (componentRingIso_hom_app K U.unop.1 (op U.unop.2))
          (M.val.obj U)).inv
      naturality := by
        intro U V f
        rcases U with ⟨⟨i, U⟩⟩
        rcases V with ⟨⟨j, V⟩⟩
        rcases f with ⟨f⟩
        cases f with | mk f =>
          ext x
          rfl }

/-- The inverse identity-on-objects comparison from the glue of slice restrictions
back to a module on `C / K`. -/
def modulesUnitInvApp (K : Limits.FormalCoproduct.{ι} X.carrier)
    (M : SheafOfModules.{z} (ringSheaf K)) :
    (modulesEquivInverse K).obj ((modulesEquivFunctor K).obj M) ⟶ M where
  val :=
    { app := fun U ↦
        (_root_.ModuleCat.restrictScalarsId'App
          (((componentRingIso K U.unop.1).hom.hom.app (op U.unop.2)).hom)
          (componentRingIso_hom_app K U.unop.1 (op U.unop.2))
          (M.val.obj U)).hom
      naturality := by
        intro U V f
        rcases U with ⟨⟨i, U⟩⟩
        rcases V with ⟨⟨j, V⟩⟩
        rcases f with ⟨f⟩
        cases f with | mk f =>
          ext x
          rfl }

/-- The identity-on-objects comparison from a family of slice modules to the
restrictions of its glue. -/
def modulesCounitApp (K : Limits.FormalCoproduct.{ι} X.carrier)
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i))) :
    (modulesEquivFunctor K).obj ((modulesEquivInverse K).obj F) ⟶ F :=
  fun i ↦
    { val :=
        { app := fun Y ↦
            (_root_.ModuleCat.restrictScalarsId'App
              (((componentRingIso K i).hom.hom.app Y).hom)
              (componentRingIso_hom_app K i Y)
              ((F i).val.obj Y)).hom
          naturality := by
            intro U V f
            ext x
            rfl } }

/-- The inverse identity-on-objects comparison from a family of slice modules to the
restrictions of its glue. -/
def modulesCounitInvApp (K : Limits.FormalCoproduct.{ι} X.carrier)
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i))) :
    F ⟶ (modulesEquivFunctor K).obj ((modulesEquivInverse K).obj F) :=
  fun i ↦
    { val :=
        { app := fun Y ↦
            (_root_.ModuleCat.restrictScalarsId'App
              (((componentRingIso K i).hom.hom.app Y).hom)
              (componentRingIso_hom_app K i Y)
              ((F i).val.obj Y)).inv
          naturality := by
            intro U V f
            ext x
            rfl } }

/-- The decomposition `Mod(O_K) ≌ ∏ᵢ Mod(O_{U_i})` of modules on the localization
of a ringed site at `K = {U_i}`. -/
def modulesEquiv (K : Limits.FormalCoproduct.{ι} X.carrier) :
    SheafOfModules.{z} (ringSheaf K) ≌
      ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i)) where
  functor := modulesEquivFunctor K
  inverse := modulesEquivInverse K
  unitIso := NatIso.ofComponents
    (fun M ↦
      { hom := modulesUnitApp K M
        inv := modulesUnitInvApp K M
        hom_inv_id := by ext U x; rfl
        inv_hom_id := by ext U x; rfl })
    (by intro M N f; ext U x; rfl)
  counitIso := NatIso.ofComponents
    (fun F ↦
      { hom := modulesCounitApp K F
        inv := modulesCounitInvApp K F
        hom_inv_id := by ext i U x; rfl
        inv_hom_id := by ext i U x; rfl })
    (by intro F G f; ext i U x; rfl)
  functor_unitIso_comp := by intro M; ext i U x; rfl

/-- Evaluation of the product decomposition on objects. -/
theorem modulesEquiv_functor_obj (K : Limits.FormalCoproduct.{ι} X.carrier)
    (M : SheafOfModules.{z} (ringSheaf K)) (i : K.I) :
    ((modulesEquiv K).functor.obj M) i = (component K i).obj M :=
  rfl

/-- Continuity of `j : C / K ⥤ C` on the packaged ringed site `site K`. -/
instance forget_isContinuous_site (K : Limits.FormalCoproduct.{ι} X.carrier) :
    (SemiRepresentableFamily.forget K).IsContinuous
      (site K).siteTopology X.siteTopology :=
  SemiRepresentableFamily.forget_isContinuous X.siteTopology K

/-- Cocontinuity of `j : C / K ⥤ C` on the packaged ringed site `site K`. -/
instance forget_isCocontinuous_site (K : Limits.FormalCoproduct.{ι} X.carrier) :
    (SemiRepresentableFamily.forget K).IsCocontinuous
      (site K).siteTopology X.siteTopology :=
  SemiRepresentableFamily.forget_isCocontinuous X.siteTopology K

/-- Continuity of the site functor of `φ : K ⟶ L` on packaged ringed sites. -/
instance overMap_isContinuous_site {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) :
    (overMap φ).IsContinuous (site K).siteTopology (site L).siteTopology :=
  SemiRepresentableFamily.overMap_isContinuous X.siteTopology φ

/-- Cocontinuity of the site functor of `φ : K ⟶ L` on packaged ringed sites. -/
instance overMap_isCocontinuous_site {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) :
    (overMap φ).IsCocontinuous (site K).siteTopology (site L).siteTopology :=
  SemiRepresentableFamily.overMap_isCocontinuous X.siteTopology φ

/-- Restricting `forget L` along `overMap φ` recovers `forget K`. -/
def forget_comp_overMap {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L) :
    overMap φ ⋙ SemiRepresentableFamily.forget L ≅ SemiRepresentableFamily.forget K :=
  CategoryTheory.Sigma.natIso fun i ↦
    (Functor.associator (overIncl K i) (overMap φ) (SemiRepresentableFamily.forget L)).symm ≪≫
    Functor.isoWhiskerRight (overMap_comp_incl φ i) (SemiRepresentableFamily.forget L) ≪≫
    Functor.associator (Over.map (φ.φ i)) (overIncl L (φ.f i))
      (SemiRepresentableFamily.forget L) ≪≫
    Functor.isoWhiskerLeft (Over.map (φ.φ i)) (forget_comp_incl L (φ.f i)) ≪≫
    Over.mapForget (φ.φ i) ≪≫
    (forget_comp_incl K i).symm

/-- The identification `O_K ≅ f⁻¹ O_L` for an SR-morphism `φ : K ⟶ L`. -/
def mapRingSheafIso {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L) :
    ringSheaf K ≅
      Cocontinuous.inverseImageRingSheaf
        (J := overTopology X.siteTopology K) (K := overTopology X.siteTopology L)
        (overMap φ) (ringSheaf L) :=
  (Functor.sheafPushforwardContinuousComp' (forget_comp_overMap φ) RingCat.{w}
    (overTopology X.siteTopology K) (overTopology X.siteTopology L)
    X.siteTopology).symm.app X.structureSheaf

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient comparison for relocalization acts identically on sections. -/
theorem mapRingSheafIso_hom_app {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) (V : (OverSite K)ᵒᵖ) :
    ((mapRingSheafIso φ).hom.hom.app V).hom =
      RingHom.id (X.structureSheaf.obj.obj (op V.unop.2.left)) := by
  have h : (forget_comp_overMap φ).hom.app V.unop = 𝟙 V.unop.2.left := by
    rcases V with ⟨⟨i, V⟩⟩
    simp [forget_comp_overMap, overMap_comp_incl, forget_comp_incl, Over.mapForget]
    change 𝟙 V.left ≫ (SemiRepresentableFamily.forget L).map
      (𝟙 (⟨φ.f i, Over.mk (V.hom ≫ φ.φ i)⟩ : OverSite L)) ≫
        𝟙 V.left ≫ 𝟙 V.left = 𝟙 V.left
    erw [CategoryTheory.Functor.map_id]
    change 𝟙 V.left ≫ 𝟙 V.left ≫ 𝟙 V.left ≫ 𝟙 V.left = 𝟙 V.left
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
  change (X.structureSheaf.obj.map ((forget_comp_overMap φ).hom.app V.unop).op).hom = _
  rw [h]
  change (X.structureSheaf.obj.map (𝟙 (op V.unop.2.left))).hom = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The localization morphism of ringed topoi
`j : (Sh(C / K), O_K) ⟶ (Sh(C), O_C)`. -/
def toAmbient (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι u v, w}]
    [HasSheafify (overTopology X.siteTopology K) (Type w)]
    [∀ P : (OverSite K)ᵒᵖ ⥤ Type w,
      (SemiRepresentableFamily.forget K).op.HasPointwiseRightKanExtension P]
    [(overTopology X.siteTopology K).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    [h_forget : (SemiRepresentableFamily.forget K).IsCocontinuous
      (site K).siteTopology X.siteTopology] :
    ToposHom (site K) X :=
  @Cocontinuous.toRingedTopos (site K) X
    (SemiRepresentableFamily.forget K) h_forget inferInstance
    inferInstance inferInstance inferInstance
    (𝟙 ((SemiRepresentableFamily.forget K).op ⋙ X.structureSheaf.obj))

/-- The structure-presheaf map of an SR-morphism, the underlying map of
`O_K ≅ f⁻¹ O_L`. -/
def mapStructurePresheafHom {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L) :
    (overMap φ).op ⋙ (site L).structureSheaf.obj ⟶ (site K).structureSheaf.obj :=
  (mapRingSheafIso φ).inv.hom

/-- The morphism of ringed topoi
`f : (Sh(C / K), O_K) ⟶ (Sh(C / L), O_L)` induced by `φ : K ⟶ L` in `SR(C)`. -/
def map {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L)
    [UnivLE.{max ι u v, w}]
    [HasSheafify (overTopology X.siteTopology K) (Type w)]
    [∀ P : (OverSite K)ᵒᵖ ⥤ Type w,
      (overMap φ).op.HasPointwiseRightKanExtension P]
    [(overTopology X.siteTopology K).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    [(overTopology X.siteTopology L).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    [h_map : (overMap φ).IsCocontinuous (site K).siteTopology (site L).siteTopology] :
    ToposHom (site K) (site L) :=
  @Cocontinuous.toRingedTopos (site K) (site L)
    (overMap φ) h_map inferInstance
    inferInstance inferInstance inferInstance
    (mapStructurePresheafHom φ)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image structure map of `toAmbient` is an isomorphism, encoding
`O_K = j⁻¹ O_C`. -/
theorem toAmbient_structureMap_isIso (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι u v, w}]
    [HasSheafify (overTopology X.siteTopology K) (Type w)]
    [∀ P : (OverSite K)ᵒᵖ ⥤ Type w,
      (SemiRepresentableFamily.forget K).op.HasPointwiseRightKanExtension P]
    [(overTopology X.siteTopology K).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})] :
    IsIso (toAmbient K).structureMap := by
  letI := forget_isCocontinuous_site (X := X) K
  apply (isIso_iff_of_reflects_iso _
    (sheafCompose (overTopology X.siteTopology K) (CategoryTheory.forget RingCat.{w}))).mp
  change IsIso (Cocontinuous.ringUnderlyingStructureMap (X := site (X := X) K) (Y := X)
    (SemiRepresentableFamily.forget K) (𝟙 _))
  haveI : IsIso (Cocontinuous.underlyingStructureMap (X := site (X := X) K) (Y := X)
      (SemiRepresentableFamily.forget K) (𝟙 _)) := by
    unfold Cocontinuous.underlyingStructureMap
    rw [Adjunction.homEquiv_counit]
    infer_instance
  unfold Cocontinuous.ringUnderlyingStructureMap
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image structure map of `map φ` is an isomorphism, encoding
`O_K = f⁻¹ O_L`. -/
theorem map_structureMap_isIso {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L)
    [UnivLE.{max ι u v, w}]
    [HasSheafify (overTopology X.siteTopology K) (Type w)]
    [∀ P : (OverSite K)ᵒᵖ ⥤ Type w,
      (overMap φ).op.HasPointwiseRightKanExtension P]
    [(overTopology X.siteTopology K).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    [(overTopology X.siteTopology L).HasSheafCompose (CategoryTheory.forget RingCat.{w})] :
    IsIso (map φ).structureMap := by
  letI := overMap_isCocontinuous_site (X := X) φ
  haveI : IsIso (mapStructurePresheafHom φ) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ RingCat.{w}).map (mapRingSheafIso φ).inv))
  apply (isIso_iff_of_reflects_iso _
    (sheafCompose (overTopology X.siteTopology K) (CategoryTheory.forget RingCat.{w}))).mp
  change IsIso (Cocontinuous.ringUnderlyingStructureMap (X := site (X := X) K) (Y := site (X := X) L) (overMap φ)
    (mapStructurePresheafHom φ))
  haveI : IsIso (Cocontinuous.underlyingStructureMap (X := site (X := X) K) (Y := site (X := X) L) (overMap φ)
      (mapStructurePresheafHom φ)) := by
    unfold Cocontinuous.underlyingStructureMap
    rw [Adjunction.homEquiv_counit]
    infer_instance
  unfold Cocontinuous.ringUnderlyingStructureMap
  infer_instance

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient extension presheaf has sections given by sums over pairs
consisting of a family component and an arrow into that component. -/
def moduleLowerShriekPresheaf (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι v, z}] :
    SheafOfModules.{z} (ringSheaf K) ⥤ PresheafOfModules.{z} X.structureSheaf.obj where
  obj G :=
    { obj V := ∐ fun lift : Σ i : K.I, V.unop ⟶ K.obj i ↦
        G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
      map {V W} restriction := Limits.Sigma.desc
        (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj V))
        (f := fun lift : Σ i : K.I, V.unop ⟶ K.obj i ↦
          G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)) fun lift ↦
        let source := G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
        let destination :=
          (_root_.ModuleCat.restrictScalars (X.structureSheaf.obj.map restriction).hom).obj
            (∐ fun target : Σ i : K.I, W.unop ⟶ K.obj i ↦
              (G.val.obj (op ⟨target.1, Over.mk target.2⟩) :
                _root_.ModuleCat.{z} (X.structureSheaf.obj.obj W)))
        @_root_.ModuleCat.ofHom _ _ source destination
          source.isAddCommGroup source.isModule
          destination.isAddCommGroup destination.isModule
          { toFun := fun element ↦
              Limits.Sigma.ι (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj W))
                (fun target : Σ i : K.I, W.unop ⟶ K.obj i ↦
                  G.val.obj (op ⟨target.1, Over.mk target.2⟩))
                ⟨lift.1, restriction.unop ≫ lift.2⟩
                (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                  (Over.homMk (U := Over.mk (restriction.unop ≫ lift.2))
                    (V := Over.mk lift.2) restriction.unop (by rfl)) :
                    (⟨lift.1, Over.mk (restriction.unop ≫ lift.2)⟩ : OverSite K) ⟶
                      ⟨lift.1, Over.mk lift.2⟩)) element)
            map_add' := by intros; simp only [map_add]
            map_smul' := by
              intro r x
              let j := Limits.Sigma.ι (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj W))
                (fun target : Σ i : K.I, W.unop ⟶ K.obj i ↦
                  G.val.obj (op ⟨target.1, Over.mk target.2⟩))
                ⟨lift.1, restriction.unop ≫ lift.2⟩
              let g := G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                (Over.homMk (U := Over.mk (restriction.unop ≫ lift.2))
                  (V := Over.mk lift.2) restriction.unop (by rfl)) :
                  (⟨lift.1, Over.mk (restriction.unop ≫ lift.2)⟩ : OverSite K) ⟶
                    ⟨lift.1, Over.mk lift.2⟩))
              change j (g (r • x)) = (X.structureSheaf.obj.map restriction).hom r • j (g x)
              rw [show g (r • x) = (X.structureSheaf.obj.map restriction).hom r • g x from
                G.val.map_smul _ r x]
              exact j.hom.map_smul _ _ }
      map_id := by
        intro V
        apply Limits.Sigma.hom_ext
        rintro ⟨i, arrow⟩
        simp only [Limits.Sigma.ι_desc]
        ext x
        let S : (Σ i : K.I, V.unop ⟶ K.obj i) →
            _root_.ModuleCat.{z} (X.structureSheaf.obj.obj V) :=
          fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
        have h (a : V.unop ⟶ K.obj i) (e : a = arrow)
            (q : Over.mk a ⟶ Over.mk arrow) (hq : q.left = 𝟙 V.unop) :
            (Limits.Sigma.ι S ⟨i, a⟩)
              (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk q)) x) =
                (Limits.Sigma.ι S ⟨i, arrow⟩) x := by
          subst a
          have eq : q = 𝟙 _ := by ext; exact hq
          subst q
          change (Limits.Sigma.ι S ⟨i, arrow⟩) (G.val.map (𝟙 _) x) = _
          rw [G.val.map_id]
          rfl
        exact h ((𝟙 V).unop ≫ arrow) (by simp) (Over.homMk (𝟙 V).unop (by rfl)) rfl
      map_comp := by
        intro V W T f g
        apply Limits.Sigma.hom_ext
        rintro ⟨i, arrow⟩
        simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
        ext x
        let S (V : X.carrierᵒᵖ) : (Σ i : K.I, V.unop ⟶ K.obj i) →
            _root_.ModuleCat.{z} (X.structureSheaf.obj.obj V) :=
          fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
        let qf : Over.mk (f.unop ≫ arrow) ⟶ Over.mk arrow :=
          Over.homMk f.unop (by rfl)
        let qg : Over.mk (g.unop ≫ f.unop ≫ arrow) ⟶ Over.mk (f.unop ≫ arrow) :=
          Over.homMk g.unop (by rfl)
        have h (a : T.unop ⟶ K.obj i) (e : a = g.unop ≫ f.unop ≫ arrow)
            (q : Over.mk a ⟶ Over.mk arrow) (hq : q.left = g.unop ≫ f.unop) :
            (Limits.Sigma.ι (S T) ⟨i, a⟩)
              (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk q)) x) =
                (Limits.Sigma.ι (S T) ⟨i, g.unop ≫ f.unop ≫ arrow⟩)
                  (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qg))
                    (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qf)) x)) := by
          subst a
          have eq : q = qg ≫ qf := by ext; exact hq
          subst q
          change (Limits.Sigma.ι (S T) ⟨i, g.unop ≫ f.unop ≫ arrow⟩)
            (G.val.map ((Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qf)) ≫
              (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qg))) x) = _
          rw [G.val.map_comp_apply]
        change (Limits.Sigma.ι (S T) ⟨i, (f ≫ g).unop ≫ arrow⟩)
          (G.val.map (X := op ⟨i, Over.mk arrow⟩) _ x) =
          (Limits.Sigma.desc (f := S W)
            (P := (_root_.ModuleCat.restrictScalars
              (X.structureSheaf.obj.map g).hom).obj (∐ S T)) _)
            ((Limits.Sigma.ι (S W) ⟨i, f.unop ≫ arrow⟩)
              (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qf)) x))
        rw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
        exact h ((f ≫ g).unop ≫ arrow) (by simp only [unop_comp, Category.assoc])
          (Over.homMk (f ≫ g).unop (by rfl)) rfl }

  map {G H} morphism :=
    { app V := Limits.Sigma.desc
        (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj V))
        (f := fun lift : Σ i : K.I, V.unop ⟶ K.obj i ↦
          G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)) fun lift ↦
        morphism.val.app (op ⟨lift.1, Over.mk lift.2⟩) ≫
          Limits.Sigma.ι (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj V))
            (fun target : Σ i : K.I, V.unop ⟶ K.obj i ↦
              H.val.obj (op ⟨target.1, Over.mk target.2⟩)) lift
      naturality := by
        intro V W restriction
        apply Limits.Sigma.hom_ext
        rintro ⟨i, arrow⟩
        simp only [Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
        ext x
        let S (M : SheafOfModules.{z} (ringSheaf K)) (V : X.carrierᵒᵖ) :
            (Σ i : K.I, V.unop ⟶ K.obj i) →
              _root_.ModuleCat.{z} (X.structureSheaf.obj.obj V) :=
          fun lift ↦ M.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
        let q : (op (⟨i, Over.mk arrow⟩ : OverSite K)) ⟶
            op ⟨i, Over.mk (restriction.unop ≫ arrow)⟩ :=
          Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
            (Over.homMk restriction.unop (by rfl)))
        change (Limits.Sigma.desc (f := S G W)
          (fun lift ↦ morphism.val.app (op ⟨lift.1, Over.mk lift.2⟩) ≫
            Limits.Sigma.ι (S H W) lift))
          ((Limits.Sigma.ι (S G W) ⟨i, restriction.unop ≫ arrow⟩) (G.val.map q x)) =
          (Limits.Sigma.ι (S H W) ⟨i, restriction.unop ≫ arrow⟩)
            (H.val.map q (morphism.val.app (op ⟨i, Over.mk arrow⟩) x))
        rw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
        change (Limits.Sigma.ι (S H W) ⟨i, restriction.unop ≫ arrow⟩)
          (morphism.val.app (op ⟨i, Over.mk (restriction.unop ≫ arrow)⟩)
            (G.val.map q x)) = _
        rw [PresheafOfModules.naturality_apply] }
  map_id G := by
    apply PresheafOfModules.hom_ext
    intro V
    apply Limits.Sigma.hom_ext
    intro lift
    simp
  map_comp f g := by
    apply PresheafOfModules.hom_ext
    intro V
    apply Limits.Sigma.hom_ext
    intro lift
    simp

/-- Ambient extension of module sheaves is the sheafification of the
component-and-arrow-indexed direct-sum presheaf. -/
def moduleLowerShriek (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι v, z}] [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    SheafOfModules.{z} (ringSheaf K) ⥤ SheafOfModules.{z} X.structureSheaf :=
  moduleLowerShriekPresheaf K ⋙
    PresheafOfModules.sheafification (𝟙 X.structureSheaf.obj)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ambient extension is left adjoint to restriction to the family site,
with the Hom correspondence determined by the direct-sum inclusions. -/
def moduleLowerShriekAdjunction (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι v, z}] [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    moduleLowerShriek K ⊣
      Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
        X.structureSheaf :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := fun morphism ↦
            { val :=
                { app V := _root_.ModuleCat.ofHom
                    { toFun := fun element ↦
                        (PresheafOfModules.sheafificationHomEquiv
                          (𝟙 X.structureSheaf.obj) morphism).app (op V.unop.2.left)
                          (Limits.Sigma.ι
                            (C := _root_.ModuleCat.{z}
                              (X.structureSheaf.obj.obj (op V.unop.2.left)))
                            (fun lift : Σ i : K.I, V.unop.2.left ⟶ K.obj i ↦
                              G.val.obj (op ⟨lift.1, Over.mk lift.2⟩))
                            ⟨V.unop.1, V.unop.2.hom⟩ element)
                      map_add' := by intros; simp only [map_add]
                      map_smul' := by intros; simp only [map_smul, RingHom.id_apply] }
                  naturality := by
                    intro U V f
                    rcases U with ⟨⟨i, U⟩⟩
                    rcases V with ⟨⟨j, V⟩⟩
                    rcases f with ⟨f⟩
                    cases f with | mk f =>
                      ext x
                      let η := PresheafOfModules.sheafificationHomEquiv
                        (𝟙 X.structureSheaf.obj) morphism
                      have h := PresheafOfModules.naturality_apply η f.left.op
                        ((Limits.Sigma.ι
                          (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op U.left)))
                          (fun lift : Σ i : K.I, U.left ⟶ K.obj i ↦
                            G.val.obj (op ⟨lift.1, Over.mk lift.2⟩))
                          ⟨i, U.hom⟩) x)
                      dsimp only [moduleLowerShriekPresheaf] at h
                      rw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc] at h
                      let S : (Σ i : K.I, V.left ⟶ K.obj i) →
                          _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op V.left)) :=
                        fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
                      have transport (a : V.left ⟶ K.obj i) (e : a = V.hom)
                          (q : Over.mk a ⟶ U) (hq : q.left = f.left) :
                          (Limits.Sigma.ι S ⟨i, a⟩)
                            (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk q)) x) =
                          (Limits.Sigma.ι S ⟨i, V.hom⟩)
                            (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk f)) x) := by
                        subst a
                        have eq : q = f := by ext; exact hq
                        subst q
                        rfl
                      change (η.app (op V.left)) ((Limits.Sigma.ι S ⟨i, f.left ≫ U.hom⟩)
                        (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                          (Over.homMk (U := Over.mk (f.left ≫ U.hom)) (V := U)
                            f.left (by rfl)))) x)) = _ at h
                      rw [transport _ f.w _ rfl] at h
                      exact h } }
          invFun := fun morphism ↦
            (PresheafOfModules.sheafificationHomEquiv
              (𝟙 X.structureSheaf.obj)).symm
              { app V := Limits.Sigma.desc
                  (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj V))
                  (f := fun lift : Σ i : K.I, V.unop ⟶ K.obj i ↦
                    G.val.obj (op ⟨lift.1, Over.mk lift.2⟩))
                  fun lift ↦ morphism.val.app (op ⟨lift.1, Over.mk lift.2⟩)
                naturality := by
                  intro V W restriction
                  dsimp only [moduleLowerShriekPresheaf]
                  apply Limits.Sigma.hom_ext
                  rintro ⟨i, arrow⟩
                  simp only [Limits.Sigma.ι_desc_assoc]
                  ext x
                  let S : (Σ i : K.I, W.unop ⟶ K.obj i) →
                      _root_.ModuleCat.{z} (X.structureSheaf.obj.obj W) :=
                    fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
                  let q : (op (⟨i, Over.mk arrow⟩ : OverSite K)) ⟶
                      op ⟨i, Over.mk (restriction.unop ≫ arrow)⟩ :=
                    Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                      (Over.homMk restriction.unop (by rfl)))
                  change (Limits.Sigma.desc (f := S)
                    (fun lift ↦ morphism.val.app (op ⟨lift.1, Over.mk lift.2⟩)))
                    ((Limits.Sigma.ι S ⟨i, restriction.unop ≫ arrow⟩)
                      (G.val.map q x)) =
                    F.val.map restriction (morphism.val.app (op ⟨i, Over.mk arrow⟩) x)
                  rw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
                  exact PresheafOfModules.naturality_apply morphism.val q x }
          left_inv := by
            intro morphism
            apply (PresheafOfModules.sheafificationHomEquiv
              (𝟙 X.structureSheaf.obj)).injective
            simp only [Equiv.apply_symm_apply]
            apply PresheafOfModules.hom_ext
            intro V
            apply Limits.Sigma.hom_ext
            rintro ⟨i, arrow⟩
            simp only [Limits.Sigma.ι_desc]
            rfl
          right_inv := by
            intro morphism
            ext V x
            simp only [Equiv.apply_symm_apply]
            let S : (Σ i : K.I, V.unop.2.left ⟶ K.obj i) →
                _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op V.unop.2.left)) :=
              fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2⟩)
            change (Limits.Sigma.desc (f := S)
              (P := (PresheafOfModules.restrictScalars (𝟙 X.structureSheaf.obj)).obj
                ((SheafOfModules.forget _).obj F) |>.obj (op V.unop.2.left))
              (fun lift ↦ morphism.val.app (op ⟨lift.1, Over.mk lift.2⟩)))
              ((Limits.Sigma.ι S ⟨V.unop.1, V.unop.2.hom⟩) x) = _
            rw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
            rfl }
      homEquiv_naturality_left_symm := by
        intro G G' F morphism next
        change (PresheafOfModules.sheafificationHomEquiv
          (𝟙 X.structureSheaf.obj)).symm _ =
          (PresheafOfModules.sheafification (𝟙 X.structureSheaf.obj)).map
            ((moduleLowerShriekPresheaf K).map morphism) ≫
              (PresheafOfModules.sheafificationHomEquiv
                (𝟙 X.structureSheaf.obj)).symm _
        have he (P : PresheafOfModules.{z} X.structureSheaf.obj)
            (N : SheafOfModules.{z} X.structureSheaf) :
            (PresheafOfModules.sheafificationAdjunction
              (𝟙 X.structureSheaf.obj)).homEquiv P N =
                PresheafOfModules.sheafificationHomEquiv (𝟙 X.structureSheaf.obj) := by
          ext f
          rfl
        rw [← he, ← he]
        erw [← (PresheafOfModules.sheafificationAdjunction
          (𝟙 X.structureSheaf.obj)).homEquiv_naturality_left_symm]
        congr 1
        apply PresheafOfModules.hom_ext
        intro V
        apply Limits.Sigma.hom_ext
        rintro ⟨i, arrow⟩
        simp [moduleLowerShriekPresheaf, Category.assoc]
      homEquiv_naturality_right := by
        intro G F F' morphism next
        ext V x
        have h := (PresheafOfModules.sheafificationAdjunction
          (𝟙 X.structureSheaf.obj)).homEquiv_naturality_right morphism next
        exact congrArg (fun m ↦ m.app (op V.unop.2.left)
          (Limits.Sigma.ι
            (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op V.unop.2.left)))
            (fun lift : Σ i : K.I, V.unop.2.left ⟶ K.obj i ↦
              G.val.obj (op ⟨lift.1, Over.mk lift.2⟩))
            ⟨V.unop.1, V.unop.2.hom⟩ x)) h }

/-- The functor `j_! : Mod(O_K) ⥤ Mod(O_C)` is exact. -/
theorem moduleLowerShriek_exact (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι v, z}] [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    exactFunctor
      (SheafOfModules.{z} (ringSheaf K))
      (SheafOfModules.{z} X.structureSheaf)
      (moduleLowerShriek K) := sorry

/-- Change of coefficients along `O_K ≅ f⁻¹ O_L`, as modules on `C / K`. -/
def mapRingSheafModulesIso {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L) :
    SheafOfModules.{z} (ringSheaf K) ⥤
      SheafOfModules.{z}
        (Cocontinuous.inverseImageRingSheaf
          (J := overTopology X.siteTopology K) (K := overTopology X.siteTopology L)
          (overMap φ) (ringSheaf L)) :=
  SheafOfModules.pushforward (F := 𝟭 _)
    ((mapRingSheafIso φ).inv ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w}
        (overTopology X.siteTopology K)).inv.app (ringSheaf K))

/-- Arrows of a family slice site are determined by their underlying arrows. -/
theorem forget_map_injective {K : Limits.FormalCoproduct.{ι} X.carrier}
    {U V : OverSite K} {f g : U ⟶ V}
    (h : (SemiRepresentableFamily.forget K).map f =
      (SemiRepresentableFamily.forget K).map g) : f = g := by
  rcases U with ⟨i, U⟩
  rcases V with ⟨j, V⟩
  cases f with | mk f =>
    cases g with | mk g =>
      congr 1
      apply Over.OverMorphism.ext
      exact h

/-- Precomposing a lift along an arrow of the target family site is again a lift. -/
theorem mapLift_precomp_eq {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) {V W : OverSite L} (f : V ⟶ W) {i : K.I}
    (a : W.2.left ⟶ K.obj i)
    (ha : (overMap φ).obj ⟨i, Over.mk a⟩ = W) :
    (overMap φ).obj ⟨i, Over.mk ((SemiRepresentableFamily.forget L).map f ≫ a)⟩ = V := by
  rcases V with ⟨index, V⟩
  rcases W with ⟨targetIndex, W⟩
  cases f with | @mk index V W f =>
    have hi : φ.f i = index := congrArg Sigma.fst ha
    subst index
    have hh : Over.mk (a ≫ φ.φ i) = W :=
      eq_of_heq (Sigma.mk.inj_iff.mp ha).2
    have hh' : a ≫ φ.φ i = W.hom := by
      have h := congrArg (fun T : Over (L.obj (φ.f i)) ↦
        (⟨T.left, T.hom⟩ : Σ V : X.carrier, V ⟶ L.obj (φ.f i))) hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    change (⟨φ.f i, Over.mk ((f.left ≫ a) ≫ φ.φ i)⟩ : OverSite L) = _
    rw [Category.assoc, hh', f.w]
    rfl

set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relocalization extension before sheafification is the sum of sections
on source lifts of each target slice object. -/
def mapModuleLowerShriekPresheaf {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) [UnivLE.{max ι v, z}] :
    SheafOfModules.{z} (ringSheaf K) ⥤ PresheafOfModules.{z} (ringSheaf L).obj where
  obj G :=
    { obj V := ∐ fun lift : Σ i : K.I,
          {arrow : V.unop.2.left ⟶ K.obj i //
            (overMap φ).obj ⟨i, Over.mk arrow⟩ = V.unop} ↦
        G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
      map {V W} restriction := by
        rcases V with ⟨⟨index, targetSlice⟩⟩
        rcases W with ⟨⟨sourceIndex, sourceSlice⟩⟩
        cases hrestriction : Quiver.Hom.unop restriction with
        | mk arrow =>
          exact Limits.Sigma.desc
            (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op targetSlice.left)))
            (f := fun lift : Σ i : K.I,
                {liftArrow : targetSlice.left ⟶ K.obj i //
                  (overMap φ).obj ⟨i, Over.mk liftArrow⟩ = ⟨index, targetSlice⟩} ↦
              G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)) fun lift ↦
            let source := G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
            let destination :=
              (_root_.ModuleCat.restrictScalars ((ringSheaf L).obj.map restriction).hom).obj
                (∐ fun target : Σ i : K.I,
                    {liftArrow : sourceSlice.left ⟶ K.obj i //
                      (overMap φ).obj ⟨i, Over.mk liftArrow⟩ = ⟨index, sourceSlice⟩} ↦
                  (G.val.obj (op ⟨target.1, Over.mk target.2.val⟩) :
                    _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op sourceSlice.left))))
            @_root_.ModuleCat.ofHom _ _ source destination
              source.isAddCommGroup source.isModule
              destination.isAddCommGroup destination.isModule
              { toFun := fun element ↦
                  Limits.Sigma.ι
                    (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op sourceSlice.left)))
                    (fun target : Σ i : K.I,
                        {liftArrow : sourceSlice.left ⟶ K.obj i //
                          (overMap φ).obj ⟨i, Over.mk liftArrow⟩ = ⟨index, sourceSlice⟩} ↦
                      G.val.obj (op ⟨target.1, Over.mk target.2.val⟩))
                    ⟨lift.1, ⟨arrow.left ≫ lift.2.val, by
                      rcases lift with ⟨i, a, ha⟩
                      have hi : φ.f i = index := congrArg Sigma.fst ha
                      subst index
                      have hh : Over.mk (a ≫ φ.φ i) = targetSlice :=
                        eq_of_heq (Sigma.mk.inj_iff.mp ha).2
                      have hh' : a ≫ φ.φ i = targetSlice.hom := by
                        have h := congrArg (fun T : Over (L.obj (φ.f i)) ↦
                          (⟨T.left, T.hom⟩ : Σ V : X.carrier, V ⟶ L.obj (φ.f i))) hh
                        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
                      change (⟨φ.f i, Over.mk ((arrow.left ≫ a) ≫ φ.φ i)⟩ : OverSite L) = _
                      rw [Category.assoc, hh', arrow.w]
                      rfl⟩⟩
                    (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                      (Over.homMk (U := Over.mk (arrow.left ≫ lift.2.val))
                        (V := Over.mk lift.2.val) arrow.left (by rfl)) :
                        (⟨lift.1, Over.mk (arrow.left ≫ lift.2.val)⟩ : OverSite K) ⟶
                          ⟨lift.1, Over.mk lift.2.val⟩)) element)
                map_add' := by intros; simp only [map_add]
                map_smul' := by
                  have hr : restriction = Quiver.Hom.op
                      (CategoryTheory.Sigma.SigmaHom.mk arrow :
                        (⟨index, sourceSlice⟩ : OverSite L) ⟶ ⟨index, targetSlice⟩) :=
                    Quiver.Hom.unop_inj hrestriction
                  subst restriction
                  intro r x
                  let j := Limits.Sigma.ι
                    (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op sourceSlice.left)))
                    (fun target : Σ i : K.I,
                        {liftArrow : sourceSlice.left ⟶ K.obj i //
                          (overMap φ).obj ⟨i, Over.mk liftArrow⟩ = ⟨index, sourceSlice⟩} ↦
                      G.val.obj (op ⟨target.1, Over.mk target.2.val⟩))
                    ⟨lift.1, ⟨arrow.left ≫ lift.2.val, by
                      rcases lift with ⟨i, a, ha⟩
                      have hi : φ.f i = index := congrArg Sigma.fst ha
                      subst index
                      have hh : Over.mk (a ≫ φ.φ i) = targetSlice :=
                        eq_of_heq (Sigma.mk.inj_iff.mp ha).2
                      have hh' : a ≫ φ.φ i = targetSlice.hom := by
                        have h := congrArg (fun T : Over (L.obj (φ.f i)) ↦
                          (⟨T.left, T.hom⟩ : Σ V : X.carrier, V ⟶ L.obj (φ.f i))) hh
                        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
                      change (⟨φ.f i, Over.mk ((arrow.left ≫ a) ≫ φ.φ i)⟩ : OverSite L) = _
                      rw [Category.assoc, hh', arrow.w]
                      rfl⟩⟩
                  let g := G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                    (Over.homMk (U := Over.mk (arrow.left ≫ lift.2.val))
                      (V := Over.mk lift.2.val) arrow.left (by rfl)) :
                      (⟨lift.1, Over.mk (arrow.left ≫ lift.2.val)⟩ : OverSite K) ⟶
                        ⟨lift.1, Over.mk lift.2.val⟩))
                  change j (g (r • x)) = (X.structureSheaf.obj.map arrow.left.op).hom r • j (g x)
                  rw [show g (r • x) = (X.structureSheaf.obj.map arrow.left.op).hom r • g x from
                    G.val.map_smul _ r x]
                  exact j.hom.map_smul _ _ }
      map_id := by
        intro V
        rcases V with ⟨⟨index, V⟩⟩
        dsimp
        dsimp only [Sigma.mk.noConfusion, Sigma.noConfusion, id]
        apply Limits.Sigma.hom_ext
        rintro ⟨i, a, ha⟩
        simp only [Limits.Sigma.ι_desc]
        ext x
        -- Reduce the major premise of the dependent Sigma recursor by definitional
        -- equality; rewriting its motive also rewrites proof-dependent arguments.
        run_tac do
          let g ← Lean.Elab.Tactic.getMainGoal
          let t ← Lean.instantiateMVars (← g.getType)
          match t.find? (fun e ↦ e.isAppOf ``CategoryTheory.Sigma.SigmaHom.rec) with
          | none => Lean.throwError "expected a dependent Sigma recursor"
          | some e =>
            let mut t' := t
            for a in e.getAppArgs do
              let b ← Lean.Meta.withTransparency .all (Lean.Meta.whnf a)
              if b.isAppOf ``CategoryTheory.Sigma.SigmaHom.mk then
                t' := t'.replace fun c ↦ if c == a then some b else none
            let g' ← Lean.Meta.withTransparency .all (g.replaceTargetDefEq t')
            Lean.Elab.Tactic.replaceMainGoal [g']
        simp only [Limits.Sigma.ι_desc]
        let S : (Σ k : K.I,
            {b : V.left ⟶ K.obj k //
              (overMap φ).obj ⟨k, Over.mk b⟩ = ⟨index, V⟩}) →
              _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op V.left)) :=
          fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
        have h (b : V.left ⟶ K.obj i)
            (hb : (overMap φ).obj ⟨i, Over.mk b⟩ = ⟨index, V⟩)
            (e : b = a) (q : Over.mk b ⟶ Over.mk a) (hq : q.left = 𝟙 V.left) :
            (Limits.Sigma.ι S ⟨i, ⟨b, hb⟩⟩)
              (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk q)) x) =
              (Limits.Sigma.ι S ⟨i, ⟨a, ha⟩⟩) x := by
          subst b
          have eq : q = 𝟙 _ := by ext; exact hq
          subst q
          change (Limits.Sigma.ι S ⟨i, ⟨a, ha⟩⟩) (G.val.map (𝟙 _) x) = _
          rw [G.val.map_id]
          rfl
        exact h (𝟙 V.left ≫ a) _ (Category.id_comp a)
          (Over.homMk (𝟙 V.left) (by rfl)) rfl
      map_comp := by
        intro V W T f g
        rcases V with ⟨⟨index, V⟩⟩
        rcases W with ⟨⟨j, W⟩⟩
        rcases T with ⟨⟨k, T⟩⟩
        rcases f with ⟨f⟩
        cases f with | mk f =>
          rcases g with ⟨g⟩
          cases g with | mk g =>
            dsimp
            dsimp only [Sigma.mk.noConfusion, Sigma.noConfusion, id]
            apply Limits.Sigma.hom_ext
            rintro ⟨i, a, ha⟩
            simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
            ext x

            -- Normalize the composite in the major premise, preserving the motive.
            run_tac do
              let g ← Lean.Elab.Tactic.getMainGoal
              let t ← Lean.instantiateMVars (← g.getType)
              match t.find? (fun e ↦ e.isAppOf ``CategoryTheory.Sigma.SigmaHom.rec) with
              | none => Lean.throwError "expected a dependent Sigma recursor"
              | some e =>
                let mut t' := t
                for a in e.getAppArgs do
                  let b ← Lean.Meta.withTransparency .all (Lean.Meta.whnf a)
                  if b.isAppOf ``CategoryTheory.Sigma.SigmaHom.mk then
                    t' := t'.replace fun c ↦ if c == a then some b else none
                let g' ← Lean.Meta.withTransparency .all (g.replaceTargetDefEq t')
                Lean.Elab.Tactic.replaceMainGoal [g']
            simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
            let S (V : Over (L.obj index)) :
                (Σ k : K.I, {b : V.left ⟶ K.obj k //
                  (overMap φ).obj ⟨k, Over.mk b⟩ = ⟨index, V⟩}) →
                    _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op V.left)) :=
              fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
            have haf := mapLift_precomp_eq (X := X) φ
              (CategoryTheory.Sigma.SigmaHom.mk f) a ha
            have hag := mapLift_precomp_eq (X := X) φ
              (CategoryTheory.Sigma.SigmaHom.mk g) (f.left ≫ a) haf
            let qf : Over.mk (f.left ≫ a) ⟶ Over.mk a :=
              Over.homMk f.left (by rfl)
            let qg : Over.mk (g.left ≫ f.left ≫ a) ⟶ Over.mk (f.left ≫ a) :=
              Over.homMk g.left (by rfl)
            have h (b : T.left ⟶ K.obj i)
                (hb : (overMap φ).obj ⟨i, Over.mk b⟩ = ⟨index, T⟩)
                (e : b = g.left ≫ f.left ≫ a)
                (q : Over.mk b ⟶ Over.mk a) (hq : q.left = g.left ≫ f.left) :
                (Limits.Sigma.ι (S T) ⟨i, ⟨b, hb⟩⟩)
                  (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk q)) x) =
                (Limits.Sigma.ι (S T) ⟨i, ⟨g.left ≫ f.left ≫ a, hag⟩⟩)
                  (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qg))
                    (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qf)) x)) := by
              subst b
              have eq : q = qg ≫ qf := by ext; exact hq
              subst q
              change (Limits.Sigma.ι (S T) ⟨i, ⟨g.left ≫ f.left ≫ a, hag⟩⟩)
                (G.val.map ((Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qf)) ≫
                  (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qg))) x) = _
              rw [G.val.map_comp_apply]
            change (Limits.Sigma.ι (S T) ⟨i, ⟨(g.left ≫ f.left) ≫ a, _⟩⟩)
              (G.val.map (X := op ⟨i, Over.mk a⟩) _ x) =
              (Limits.Sigma.desc (f := S W)
                (P := (_root_.ModuleCat.restrictScalars
                  (X.structureSheaf.obj.map g.left.op).hom).obj (∐ S T)) _)
                ((Limits.Sigma.ι (S W) ⟨i, ⟨f.left ≫ a, haf⟩⟩)
                  (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk qf)) x))
            erw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
            exact h _ _ (Category.assoc _ _ _)
              (Over.homMk (g.left ≫ f.left) (by rfl)) rfl }
  map {G H} morphism :=
    { app V := Limits.Sigma.desc (C := _root_.ModuleCat.{z} ((ringSheaf L).obj.obj V)) fun lift ↦
        morphism.val.app (op ⟨lift.1, Over.mk lift.2.val⟩) ≫
          Limits.Sigma.ι (C := _root_.ModuleCat.{z} ((ringSheaf L).obj.obj V))
            (fun target : Σ i : K.I,
                {arrow : V.unop.2.left ⟶ K.obj i //
                  (overMap φ).obj ⟨i, Over.mk arrow⟩ = V.unop} ↦
              H.val.obj (op ⟨target.1, Over.mk target.2.val⟩)) lift
      naturality := by
        with_unfolding_all
          intro V W restriction
          rcases V with ⟨⟨index, V⟩⟩
          rcases W with ⟨⟨sourceIndex, W⟩⟩
          rcases restriction with ⟨restriction⟩
          cases restriction with | mk restriction =>
            dsimp
            try erw [Quiver.Hom.unop_op']
            dsimp only [Sigma.mk.noConfusion, Sigma.noConfusion]
            apply Limits.Sigma.hom_ext
            rintro ⟨i, arrow, ha⟩
            simp only [Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
            ext x
            let S (M : SheafOfModules.{z} (ringSheaf K)) :
                (Σ i : K.I, {a : W.left ⟶ K.obj i //
                  (overMap φ).obj ⟨i, Over.mk a⟩ = ⟨index, W⟩}) →
                  _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op W.left)) :=
              fun lift ↦ M.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
            have ha' := mapLift_precomp_eq (X := X) φ
              (CategoryTheory.Sigma.SigmaHom.mk restriction) arrow ha
            let q : (op (⟨i, Over.mk arrow⟩ : OverSite K)) ⟶
                op ⟨i, Over.mk (restriction.left ≫ arrow)⟩ :=
              Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                (Over.homMk restriction.left (by rfl)))
            change (Limits.Sigma.desc (f := S G)
              (fun lift ↦ morphism.val.app (op ⟨lift.1, Over.mk lift.2.val⟩) ≫
                Limits.Sigma.ι (S H) lift))
              ((Limits.Sigma.ι (S G) ⟨i, ⟨restriction.left ≫ arrow, ha'⟩⟩) (G.val.map q x)) =
              (Limits.Sigma.ι (S H) ⟨i, ⟨restriction.left ≫ arrow, ha'⟩⟩)
                (H.val.map q (morphism.val.app (op ⟨i, Over.mk arrow⟩) x))
            erw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
            change (Limits.Sigma.ι (S H) ⟨i, ⟨restriction.left ≫ arrow, ha'⟩⟩)
              (morphism.val.app (op ⟨i, Over.mk (restriction.left ≫ arrow)⟩)
                (G.val.map q x)) = _
            erw [PresheafOfModules.naturality_apply] }
  map_id G := by
    apply PresheafOfModules.hom_ext
    intro V
    apply Limits.Sigma.hom_ext
    intro lift
    simp
  map_comp f g := by
    apply PresheafOfModules.hom_ext
    intro V
    apply Limits.Sigma.hom_ext
    intro lift
    simp

/-- Extension along a morphism of families is the sheafification of the
presheaf of direct sums over its component lifts. -/
def mapModuleLowerShriek {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L)
    [UnivLE.{max ι v, z}]
    [HasWeakSheafify (overTopology X.siteTopology L) AddCommGrpCat.{z}]
    [(overTopology X.siteTopology L).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    SheafOfModules.{z} (ringSheaf K) ⥤ SheafOfModules.{z} (ringSheaf L) :=
  mapModuleLowerShriekPresheaf φ ⋙
    PresheafOfModules.sheafification (𝟙 (ringSheaf L).obj)

/-- Inverse image of modules along an SR-morphism, as a functor
`Mod(O_L) ⥤ Mod(O_K)`. -/
def mapModulePullback {K L : Limits.FormalCoproduct.{ι} X.carrier} (φ : K ⟶ L) :
    SheafOfModules.{z} (ringSheaf L) ⥤ SheafOfModules.{z} (ringSheaf K) :=
  Cocontinuous.moduleInverseImage
      (J := overTopology X.siteTopology K) (K := overTopology X.siteTopology L)
      (overMap φ) (ringSheaf L) ⋙
    SheafOfModules.pushforward (F := 𝟭 _)
      ((mapRingSheafIso φ).hom ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w}
          (overTopology X.siteTopology K)).inv.app
          (Cocontinuous.inverseImageRingSheaf
            (J := overTopology X.siteTopology K) (K := overTopology X.siteTopology L)
            (overMap φ) (ringSheaf L)))

/-- The functor `f_! : Mod(O_K) ⥤ Mod(O_L)` induced by `φ : K ⟶ L` is exact. -/
theorem map_moduleLowerShriek_exact {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) [UnivLE.{max ι v, z}]
    [HasWeakSheafify (overTopology X.siteTopology L) AddCommGrpCat.{z}]
    [(overTopology X.siteTopology L).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    exactFunctor
      (SheafOfModules.{z} (ringSheaf K))
      (SheafOfModules.{z} (ringSheaf L))
      (mapModuleLowerShriek φ) := sorry

/-- Transport of sections along equality of family-site objects preserves addition. -/
theorem castSections_add {L : Limits.FormalCoproduct.{ι} X.carrier}
    (F : SheafOfModules.{z} (ringSheaf L)) {U V : OverSite L} (h : U = V)
    (x y : F.val.obj (op U)) :
    cast (congrArg (fun T ↦ (F.val.obj (op T)).carrier) h) (x + y) =
      cast (congrArg (fun T ↦ (F.val.obj (op T)).carrier) h) x +
        cast (congrArg (fun T ↦ (F.val.obj (op T)).carrier) h) y := by
  cases h
  rfl

/-- Transport of sections respects scalar multiplication when the scalars agree
under transport of the coefficient rings. -/
theorem castSections_smul {L : Limits.FormalCoproduct.{ι} X.carrier}
    (F : SheafOfModules.{z} (ringSheaf L)) {U V : OverSite L} (h : U = V)
    (r : (ringSheaf L).obj.obj (op U)) (s : (ringSheaf L).obj.obj (op V))
    (hrs : HEq r s) (x : F.val.obj (op U)) :
    cast (congrArg (fun T ↦ (F.val.obj (op T)).carrier) h) (r • x) =
      s • cast (congrArg (fun T ↦ (F.val.obj (op T)).carrier) h) x := by
  cases h
  cases hrs
  rfl

/-- Transport of sections commutes with restriction along a commuting square
whose horizontal arrows identify the source and target objects. -/
theorem castSections_map {L : Limits.FormalCoproduct.{ι} X.carrier}
    (F : SheafOfModules.{z} (ringSheaf L)) {U V U' V' : OverSite L}
    (h : U = V) (h' : U' = V') (f : U' ⟶ U) (g : V' ⟶ V)
    (square : f ≫ eqToHom h = eqToHom h' ≫ g) (x : F.val.obj (op U)) :
    cast (congrArg (fun T ↦ (F.val.obj (op T)).carrier) h') (F.val.map f.op x) =
      F.val.map g.op (cast (congrArg (fun T ↦ (F.val.obj (op T)).carrier) h) x) := by
  cases h
  cases h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at square
  cases square
  rfl

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extension along a family morphism is left adjoint to its module
restriction, by evaluation on lift summands and the sheafification adjunction. -/
def mapModuleLowerShriek_adjunction {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) [UnivLE.{max ι v, z}]
    [HasWeakSheafify (overTopology X.siteTopology L) AddCommGrpCat.{z}]
    [(overTopology X.siteTopology L).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    mapModuleLowerShriek φ ⊣ mapModulePullback φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := fun morphism ↦
            { val :=
                { app V := @_root_.ModuleCat.ofHom _ _
                    (G.val.obj V) (((mapModulePullback φ).obj F).val.obj V)
                    (G.val.obj V).isAddCommGroup (G.val.obj V).isModule
                    (((mapModulePullback φ).obj F).val.obj V).isAddCommGroup
                    (((mapModulePullback φ).obj F).val.obj V).isModule
                    { toFun := fun element ↦
                        (PresheafOfModules.sheafificationHomEquiv
                          (𝟙 (ringSheaf L).obj) morphism).app
                          (op ((overMap φ).obj V.unop))
                          (Limits.Sigma.ι
                            (C := _root_.ModuleCat.{z} ((ringSheaf L).obj.obj
                              (op ((overMap φ).obj V.unop))))
                            (fun lift : Σ i : K.I,
                                {arrow : V.unop.2.left ⟶ K.obj i //
                                  (overMap φ).obj ⟨i, Over.mk arrow⟩ =
                                    (overMap φ).obj V.unop} ↦
                              G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩))
                            ⟨V.unop.1, ⟨V.unop.2.hom, rfl⟩⟩ element)
                      map_add' := by intros; simp only [map_add]
                      map_smul' := by
                        intro r x
                        simp only [map_smul]
                        change _ = (((mapRingSheafIso φ).hom.hom.app V).hom r) •
                          (_ : F.val.obj (op ((overMap φ).obj V.unop)))
                        rw [mapRingSheafIso_hom_app]
                        rfl }
                  naturality := by
                    with_unfolding_all
                      intro U V f
                      rcases U with ⟨⟨i, U⟩⟩
                      rcases V with ⟨⟨j, V⟩⟩
                      rcases f with ⟨f⟩
                      cases f with | mk f =>
                        ext x
                        let η := PresheafOfModules.sheafificationHomEquiv
                          (𝟙 (ringSheaf L).obj) morphism
                        have h := PresheafOfModules.naturality_apply η
                          ((overMap φ).map (CategoryTheory.Sigma.SigmaHom.mk f)).op
                          ((Limits.Sigma.ι
                            (C := _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op U.left)))
                            (fun lift : Σ k : K.I,
                                {a : U.left ⟶ K.obj k // (overMap φ).obj ⟨k, Over.mk a⟩ =
                                  (overMap φ).obj ⟨i, U⟩} ↦
                              G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩))
                            ⟨i, ⟨U.hom, rfl⟩⟩) x)
                        have hmap : (overMap φ).map (CategoryTheory.Sigma.SigmaHom.mk f) =
                            (CategoryTheory.Sigma.SigmaHom.mk ((Over.map (φ.φ i)).map f) :
                            (overMap φ).obj ⟨i, V⟩ ⟶ (overMap φ).obj ⟨i, U⟩) := rfl
                        erw [hmap] at h
                        dsimp only [mapModuleLowerShriekPresheaf, Quiver.Hom.unop, Quiver.Hom.op,
                          Sigma.mk.noConfusion, Sigma.noConfusion, id] at h
                        conv_lhs at h =>
                          arg 2
                          erw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
                        let S : (Σ k : K.I,
                            {a : V.left ⟶ K.obj k // (overMap φ).obj ⟨k, Over.mk a⟩ =
                              (overMap φ).obj ⟨i, V⟩}) →
                            _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op V.left)) :=
                          fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
                        have transport (a : V.left ⟶ K.obj i)
                            (ha : (overMap φ).obj ⟨i, Over.mk a⟩ = (overMap φ).obj ⟨i, V⟩)
                            (e : a = V.hom) (q : Over.mk a ⟶ U) (hq : q.left = f.left) :
                            (Limits.Sigma.ι S ⟨i, ⟨a, ha⟩⟩)
                              (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk q)) x) =
                            (Limits.Sigma.ι S ⟨i, ⟨V.hom, rfl⟩⟩)
                              (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk f)) x) := by
                          subst a
                          have eq : q = f := by ext; exact hq
                          subst q
                          rfl
                        change (η.app (op ((overMap φ).obj ⟨i, V⟩)))
                          ((Limits.Sigma.ι S ⟨i, ⟨f.left ≫ U.hom,
                            mapLift_precomp_eq (X := X) φ
                              ((overMap φ).map (CategoryTheory.Sigma.SigmaHom.mk f)) U.hom rfl⟩⟩)
                            (G.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk
                              (Over.homMk (U := Over.mk (f.left ≫ U.hom)) (V := U)
                                f.left (by rfl)))) x)) = _ at h
                        erw [transport _ _ f.w _ rfl] at h
                        exact h } }
          invFun := fun morphism ↦
            (PresheafOfModules.sheafificationHomEquiv
              (𝟙 (ringSheaf L).obj)).symm
              { app V := Limits.Sigma.desc
                  (C := _root_.ModuleCat.{z} ((ringSheaf L).obj.obj V))
                  (f := fun lift : Σ i : K.I,
                      {arrow : V.unop.2.left ⟶ K.obj i //
                        (overMap φ).obj ⟨i, Over.mk arrow⟩ = V.unop} ↦
                    G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩))
                  fun lift ↦ _root_.ModuleCat.ofHom
                    { toFun := fun element ↦
                        cast (congrArg (fun target ↦ (F.val.obj (op target)).carrier)
                          lift.2.property)
                          (morphism.val.app (op ⟨lift.1, Over.mk lift.2.val⟩) element)
                      map_add' := by
                        intros x y
                        simp only [map_add]
                        exact castSections_add F lift.2.property _ _
                      map_smul' := by
                        intro r x
                        have h := (morphism.val.app
                          (op ⟨lift.1, Over.mk lift.2.val⟩)).hom.map_smul r x
                        change morphism.val.app _ (r • x) =
                          (((mapRingSheafIso φ).hom.hom.app
                            (op ⟨lift.1, Over.mk lift.2.val⟩)).hom r) •
                            (_ : F.val.obj (op ((overMap φ).obj
                              ⟨lift.1, Over.mk lift.2.val⟩))) at h
                        rw [mapRingSheafIso_hom_app] at h
                        rw [h]
                        exact castSections_smul F lift.2.property r r HEq.rfl _ }
                naturality := by
                  with_unfolding_all
                    intro V W restriction
                    rcases V with ⟨⟨index, V⟩⟩
                    rcases W with ⟨⟨sourceIndex, W⟩⟩
                    rcases restriction with ⟨restriction⟩
                    cases restriction with | mk restriction =>
                      dsimp only [mapModuleLowerShriekPresheaf, Quiver.Hom.unop, Quiver.Hom.op,
                        Sigma.mk.noConfusion, Sigma.noConfusion, id]
                      apply Limits.Sigma.hom_ext
                      rintro ⟨i, a, ha⟩
                      simp only [Limits.Sigma.ι_desc_assoc]
                      ext x
                      have ha' := mapLift_precomp_eq (X := X) φ
                        (CategoryTheory.Sigma.SigmaHom.mk restriction) a ha
                      let S : (Σ k : K.I,
                          {b : W.left ⟶ K.obj k //
                            (overMap φ).obj ⟨k, Over.mk b⟩ = ⟨index, W⟩}) →
                          _root_.ModuleCat.{z} (X.structureSheaf.obj.obj (op W.left)) :=
                        fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
                      let q : (⟨i, Over.mk (restriction.left ≫ a)⟩ : OverSite K) ⟶
                          ⟨i, Over.mk a⟩ :=
                        CategoryTheory.Sigma.SigmaHom.mk
                          (Over.homMk restriction.left (by rfl))
                      change (Limits.Sigma.desc (f := S)
                        (fun lift ↦ _root_.ModuleCat.ofHom
                          { toFun := fun element ↦
                              cast (congrArg (fun target ↦ (F.val.obj (op target)).carrier)
                                lift.2.property)
                                (morphism.val.app (op ⟨lift.1, Over.mk lift.2.val⟩) element)
                            map_add' := _
                            map_smul' := _ }))
                        ((Limits.Sigma.ι S ⟨i, ⟨restriction.left ≫ a, ha'⟩⟩)
                          (G.val.map q.op x)) =
                        F.val.map (Quiver.Hom.op (CategoryTheory.Sigma.SigmaHom.mk restriction))
                          (cast (congrArg (fun target ↦ (F.val.obj (op target)).carrier) ha)
                            (morphism.val.app (op ⟨i, Over.mk a⟩) x))
                      erw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
                      change cast (congrArg (fun target ↦ (F.val.obj (op target)).carrier) ha')
                        (morphism.val.app (op ⟨i, Over.mk (restriction.left ≫ a)⟩)
                          (G.val.map q.op x)) = _
                      erw [PresheafOfModules.naturality_apply]
                      have square : (overMap φ).map q ≫ eqToHom ha =
                          eqToHom ha' ≫ CategoryTheory.Sigma.SigmaHom.mk restriction := by
                        apply forget_map_injective (X := X)
                        simp only [Functor.map_comp, eqToHom_map]
                        change restriction.left ≫ eqToHom (by rfl) =
                          eqToHom (by rfl) ≫ restriction.left
                        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                      exact castSections_map (X := X) F ha ha' ((overMap φ).map q)
                        (CategoryTheory.Sigma.SigmaHom.mk restriction) square _ }
          left_inv := by
            with_unfolding_all
              intro morphism
              apply (PresheafOfModules.sheafificationHomEquiv
                (𝟙 (ringSheaf L).obj)).injective
              simp only [Equiv.apply_symm_apply]
              apply PresheafOfModules.hom_ext
              intro V
              rcases V with ⟨⟨index, ⟨base, ⟨⟨⟩⟩, b⟩⟩⟩
              apply Limits.Sigma.hom_ext
              rintro ⟨i, a, ha⟩
              have hi : φ.f i = index := congrArg Sigma.fst ha
              subst index
              have hh : Over.mk (a ≫ φ.φ i) = Over.mk b :=
                eq_of_heq (Sigma.mk.inj_iff.mp ha).2
              have hh' : a ≫ φ.φ i = b := by
                have h := congrArg (fun T : Over (L.obj (φ.f i)) ↦
                  (⟨T.left, T.hom⟩ : Σ V : X.carrier, V ⟶ L.obj (φ.f i))) hh
                exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
              change base ⟶ K.obj i at a
              change base ⟶ L.obj (φ.f i) at b
              generalize hb : b = b' at ha hh hh' ⊢
              clear hb
              revert ha
              erw [← hh']
              intro ha
              simp only [Limits.Sigma.ι_desc]
              rfl
          right_inv := by
            intro morphism
            ext V x
            simp only [Equiv.apply_symm_apply]
            let S : (Σ i : K.I,
                {arrow : V.unop.2.left ⟶ K.obj i //
                  (overMap φ).obj ⟨i, Over.mk arrow⟩ = (overMap φ).obj V.unop}) →
                _root_.ModuleCat.{z} ((ringSheaf L).obj.obj
                  (op ((overMap φ).obj V.unop))) :=
              fun lift ↦ G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩)
            change (Limits.Sigma.desc (f := S)
              (fun lift ↦ _root_.ModuleCat.ofHom
                { toFun := fun element ↦
                    cast (congrArg (fun target ↦ (F.val.obj (op target)).carrier)
                      lift.2.property)
                      (morphism.val.app (op ⟨lift.1, Over.mk lift.2.val⟩) element)
                  map_add' := _
                  map_smul' := _ }))
              ((Limits.Sigma.ι S ⟨V.unop.1, ⟨V.unop.2.hom, rfl⟩⟩) x) = _
            rw [← _root_.ModuleCat.comp_apply, Limits.Sigma.ι_desc]
            rfl }
      homEquiv_naturality_left_symm := by
        intro G G' F morphism next
        change (PresheafOfModules.sheafificationHomEquiv
          (𝟙 (ringSheaf L).obj)).symm _ =
          (PresheafOfModules.sheafification (𝟙 (ringSheaf L).obj)).map
            ((mapModuleLowerShriekPresheaf φ).map morphism) ≫
              (PresheafOfModules.sheafificationHomEquiv
                (𝟙 (ringSheaf L).obj)).symm _
        have he (P : PresheafOfModules.{z} (ringSheaf L).obj)
            (N : SheafOfModules.{z} (ringSheaf L)) :
            (PresheafOfModules.sheafificationAdjunction
              (𝟙 (ringSheaf L).obj)).homEquiv P N =
                PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf L).obj) := by
          ext f
          rfl
        rw [← he, ← he]
        erw [← (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheaf L).obj)).homEquiv_naturality_left_symm]
        congr 1
        apply PresheafOfModules.hom_ext
        intro V
        apply Limits.Sigma.hom_ext
        rintro ⟨i, arrow, ha⟩
        dsimp only [mapModuleLowerShriekPresheaf]
        simp only [PresheafOfModules.comp_app, Category.assoc,
          Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
        ext x
        rfl
      homEquiv_naturality_right := by
        intro G F F' morphism next
        ext V x
        have h := (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheaf L).obj)).homEquiv_naturality_right morphism next
        exact congrArg (fun m ↦ m.app (op ((overMap φ).obj V.unop))
          (Limits.Sigma.ι
            (C := _root_.ModuleCat.{z} ((ringSheaf L).obj.obj
              (op ((overMap φ).obj V.unop))))
            (fun lift : Σ i : K.I,
                {arrow : V.unop.2.left ⟶ K.obj i //
                  (overMap φ).obj ⟨i, Over.mk arrow⟩ = (overMap φ).obj V.unop} ↦
              G.val.obj (op ⟨lift.1, Over.mk lift.2.val⟩))
            ⟨V.unop.1, ⟨V.unop.2.hom, rfl⟩⟩ x)) h }

/-- The functor `j^* : Mod(O_C) ⥤ Mod(O_K)` is exact, so `j` is a flat morphism of
ringed topoi. -/
theorem toAmbient_modulePullback_exact (K : Limits.FormalCoproduct.{ι} X.carrier) :
    exactFunctor
      (SheafOfModules.{z} X.structureSheaf)
      (SheafOfModules.{z} (ringSheaf K))
      (Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
        X.structureSheaf) := by
  exact (Cocontinuous.moduleInverseImage.exactFunctor
    (SemiRepresentableFamily.forget K) X.structureSheaf).property

/-- The functor `f^* : Mod(O_L) ⥤ Mod(O_K)` is exact, so `f` is a flat morphism of
ringed topoi. -/
theorem map_modulePullback_exact {K L : Limits.FormalCoproduct.{ι} X.carrier}
    (φ : K ⟶ L) :
    exactFunctor
      (SheafOfModules.{z} (ringSheaf L))
      (SheafOfModules.{z} (ringSheaf K))
      (mapModulePullback φ) := by
  change PreservesFiniteLimits (mapModulePullback φ) ∧
    PreservesFiniteColimits (mapModulePullback φ)
  constructor <;> dsimp only [mapModulePullback] <;> infer_instance

/-- Continuity of the composite `overIncl i ⋙ forget K`. -/
instance overIncl_comp_forget_isContinuous
    (K : Limits.FormalCoproduct.{ι} X.carrier) (i : K.I) :
    (overIncl K i ⋙ SemiRepresentableFamily.forget K).IsContinuous
      (X.siteTopology.over (K.obj i)) X.siteTopology :=
  @Functor.isContinuous_comp _ _ _ _ _ _
    (overIncl K i) (SemiRepresentableFamily.forget K)
    (X.siteTopology.over (K.obj i)) (overTopology X.siteTopology K) X.siteTopology
    (CategoryTheory.Sigma.incl_isContinuous
      (fun index : K.I ↦ X.siteTopology.over (K.obj index)) i)
    (SemiRepresentableFamily.forget_isContinuous X.siteTopology K)

/-- Comparison identifying restriction of `j^*` to a slice with `j_i^*`. -/
def sliceInverseImageComparison (K : Limits.FormalCoproduct.{ι} X.carrier) (i : K.I)
    (G : SheafOfModules.{z} X.structureSheaf) :
    (component K i).obj
      ((Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
        X.structureSheaf).obj G) ≅
      (Cocontinuous.moduleInverseImage (Over.forget (K.obj i)) X.structureSheaf).obj G :=
  (@SheafOfModules.pushforwardComp _ _ _ _ _ _
    (X.siteTopology.over (K.obj i)) (overTopology X.siteTopology K) (overIncl K i) _ _
    (CategoryTheory.Sigma.incl_isContinuous
      (fun index : K.I ↦ X.siteTopology.over (K.obj index)) i)
    (componentRingIso K i).hom X.siteTopology (SemiRepresentableFamily.forget K) _
    inferInstance (𝟙 (ringSheaf K))).app G ≪≫
  (SheafOfModules.pushforwardCongr₂
    (𝟙 (X.structureSheaf.over (K.obj i))) (forget_comp_incl K i)
    (by ext U x; simp [componentRingIso, SemiRepresentableFamily.forget_comp_incl] <;> rfl)).symm.app G

set_option backward.isDefEq.respectTransparency false in
/-- The slice comparison commutes with morphisms of ambient modules. -/
theorem sliceInverseImageComparison_naturality
    (K : Limits.FormalCoproduct.{ι} X.carrier) (i : K.I)
    {G H : SheafOfModules.{z} X.structureSheaf} (f : G ⟶ H) :
    (sliceInverseImageComparison K i G).hom ≫
        (SheafOfModules.overFunctor X.structureSheaf (K.obj i)).map f =
      (component K i).map
          ((Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
            X.structureSheaf).map f) ≫
        (sliceInverseImageComparison K i H).hom := by
  let e : Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
      X.structureSheaf ⋙ component K i ≅
      SheafOfModules.overFunctor X.structureSheaf (K.obj i) :=
    (@SheafOfModules.pushforwardComp _ _ _ _ _ _
      (X.siteTopology.over (K.obj i)) (overTopology X.siteTopology K) (overIncl K i) _ _
      (CategoryTheory.Sigma.incl_isContinuous
        (fun index : K.I ↦ X.siteTopology.over (K.obj index)) i)
      (componentRingIso K i).hom X.siteTopology (SemiRepresentableFamily.forget K) _
      inferInstance (𝟙 (ringSheaf K))) ≪≫
    (SheafOfModules.pushforwardCongr₂
      (𝟙 (X.structureSheaf.over (K.obj i))) (forget_comp_incl K i)
      (by ext U x; simp [componentRingIso, SemiRepresentableFamily.forget_comp_incl] <;> rfl)).symm
  exact (e.hom.naturality f).symm

/-- Component of the coproduct comparison for `j_!`, adjunct to restriction of the
unit of `j_! ⊣ j^*`. -/
def moduleLowerShriekCoprodComponent (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι v, z}] [UnivLE.{v, z}] [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i)))
    (i : K.I) :
    (SheafOfModules.Localization.lowerShriekDirectSum X.structureSheaf (K.obj i)).obj (F i) ⟶
      (moduleLowerShriek K).obj ((modulesEquiv K).inverse.obj F) :=
  ((SheafOfModules.Localization.lowerShriekDirectSumAdjunction
      X.structureSheaf (K.obj i)).homEquiv (F i) _).symm
    ((modulesCounitInvApp K F i) ≫
      (component K i).map
        ((moduleLowerShriekAdjunction K).unit.app
          ((modulesEquiv K).inverse.obj F)) ≫
      (sliceInverseImageComparison K i
        ((moduleLowerShriek K).obj ((modulesEquiv K).inverse.obj F))).hom)

/-- The comparison morphism `⊕ᵢ j_{i,!} F_i ⟶ j_! (F_i)_i` of the coproduct formula
for `j_!`. -/
def moduleLowerShriekCoprod (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι v, z}] [UnivLE.{v, z}] [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i)))
    [HasCoproduct
      fun i : K.I ↦
        (SheafOfModules.Localization.lowerShriekDirectSum X.structureSheaf (K.obj i)).obj (F i)] :
    (∐ fun i : K.I ↦
        (SheafOfModules.Localization.lowerShriekDirectSum X.structureSheaf (K.obj i)).obj (F i)) ⟶
      (moduleLowerShriek K).obj ((modulesEquiv K).inverse.obj F) :=
  Limits.Sigma.desc fun i ↦ moduleLowerShriekCoprodComponent K F i

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct comparison for `j_!` is an isomorphism:
`j_! (F_i)_i ≅ ⊕ᵢ j_{i,!} F_i`. -/
@[instance]
theorem moduleLowerShriekCoprod_isIso (K : Limits.FormalCoproduct.{ι} X.carrier)
    [UnivLE.{max ι v, z}] [UnivLE.{v, z}] [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (F : ∀ i : K.I, SheafOfModules.{z} (X.structureSheaf.over (K.obj i)))
    [HasCoproduct
      fun i : K.I ↦
        (SheafOfModules.Localization.lowerShriekDirectSum X.structureSheaf (K.obj i)).obj (F i)] :
    IsIso (moduleLowerShriekCoprod K F) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e₁ := (moduleLowerShriekAdjunction K).homEquiv
    ((modulesEquiv K).inverse.obj F) N
  let e₂ := (modulesEquiv K).symm.toAdjunction.homEquiv F
    ((Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
      X.structureSheaf).obj N)
  let e₃ :
      (F ⟶ (modulesEquiv K).functor.obj
        ((Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
          X.structureSheaf).obj N)) ≃
      (∀ i : K.I, F i ⟶ (SheafOfModules.overFunctor X.structureSheaf (K.obj i)).obj N) :=
    { toFun := fun f i ↦ f i ≫ (sliceInverseImageComparison K i N).hom
      invFun := fun f i ↦ f i ≫ (sliceInverseImageComparison K i N).inv
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp }
  let e₄ := Equiv.piCongrRight fun i : K.I ↦
    ((SheafOfModules.Localization.lowerShriekDirectSumAdjunction
      X.structureSheaf (K.obj i)).homEquiv (F i) N).symm
  let e := ((e₁.trans e₂).trans e₃).trans e₄
  have he (g : (moduleLowerShriek K).obj ((modulesEquiv K).inverse.obj F) ⟶ N)
      (i : K.I) : e g i = moduleLowerShriekCoprodComponent K F i ≫ g := by
    change ((SheafOfModules.Localization.lowerShriekDirectSumAdjunction
      X.structureSheaf (K.obj i)).homEquiv (F i) N).symm
        ((e₂ (e₁ g)) i ≫ (sliceInverseImageComparison K i N).hom) = _
    rw [moduleLowerShriekCoprodComponent,
      ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    simp only [e₁, e₂, Adjunction.homEquiv_unit]
    change (modulesCounitInvApp K F i ≫
      (component K i).map
        ((moduleLowerShriekAdjunction K).unit.app ((modulesEquiv K).inverse.obj F) ≫
          (Cocontinuous.moduleInverseImage (SemiRepresentableFamily.forget K)
            X.structureSheaf).map g)) ≫
        (sliceInverseImageComparison K i N).hom = _
    rw [Functor.map_comp, Category.assoc, Category.assoc,
      ← sliceInverseImageComparison_naturality]
    simp only [Category.assoc]
  constructor
  · intro g h eq
    apply e.injective
    funext i
    rw [he, he]
    have hi := congrArg (fun f ↦ Limits.Sigma.ι
      (fun i : K.I ↦
        (SheafOfModules.Localization.lowerShriekDirectSum X.structureSheaf (K.obj i)).obj
          (F i)) i ≫ f) eq
    simpa only [moduleLowerShriekCoprod, Limits.Sigma.ι_desc_assoc] using hi
  · intro g
    obtain ⟨h, hh⟩ := e.surjective (fun i ↦ Limits.Sigma.ι
      (fun i : K.I ↦
        (SheafOfModules.Localization.lowerShriekDirectSum X.structureSheaf (K.obj i)).obj
          (F i)) i ≫ g)
    refine ⟨h, ?_⟩
    apply Limits.Sigma.hom_ext
    intro i
    simpa only [moduleLowerShriekCoprod, Limits.Sigma.ι_desc_assoc, he] using congrFun hh i

/-- The localization of a ringed site at a singleton family `{U}` compares to the
ordinary slice localization at `U`. -/
def singletonFunctor {U : X.carrier} :
    OverSite ((Limits.FormalCoproduct.incl.{ι} X.carrier).obj U) ⥤ Over U :=
  CategoryTheory.Sigma.desc fun _ ↦ 𝟭 _

/-- Slice inclusion of `C / U` into the localization category at the singleton `{U}`. -/
def singletonInverse {U : X.carrier} :
    Over U ⥤ OverSite ((Limits.FormalCoproduct.incl.{ι} X.carrier).obj U) :=
  @CategoryTheory.Sigma.incl PUnit.{ι + 1} (fun _ ↦ Over U) _ PUnit.unit

end RingedSite.Localization.AtSR
