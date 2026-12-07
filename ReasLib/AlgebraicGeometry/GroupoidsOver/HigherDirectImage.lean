module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.AlgebraicGeometry.GroupoidsOver.RingedTopos
public import ReasLib.CategoryTheory.Functor.Exactness.Additive

/-!
# Higher direct images on associated τ-sites

The underived pushforward `f_*` of a 1-morphism of categories fibred in groupoids
is the cocontinuous sheaf pushforward of the cartesian total functor on each
associated `τ`-site. Higher direct images are the right derived functors of that
pushforward on abelian sheaves and on sheaves of modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ConcreteCategory Functor Limits FiberedCategoryOver.Groupoids
open scoped Bicategory

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.rightDerived` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImageFunctor`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- Pointwise right Kan extensions along the opposite cartesian total functor exist on
abelian presheaves. -/
instance toCartesianBasedFunctor_op_hasPointwiseRightKanExtension_addCommGrpCat
    {X Y : GroupoidsOver S} (f : X ⟶ Y)
    (P : X.totalᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (toCartesianBasedFunctor f).toFunctor.op.HasPointwiseRightKanExtension P := by
  intro y
  infer_instance

/-- The underived abelian pushforward `f_*` on associated `τ`-sites. -/
abbrev abelianPushforward {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology) :
    Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1} ⥤
      Sheaf (Y.associatedTopology τ) AddCommGrpCat.{u + 1} :=
  (toCartesianBasedFunctor f).toFunctor.sheafPushforwardCocontinuous
    AddCommGrpCat.{u + 1} (X.associatedTopology τ) (Y.associatedTopology τ)

/-- `abelianPushforward f τ` is the cocontinuous sheaf pushforward of the cartesian
total functor. -/
theorem abelianPushforward_eq {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology) :
    abelianPushforward f τ =
      (toCartesianBasedFunctor f).toFunctor.sheafPushforwardCocontinuous
        AddCommGrpCat.{u + 1} (X.associatedTopology τ) (Y.associatedTopology τ) :=
  rfl

/-- Cocontinuous abelian pushforward on associated `τ`-sites is additive. -/
instance abelianPushforward_additive {X Y : GroupoidsOver S} (f : X ⟶ Y)
    (τ : StandardTopology) :
    (abelianPushforward f τ).Additive := by
  let L := (toCartesianBasedFunctor f).toFunctor.op
  letI : L.ran.Additive := (L.ranAdjunction AddCommGrpCat.{u + 1}).right_adjoint_additive
  change (ObjectProperty.lift _ (sheafToPresheaf _ _ ⋙ L.ran) _).Additive
  infer_instance

/-- Associated `τ`-module sheaves admit injective resolutions. -/
instance associatedModules_hasInjectiveResolutions {𝒳 : GroupoidsOver S}
    {σ : StandardTopology} :
    HasInjectiveResolutions (SheafOfModules.{u + 1} (associatedStructureSheaf 𝒳 σ)) := by
  infer_instance

/-- Forgetting module structure on an associated site preserves finite colimits. -/
instance associatedToSheaf_preservesFiniteColimits {𝒳 : GroupoidsOver S}
    {σ : StandardTopology} :
    PreservesFiniteColimits
      (SheafOfModules.toSheaf.{u + 1} (associatedStructureSheaf 𝒳 σ)) := by
  exact SheafOfModules.toSheaf_preservesFiniteColimits_native _

/-- Forgetting module structure on an associated `τ`-site preserves homology. -/
instance associatedToSheaf_preservesHomology {𝒳 : GroupoidsOver S}
    {σ : StandardTopology} :
    (SheafOfModules.toSheaf.{u + 1} (associatedStructureSheaf 𝒳 σ)).PreservesHomology :=
  inferInstance

variable {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)
variable [HasSheafify (X.associatedTopology τ) AddCommGrpCat.{u + 1}]
variable [HasSheafify (Y.associatedTopology τ) AddCommGrpCat.{u + 1}]
section AbelianDerived

variable [HasInjectiveResolutions
    (Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1})]

/-- The degree-`i` higher direct image functor `R^i f_*` on abelian sheaves. -/
abbrev higherDirectImageFunctor (i : ℕ) :
    Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1} ⥤
      Sheaf (Y.associatedTopology τ) AddCommGrpCat.{u + 1} :=
  (abelianPushforward f τ).rightDerived i

/-- The degree-`i` higher direct image `R^i f_* F` of an abelian sheaf. -/
abbrev higherDirectImage (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1})
    (i : ℕ) :
    Sheaf (Y.associatedTopology τ) AddCommGrpCat.{u + 1} :=
  (higherDirectImageFunctor f τ i).obj F

/-- `higherDirectImage f τ F i` is the object map of `rightDerived` of abelian
pushforward. -/
theorem higherDirectImage_eq (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1})
    (i : ℕ) :
    higherDirectImage f τ F i = ((abelianPushforward f τ).rightDerived i).obj F :=
  rfl

end AbelianDerived

/-- The ring homomorphism `O_Y(y) ⟶ O_X(x)` attached to a structured arrow for the
cartesian total functor of `f`. -/
def modulePushforwardRingHom (y : Y.totalᵒᵖ)
    (s : StructuredArrow y (toCartesianBasedFunctor f).toFunctor.op) :
    (associatedStructureSheaf Y τ).obj.obj y ⟶
      (associatedStructureSheaf X τ).obj.obj s.right :=
  (associatedStructureSheaf Y τ).obj.map s.hom ≫
    (associatedStructureSheafInverseImageIso f τ).hom.hom.app s.right

/-- Compatibility of the coefficient homomorphisms with structured arrows. -/
theorem modulePushforwardRingHom_naturality (y : Y.totalᵒᵖ)
    {s t : StructuredArrow y (toCartesianBasedFunctor f).toFunctor.op} (g : s ⟶ t) :
    modulePushforwardRingHom f τ y s ≫ (associatedStructureSheaf X τ).obj.map g.right =
      modulePushforwardRingHom f τ y t := by
  have h := (associatedStructureSheafInverseImageIso f τ).hom.hom.naturality g.right
  dsimp only [modulePushforwardRingHom]
  erw [Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, StructuredArrow.w]
  rfl

/-- The underlying abelian group of `f_* G` at `y`. -/
abbrev modulePushforwardObjAbelian
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ) :
    AddCommGrpCat.{u + 1} :=
  ((abelianPushforward f τ).obj
      ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).obj.obj y

/-- Scalar multiplication by a section of `O_Y` on the underlying abelian group of
`f_* G` at `y`, obtained by acting on the right Kan extension cone. -/
def modulePushforwardSmulHom
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (r : (associatedStructureSheaf Y τ).obj.obj y) :
    modulePushforwardObjAbelian f τ G y ⟶ modulePushforwardObjAbelian f τ G y :=
  let L := (toCartesianBasedFunctor f).toFunctor.op
  let P := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj
  let e := L.ranObjObjIsoLimit P y
  let D := StructuredArrow.proj y L ⋙ P
  limit.lift D
      { pt := (L.ran.obj P).obj y
        π :=
          { app := fun s ↦
              e.hom ≫
                limit.π D s ≫
                  (G.val.obj s.right).smul ((modulePushforwardRingHom f τ y s).hom r)
            naturality := by
              intro s t g
              erw [Category.assoc, Category.assoc, G.val.smul_map]
              have hr := CategoryTheory.congr_fun
                (modulePushforwardRingHom_naturality f τ y g) r
              simp only [RingCat.hom_comp, RingHom.comp_apply] at hr
              erw [hr]
              erw [limit.w_assoc] <;> rfl } } ≫
    e.inv

/-- Scalar action commutes with each limit projection. -/
theorem modulePushforwardSmulHom_π
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (r : (associatedStructureSheaf Y τ).obj.obj y)
    (s : StructuredArrow y (toCartesianBasedFunctor f).toFunctor.op) :
    modulePushforwardSmulHom f τ G y r ≫
        ((toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y).hom ≫
        limit.π _ s =
      ((toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y).hom ≫
        limit.π _ s ≫ (G.val.obj s.right).smul ((modulePushforwardRingHom f τ y s).hom r) := by
  simp only [modulePushforwardSmulHom, Category.assoc, Iso.inv_hom_id_assoc]
  exact limit.lift_π _ _

/-- The limit projections separate sections of abelian pushforward. -/
theorem modulePushforwardObjAbelian_ext
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (a b : modulePushforwardObjAbelian f τ G y)
    (h : ∀ s : StructuredArrow y (toCartesianBasedFunctor f).toFunctor.op,
      ((((toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y).hom ≫
        limit.π _ s).hom a) =
      ((((toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y).hom ≫
        limit.π _ s).hom b)) : a = b := by
  let e := (toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
    ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  exact Concrete.limit_ext _ _ _ h

/-- The scalar action on a section is computed on each limit projection. -/
theorem modulePushforwardSmulHom_π_apply
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (r : (associatedStructureSheaf Y τ).obj.obj y)
    (s : StructuredArrow y (toCartesianBasedFunctor f).toFunctor.op)
    (a : modulePushforwardObjAbelian f τ G y) :
    ((((toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y).hom ≫
        limit.π _ s).hom ((modulePushforwardSmulHom f τ G y r).hom a)) =
      @SMul.smul ((associatedStructureSheaf X τ).obj.obj s.right)
        (G.val.obj s.right) inferInstance ((modulePushforwardRingHom f τ y s).hom r)
        ((((toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y).hom ≫
        limit.π _ s).hom a : G.val.obj s.right) := by
  exact CategoryTheory.congr_fun (modulePushforwardSmulHom_π f τ G y r s) a

/-- The unit scalar acts as the identity. -/
theorem modulePushforward_one_smul
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (a : modulePushforwardObjAbelian f τ G y) :
    (modulePushforwardSmulHom f τ G y 1).hom a = a := by
  apply modulePushforwardObjAbelian_ext f τ G y
  intro s
  erw [modulePushforwardSmulHom_π_apply]
  simp only [_root_.map_one]
  exact @MulAction.one_smul ((associatedStructureSheaf X τ).obj.obj s.right)
    (G.val.obj s.right) inferInstance inferInstance _

/-- Multiplication of scalars corresponds to composition of their actions. -/
theorem modulePushforward_mul_smul
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (r s : (associatedStructureSheaf Y τ).obj.obj y) (a : modulePushforwardObjAbelian f τ G y) :
    (modulePushforwardSmulHom f τ G y (r * s)).hom a = (modulePushforwardSmulHom f τ G y r).hom ((modulePushforwardSmulHom f τ G y s).hom a) := by
  apply modulePushforwardObjAbelian_ext f τ G y
  intro t
  erw [modulePushforwardSmulHom_π_apply, modulePushforwardSmulHom_π_apply,
    modulePushforwardSmulHom_π_apply]
  simp only [_root_.map_mul]
  exact @SemigroupAction.mul_smul ((associatedStructureSheaf X τ).obj.obj t.right)
    (G.val.obj t.right) inferInstance inferInstance _ _ _

/-- Every scalar sends zero to zero. -/
theorem modulePushforward_smul_zero
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (r : (associatedStructureSheaf Y τ).obj.obj y) :
    (modulePushforwardSmulHom f τ G y r).hom 0 = 0 :=
  map_zero _

/-- Scalar action is additive in the section. -/
theorem modulePushforward_smul_add
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (r : (associatedStructureSheaf Y τ).obj.obj y) (a b : modulePushforwardObjAbelian f τ G y) :
    (modulePushforwardSmulHom f τ G y r).hom (a + b) = (modulePushforwardSmulHom f τ G y r).hom a + (modulePushforwardSmulHom f τ G y r).hom b :=
  map_add _ a b

/-- The action is additive in the scalar. -/
theorem modulePushforward_add_smul
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (r s : (associatedStructureSheaf Y τ).obj.obj y) (a : modulePushforwardObjAbelian f τ G y) :
    (modulePushforwardSmulHom f τ G y (r + s)).hom a = (modulePushforwardSmulHom f τ G y r).hom a + (modulePushforwardSmulHom f τ G y s).hom a := by
  apply modulePushforwardObjAbelian_ext f τ G y
  intro t
  erw [_root_.map_add, modulePushforwardSmulHom_π_apply, modulePushforwardSmulHom_π_apply,
    modulePushforwardSmulHom_π_apply]
  simp only [_root_.map_add]
  exact @Module.add_smul ((associatedStructureSheaf X τ).obj.obj t.right)
    (G.val.obj t.right) inferInstance inferInstance inferInstance _ _ _

/-- The zero scalar annihilates every section. -/
theorem modulePushforward_zero_smul
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ)
    (a : modulePushforwardObjAbelian f τ G y) :
    (modulePushforwardSmulHom f τ G y 0).hom a = 0 := by
  apply modulePushforwardObjAbelian_ext f τ G y
  intro s
  erw [modulePushforwardSmulHom_π_apply]
  simp only [_root_.map_zero]
  refine (@Module.zero_smul ((associatedStructureSheaf X τ).obj.obj s.right)
    (G.val.obj s.right) inferInstance inferInstance inferInstance _).trans ?_
  exact (_root_.map_zero
    ((((toCartesianBasedFunctor f).toFunctor.op.ranObjObjIsoLimit
      ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj y).hom ≫
      limit.π _ s).hom)).symm

/-- The `O_Y(y)`-module structure on the underlying abelian group of `f_* G` at `y`. -/
instance modulePushforwardObjModule
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ) :
    Module ((associatedStructureSheaf Y τ).obj.obj y)
      (modulePushforwardObjAbelian f τ G y) where
  smul r a := (modulePushforwardSmulHom f τ G y r).hom a
  one_smul := modulePushforward_one_smul f τ G y
  mul_smul := modulePushforward_mul_smul f τ G y
  smul_zero := modulePushforward_smul_zero f τ G y
  smul_add := modulePushforward_smul_add f τ G y
  add_smul := modulePushforward_add_smul f τ G y
  zero_smul := modulePushforward_zero_smul f τ G y

/-- The value of the underived module pushforward at an object of `Y`. -/
def modulePushforwardObj
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ) :
    ModuleCat.{u + 1} ((associatedStructureSheaf Y τ).obj.obj y) :=
  ModuleCat.of _ (modulePushforwardObjAbelian f τ G y)

/-- Restriction in abelian pushforward commutes with limit projections. -/
theorem modulePushforwardMap_π
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) {y y' : Y.totalᵒᵖ}
    (β : y ⟶ y') (s : StructuredArrow y' (toCartesianBasedFunctor f).toFunctor.op) :
    let L := (toCartesianBasedFunctor f).toFunctor.op
    let P := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj
    (L.ran.obj P).map β ≫ (L.ranObjObjIsoLimit P y').hom ≫ limit.π _ s =
      (L.ranObjObjIsoLimit P y).hom ≫ limit.π _ (StructuredArrow.mk (β ≫ s.hom)) := by
  dsimp only
  simp [ranObjObjIsoLimit_hom_π, Functor.map_comp, Category.assoc] <;> rfl

/-- Restriction on sections is computed by precomposing a structured arrow. -/
theorem modulePushforwardMap_π_apply
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) {y y' : Y.totalᵒᵖ}
    (β : y ⟶ y') (s : StructuredArrow y' (toCartesianBasedFunctor f).toFunctor.op)
    (a : modulePushforwardObjAbelian f τ G y) :
    let L := (toCartesianBasedFunctor f).toFunctor.op
    let P := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj
    (((L.ranObjObjIsoLimit P y').hom ≫ limit.π _ s).hom
      (((L.ran.obj P).map β).hom a)) =
      (((L.ranObjObjIsoLimit P y).hom ≫
        limit.π _ (StructuredArrow.mk (β ≫ s.hom))).hom a) := by
  exact CategoryTheory.congr_fun (modulePushforwardMap_π f τ G β s) a

/-- Restriction maps of underived module pushforward, as the abelian cocontinuous
restriction maps. -/
def modulePushforwardMap
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) {y y' : Y.totalᵒᵖ}
    (β : y ⟶ y') :
    modulePushforwardObj f τ G y ⟶
      (ModuleCat.restrictScalars
          ((associatedStructureSheaf Y τ).obj.map β).hom).obj
        (modulePushforwardObj f τ G y') :=
  ConcreteCategory.ofHom (C := ModuleCat _)
    { toFun :=
        (((abelianPushforward f τ).obj
              ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).obj.map
            β).hom
      map_add' :=
        map_add
          (((abelianPushforward f τ).obj
                ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).obj.map
              β).hom
      map_smul' := by
        intro r a
        change (((abelianPushforward f τ).obj
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).obj.map β).hom
            ((modulePushforwardSmulHom f τ G y r).hom a) =
          (modulePushforwardSmulHom f τ G y'
            (((associatedStructureSheaf Y τ).obj.map β).hom r)).hom
              ((((abelianPushforward f τ).obj
                ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).obj.map β).hom a)
        apply modulePushforwardObjAbelian_ext f τ G y'
        intro t
        erw [modulePushforwardMap_π_apply, modulePushforwardSmulHom_π_apply,
          modulePushforwardSmulHom_π_apply, modulePushforwardMap_π_apply]
        congr 1
        simp [modulePushforwardRingHom, Functor.map_comp] <;> rfl }

/-- Restricting along an identity gives the canonical scalar restriction identity. -/
theorem modulePushforwardMap_id
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ) :
    modulePushforwardMap f τ G (𝟙 y) =
      (ModuleCat.restrictScalarsId' ((associatedStructureSheaf Y τ).obj.map (𝟙 y)).hom
        (congrArg RingCat.Hom.hom ((associatedStructureSheaf Y τ).obj.map_id y))).inv.app
          (modulePushforwardObj f τ G y) := by
  ext a
  change (((abelianPushforward f τ).obj
    ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).obj.map (𝟙 y)).hom a = a
  simp

/-- Restriction along a composite is the composite of scalar-restricted maps. -/
theorem modulePushforwardMap_comp
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ))
    {y y' y'' : Y.totalᵒᵖ} (β : y ⟶ y') (γ : y' ⟶ y'') :
    modulePushforwardMap f τ G (β ≫ γ) =
      modulePushforwardMap f τ G β ≫
        (ModuleCat.restrictScalars _).map (modulePushforwardMap f τ G γ) ≫
        (ModuleCat.restrictScalarsComp'
          ((associatedStructureSheaf Y τ).obj.map β).hom
          ((associatedStructureSheaf Y τ).obj.map γ).hom
          ((associatedStructureSheaf Y τ).obj.map (β ≫ γ)).hom
          (congrArg RingCat.Hom.hom ((associatedStructureSheaf Y τ).obj.map_comp β γ))).inv.app
            (modulePushforwardObj f τ G y'') := by
  ext a
  exact CategoryTheory.congr_fun
    (((abelianPushforward f τ).obj
      ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).obj.map_comp β γ) a

/-- The underived module pushforward as a presheaf of modules. -/
def modulePushforwardPresheaf
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    PresheafOfModules.{u + 1} (associatedStructureSheaf Y τ).obj where
  obj y := modulePushforwardObj f τ G y
  map β := modulePushforwardMap f τ G β
  map_id := modulePushforwardMap_id f τ G
  map_comp := modulePushforwardMap_comp f τ G

/-- The additive presheaf underlying module pushforward is a sheaf. -/
theorem modulePushforwardPresheaf_isSheaf
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    Presheaf.IsSheaf (Y.associatedTopology τ)
      (modulePushforwardPresheaf f τ G).presheaf := by
  exact ((abelianPushforward f τ).obj
    ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G)).property

/-- Pushforward of a module morphism commutes with limit projections. -/
theorem modulePushforwardHomApp_π
    {G G' : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)} (φ : G ⟶ G')
    (y : Y.totalᵒᵖ) (s : StructuredArrow y (toCartesianBasedFunctor f).toFunctor.op) :
    let L := (toCartesianBasedFunctor f).toFunctor.op
    let P := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj
    let P' := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G').obj
    let α := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ).hom
    (L.ran.map α).app y ≫ (L.ranObjObjIsoLimit P' y).hom ≫ limit.π _ s =
      (L.ranObjObjIsoLimit P y).hom ≫ limit.π _ s ≫ α.app s.right := by
  dsimp only
  erw [ranObjObjIsoLimit_hom_π, ranObjObjIsoLimit_hom_π_assoc]
  erw [← NatTrans.naturality_assoc]
  have h := NatTrans.congr_app
    ((toCartesianBasedFunctor f).toFunctor.op.ranCounit.naturality
      ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ).hom) s.right
  exact congrArg (fun k ↦ _ ≫ k) h

/-- The pushforward morphism on sections is computed on each limit projection. -/
theorem modulePushforwardHomApp_π_apply
    {G G' : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)} (φ : G ⟶ G')
    (y : Y.totalᵒᵖ) (s : StructuredArrow y (toCartesianBasedFunctor f).toFunctor.op)
    (a : modulePushforwardObjAbelian f τ G y) :
    let L := (toCartesianBasedFunctor f).toFunctor.op
    let P := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G).obj
    let P' := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G').obj
    let α := ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ).hom
    (((L.ranObjObjIsoLimit P' y).hom ≫ limit.π _ s).hom
      (((L.ran.map α).app y).hom a)) =
      (φ.val.app s.right).hom
        (((L.ranObjObjIsoLimit P y).hom ≫ limit.π _ s).hom a) := by
  exact CategoryTheory.congr_fun (modulePushforwardHomApp_π f τ φ y s) a

/-- A module-sheaf morphism induces a linear map on every pushforward value. -/
def modulePushforwardHomApp
    {G G' : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)} (φ : G ⟶ G')
    (y : Y.totalᵒᵖ) : modulePushforwardObj f τ G y ⟶ modulePushforwardObj f τ G' y :=
  ConcreteCategory.ofHom (C := ModuleCat _)
    { toFun := (((abelianPushforward f τ).map
        ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ)).hom.app y).hom
      map_add' := map_add (((abelianPushforward f τ).map
        ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ)).hom.app y).hom
      map_smul' := by
        intro r a
        change (((abelianPushforward f τ).map
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ)).hom.app y).hom
            ((modulePushforwardSmulHom f τ G y r).hom a) =
          (modulePushforwardSmulHom f τ G' y r).hom
            ((((abelianPushforward f τ).map
              ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ)).hom.app y).hom a)
        apply modulePushforwardObjAbelian_ext f τ G' y
        intro t
        erw [modulePushforwardHomApp_π_apply, modulePushforwardSmulHom_π_apply,
          modulePushforwardSmulHom_π_apply, modulePushforwardHomApp_π_apply]
        exact (φ.val.app t.right).hom.map_smul _ _ }

/-- A module-sheaf morphism induces a morphism of pushforward module presheaves. -/
def modulePushforwardHom
    {G G' : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)} (φ : G ⟶ G') :
    modulePushforwardPresheaf f τ G ⟶ modulePushforwardPresheaf f τ G' where
  app := modulePushforwardHomApp f τ φ
  naturality := by
    intro y y' β
    ext a
    exact CategoryTheory.congr_fun
      (((abelianPushforward f τ).map
        ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map φ)).hom.naturality β) a

/-- The induced pushforward morphism preserves identities. -/
theorem modulePushforwardHom_id
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    modulePushforwardHom f τ (𝟙 G) = 𝟙 (modulePushforwardPresheaf f τ G) := by
  ext y a
  change (((abelianPushforward f τ).map
    ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).map (𝟙 G))).hom.app y).hom a = a
  simp

/-- The induced pushforward morphism preserves composition. -/
theorem modulePushforwardHom_comp
    {G G' G'' : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)}
    (φ : G ⟶ G') (ψ : G' ⟶ G'') :
    modulePushforwardHom f τ (φ ≫ ψ) =
      modulePushforwardHom f τ φ ≫ modulePushforwardHom f τ ψ := by
  ext y a
  exact CategoryTheory.congr_fun
    (NatTrans.congr_app
      (congrArg (fun k ↦ k.hom)
        ((SheafOfModules.toSheaf (associatedStructureSheaf X τ) ⋙
          abelianPushforward f τ).map_comp φ ψ)) y) a

/-- The underived pushforward of associated module sheaves. -/
def modulePushforward :
    SheafOfModules.{u + 1} (associatedStructureSheaf X τ) ⥤
      SheafOfModules.{u + 1} (associatedStructureSheaf Y τ) where
  obj G :=
    { val := modulePushforwardPresheaf f τ G
      isSheaf := modulePushforwardPresheaf_isSheaf f τ G }
  map φ := ⟨modulePushforwardHom f τ φ⟩
  map_id G := congrArg SheafOfModules.Hom.mk (modulePushforwardHom_id f τ G)
  map_comp φ ψ := congrArg SheafOfModules.Hom.mk (modulePushforwardHom_comp f τ φ ψ)

/-- Cocontinuous module pushforward on associated `τ`-sites is additive. -/
instance modulePushforward_additive : (modulePushforward f τ).Additive where
  map_add {G G'} φ ψ := by
    ext y a
    exact CategoryTheory.congr_fun
      (NatTrans.congr_app
        (congrArg (fun k ↦ k.hom)
          ((SheafOfModules.toSheaf (associatedStructureSheaf X τ) ⋙
            abelianPushforward f τ).map_add (f := φ) (g := ψ))) y) a

/-- Forgetting module structure after underived module pushforward recovers abelian
cocontinuous pushforward. -/
def modulePushforward_toSheafIso :
    modulePushforward f τ ⋙
        SheafOfModules.toSheaf (associatedStructureSheaf Y τ) ≅
      SheafOfModules.toSheaf (associatedStructureSheaf X τ) ⋙ abelianPushforward f τ :=
  NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _ (Iso.refl _))
    (by
      intro G G' φ
      ext y a
      rfl)

/-- The degree-`i` higher direct image functor `R^i f_*` on sheaves of modules. -/
abbrev higherDirectImageModuleFunctor (i : ℕ) :
    SheafOfModules.{u + 1} (associatedStructureSheaf X τ) ⥤
      SheafOfModules.{u + 1} (associatedStructureSheaf Y τ) :=
  (modulePushforward f τ).rightDerived i

/-- The degree-`i` higher direct image `R^i f_* G` of a sheaf of modules. -/
abbrev higherDirectImageModule
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (i : ℕ) :
    SheafOfModules.{u + 1} (associatedStructureSheaf Y τ) :=
  (higherDirectImageModuleFunctor f τ i).obj G

/-- `higherDirectImageModule f τ G i` is the object map of `rightDerived` of module
pushforward. -/
theorem higherDirectImageModule_eq
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (i : ℕ) :
    higherDirectImageModule f τ G i = ((modulePushforward f τ).rightDerived i).obj G :=
  rfl

end AlgebraicGeometry.GroupoidsOver
