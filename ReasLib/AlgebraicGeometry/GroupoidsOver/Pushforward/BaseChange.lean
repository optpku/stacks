module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.InverseImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.HigherDirectImage
public import ReasLib.CategoryTheory.Adjunction.BaseChange

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.ConcreteCategory CategoryTheory.Limits
open CategoryTheory.Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Pushforward

variable {S : Scheme.{u}}
variable {X Y Y' : GroupoidsOver S} (f : X ⟶ Y) (g : Y' ⟶ Y) (τ : StandardTopology)

/-- Continuous-cocontinuous adjunction `f⁻¹ ⊣ f_*` on associated abelian `τ`-sheaves. -/
abbrev abelianInverseImageAdjunction :
    associatedAbelianInverseImage f τ ⊣ abelianPushforward f τ :=
  (toCartesianBasedFunctor f).toFunctor.sheafAdjunctionCocontinuous
    AddCommGrpCat.{u + 1} (X.associatedTopology τ) (Y.associatedTopology τ)

/-- The canonical underived comparison `g⁻¹ f_* ⟶ f'_* (g')⁻¹` of abelian sheaves,
the mate of `abelianInverseImage_twoFibreIso`. -/
def abelianBaseChangeHom :
    abelianPushforward f τ ⋙ associatedAbelianInverseImage g τ ⟶
      associatedAbelianInverseImage (fibreProductSnd f g) τ ⋙
        abelianPushforward (fibreProductFst f g) τ :=
  CategoryTheory.DerivedBaseChange.map
    (abelianInverseImageAdjunction f τ)
    (abelianInverseImageAdjunction (fibreProductFst f g) τ)
    (abelianInverseImage_twoFibreIso f τ g)

/-- Reverse base change transports compatible section families along the
Cartesian reverse comma indices (Stacks, Tag 075B). -/
def abelianBaseChangeInv_app
    (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1}) :
    (abelianPushforward (fibreProductFst f g) τ).obj
        ((associatedAbelianInverseImage (fibreProductSnd f g) τ).obj F) ⟶
      (associatedAbelianInverseImage g τ).obj ((abelianPushforward f τ).obj F) :=
  ObjectProperty.homMk
    (@BasedCategory.PseudoPullback.RightKanBaseChange.presheafIso _ _ _ _ _
      (toBasedFunctor g) (toBasedFunctor f) inferInstance inferInstance
      AddCommGrpCat.{u + 1} inferInstance F.obj inferInstance
      (fun P ↦ toCartesianBasedFunctor_op_hasPointwiseRightKanExtension_addCommGrpCat
        (fibreProductFst f g) P)).inv

/-- The canonical mate is the forward compatible-section transport on presheaves. -/
theorem abelianBaseChangeHom_app_hom
    (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1}) :
    ((abelianBaseChangeHom f g τ).app F).hom =
      (@BasedCategory.PseudoPullback.RightKanBaseChange.presheafIso _ _ _ _ _
        (toBasedFunctor g) (toBasedFunctor f) inferInstance inferInstance
        AddCommGrpCat.{u + 1} inferInstance F.obj inferInstance
        (fun P ↦ toCartesianBasedFunctor_op_hasPointwiseRightKanExtension_addCommGrpCat
          (fibreProductFst f g) P)).hom := by
  apply NatTrans.ext
  funext y
  apply @BasedCategory.PseudoPullback.RightKanBaseChange.eq_forwardComponent _ _ _ _ _
    (toBasedFunctor g) (toBasedFunctor f) inferInstance inferInstance
    AddCommGrpCat.{u + 1} inferInstance F.obj inferInstance
    (fun P ↦ toCartesianBasedFunctor_op_hasPointwiseRightKanExtension_addCommGrpCat
      (fibreProductFst f g) P) ((abelianBaseChangeHom f g τ).app F).hom ?_ y.unop
  intro a
  have h := congrArg (fun k ↦ k.hom.app a)
    (mateEquiv_counit (abelianInverseImageAdjunction f τ)
      (abelianInverseImageAdjunction (fibreProductFst f g) τ)
      (abelianInverseImage_twoFibreIso f τ g).hom F)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    abelianInverseImageAdjunction, Functor.sheafAdjunctionCocontinuous_counit_app_hom,
    Functor.ranAdjunction_counit] at h
  change ((abelianBaseChangeHom f g τ).app F).hom.app
        ((BasedCategory.PseudoPullback.fst (toBasedFunctor g) (toBasedFunctor f)).toFunctor.op.obj a) ≫
      ((BasedCategory.PseudoPullback.fst (toBasedFunctor g) (toBasedFunctor f)).toFunctor.op.ranCounit.app
        ((BasedCategory.PseudoPullback.snd (toBasedFunctor g) (toBasedFunctor f)).toFunctor.op ⋙ F.obj)).app a =
    ((abelianInverseImage_twoFibreIso f τ g).hom.app ((abelianPushforward f τ).obj F)).hom.app a ≫
      ((toBasedFunctor f).toFunctor.op.ranCounit.app F.obj).app
        ((BasedCategory.PseudoPullback.snd (toBasedFunctor g) (toBasedFunctor f)).toFunctor.op.obj a) at h
  have hs : ((abelianInverseImage_twoFibreIso f τ g).hom.app
      ((abelianPushforward f τ).obj F)).hom.app a =
    ((toBasedFunctor f).toFunctor.op.ran.obj F.obj).map
      (BasedCategory.PseudoPullback.comparisonIsoApp a.unop).inv.op := by
    let R := (toBasedFunctor f).toFunctor.op.ran.obj F.obj
    let z₀ := (toBasedFunctor g).toFunctor.op.obj
      ((BasedCategory.PseudoPullback.fst (toBasedFunctor g) (toBasedFunctor f)).toFunctor.op.obj a)
    let z₁ := (toBasedFunctor f).toFunctor.op.obj
      ((BasedCategory.PseudoPullback.snd (toBasedFunctor g) (toBasedFunctor f)).toFunctor.op.obj a)
    change (𝟙 (R.obj z₀) ≫ R.map (𝟙 z₀)) ≫
      R.map (BasedCategory.PseudoPullback.comparisonIsoApp a.unop).inv.op ≫
        (R.map (𝟙 z₁) ≫ 𝟙 (R.obj z₁)) =
      R.map (BasedCategory.PseudoPullback.comparisonIsoApp a.unop).inv.op
    rw [R.map_id z₀, R.map_id z₁]
    exact (Category.id_comp _).trans (Category.comp_id _)
  rw [hs] at h
  exact h

/-- The canonical mate and reverse transport of compatible sections are
mutually inverse. This obligation concerns the specified maps, not existence
of an unspecified inverse. -/
theorem abelianBaseChangeInv_app_laws
    (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1}) :
    (abelianBaseChangeHom f g τ).app F ≫ abelianBaseChangeInv_app f g τ F = 𝟙 _ ∧
      abelianBaseChangeInv_app f g τ F ≫ (abelianBaseChangeHom f g τ).app F = 𝟙 _ := by
  constructor
  all_goals
    apply (fullyFaithfulSheafToPresheaf (Y'.associatedTopology τ) AddCommGrpCat.{u + 1}).map_injective
    simp only [Functor.map_comp, Functor.map_id]
  · change ((abelianBaseChangeHom f g τ).app F).hom ≫
      (abelianBaseChangeInv_app f g τ F).hom = 𝟙 _
    rw [abelianBaseChangeHom_app_hom]
    exact (@BasedCategory.PseudoPullback.RightKanBaseChange.presheafIso _ _ _ _ _
      (toBasedFunctor g) (toBasedFunctor f) inferInstance inferInstance
      AddCommGrpCat.{u + 1} inferInstance F.obj inferInstance
      (fun P ↦ toCartesianBasedFunctor_op_hasPointwiseRightKanExtension_addCommGrpCat
        (fibreProductFst f g) P)).hom_inv_id
  · change (abelianBaseChangeInv_app f g τ F).hom ≫
      ((abelianBaseChangeHom f g τ).app F).hom = 𝟙 _
    rw [abelianBaseChangeHom_app_hom]
    exact (@BasedCategory.PseudoPullback.RightKanBaseChange.presheafIso _ _ _ _ _
      (toBasedFunctor g) (toBasedFunctor f) inferInstance inferInstance
      AddCommGrpCat.{u + 1} inferInstance F.obj inferInstance
      (fun P ↦ toCartesianBasedFunctor_op_hasPointwiseRightKanExtension_addCommGrpCat
        (fibreProductFst f g) P)).inv_hom_id

/-- The canonical underived isomorphism `g⁻¹ f_* ≅ f'_* (g')⁻¹` of abelian sheaves on
the chosen 2-fibre product. -/
def abelianBaseChangeIso :
    abelianPushforward f τ ⋙ associatedAbelianInverseImage g τ ≅
      associatedAbelianInverseImage (fibreProductSnd f g) τ ⋙
        abelianPushforward (fibreProductFst f g) τ :=
  NatIso.ofComponents (fun F ↦
    { hom := (abelianBaseChangeHom f g τ).app F
      inv := abelianBaseChangeInv_app f g τ F
      hom_inv_id := (abelianBaseChangeInv_app_laws f g τ F).1
      inv_hom_id := (abelianBaseChangeInv_app_laws f g τ F).2 })
    (fun α ↦ (abelianBaseChangeHom f g τ).naturality α)

/-- The underived abelian comparison is invertible, with the displayed
reverse section transport as inverse. -/
instance abelianBaseChangeHom_isIso :
    IsIso (abelianBaseChangeHom f g τ) :=
  (abelianBaseChangeIso f g τ).isIso_hom

/-- `abelianBaseChangeIso` has forward map the mate of the inverse-image 2-cell. -/
theorem abelianBaseChangeIso_hom :
    (abelianBaseChangeIso f g τ).hom =
      abelianBaseChangeHom f g τ :=
  rfl

/-- The inverse component is the specified transport of compatible sections. -/
theorem abelianBaseChangeIso_inv_app
    (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1}) :
    (abelianBaseChangeIso f g τ).inv.app F = abelianBaseChangeInv_app f g τ F := rfl

/-- Component of the underived abelian base-change isomorphism at a sheaf `F`. -/
def abelianBaseChangeIso_app
    (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1}) :
    (associatedAbelianInverseImage g τ).obj ((abelianPushforward f τ).obj F) ≅
      (abelianPushforward (fibreProductFst f g) τ).obj
        ((associatedAbelianInverseImage (fibreProductSnd f g) τ).obj F) :=
  (abelianBaseChangeIso f g τ).app F

variable [HasSheafify (X.associatedTopology τ) AddCommGrpCat.{u + 1}]
variable [HasSheafify (Y.associatedTopology τ) AddCommGrpCat.{u + 1}]
variable [HasSheafify (Y'.associatedTopology τ) AddCommGrpCat.{u + 1}]
variable [HasSheafify ((fibreProductApex f g).associatedTopology τ) AddCommGrpCat.{u + 1}]

/-- Forgetting module structure identifies the two underived module composites with the
abelian base-change isomorphism. -/
def moduleBaseChangeForgetIso
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    (SheafOfModules.toSheaf (associatedStructureSheaf Y' τ)).obj
      ((associatedModuleInverseImage g τ).obj ((modulePushforward f τ).obj G)) ≅
      (SheafOfModules.toSheaf (associatedStructureSheaf Y' τ)).obj
        ((modulePushforward (fibreProductFst f g) τ).obj
          ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj G)) :=
  (associatedModuleInverseImage_underlyingIso g τ).app ((modulePushforward f τ).obj G) ≪≫
    (associatedAbelianInverseImage g τ).mapIso ((modulePushforward_toSheafIso f τ).app G) ≪≫
    (abelianBaseChangeIso f g τ).app
      ((SheafOfModules.toSheaf (associatedStructureSheaf X τ)).obj G) ≪≫
    ((abelianPushforward (fibreProductFst f g) τ).mapIso
        ((associatedModuleInverseImage_underlyingIso (fibreProductSnd f g) τ).app G)).symm ≪≫
      ((modulePushforward_toSheafIso (fibreProductFst f g) τ).app
          ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj G)).symm

/-- The canonical forgotten base-change map respects the structure-sheaf action. -/
theorem moduleBaseChangeHom_smul
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ))
    (y : Y'.totalᵒᵖ) (r : (associatedStructureSheaf Y' τ).obj.obj y)
    (m : ((associatedModuleInverseImage g τ).obj ((modulePushforward f τ).obj F)).val.obj y) :
    (moduleBaseChangeForgetIso f g τ F).hom.hom.app y (r • m) =
      ((((modulePushforward (fibreProductFst f g) τ).obj
          ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj F)).val.obj y).smul r).hom
        ((moduleBaseChangeForgetIso f g τ F).hom.hom.app y m) := sorry

/-- The component of module base change is the linear lift of its forgotten map. -/
def moduleBaseChangeHom_app
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    (associatedModuleInverseImage g τ).obj ((modulePushforward f τ).obj F) ⟶
      (modulePushforward (fibreProductFst f g) τ).obj
        ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj F) where
  val := PresheafOfModules.homMk (moduleBaseChangeForgetIso f g τ F).hom.hom
    (moduleBaseChangeHom_smul f g τ F)

/-- Module base change is natural in the input module sheaf. -/
theorem moduleBaseChangeHom_naturality
    {F G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)} (α : F ⟶ G) :
    (modulePushforward f τ ⋙ associatedModuleInverseImage g τ).map α ≫
        moduleBaseChangeHom_app f g τ G =
      moduleBaseChangeHom_app f g τ F ≫
        (associatedModuleInverseImage (fibreProductSnd f g) τ ⋙
          modulePushforward (fibreProductFst f g) τ).map α := sorry

/-- The canonical module base-change transformation lifts the forgotten comparison. -/
def moduleBaseChangeHom :
    modulePushforward f τ ⋙ associatedModuleInverseImage g τ ⟶
      associatedModuleInverseImage (fibreProductSnd f g) τ ⋙
        modulePushforward (fibreProductFst f g) τ where
  app := moduleBaseChangeHom_app f g τ
  naturality := fun _ _ α ↦ moduleBaseChangeHom_naturality f g τ α

/-- Forgetting the module comparison gives the specified additive comparison. -/
theorem moduleBaseChangeHom_toSheaf
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    (SheafOfModules.toSheaf (associatedStructureSheaf Y' τ)).map
        ((moduleBaseChangeHom f g τ).app F) =
      (moduleBaseChangeForgetIso f g τ F).hom := rfl

/-- The reverse additive comparison is linear because it is inverse to the
specified linear forward comparison. -/
theorem moduleBaseChangeInv_smul
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ))
    (y : Y'.totalᵒᵖ) (r : (associatedStructureSheaf Y' τ).obj.obj y)
    (m : ((modulePushforward (fibreProductFst f g) τ).obj
      ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj F)).val.obj y) :
    (moduleBaseChangeForgetIso f g τ F).inv.hom.app y (r • m) =
      ((((associatedModuleInverseImage g τ).obj
        ((modulePushforward f τ).obj F)).val.obj y).smul r).hom
        ((moduleBaseChangeForgetIso f g τ F).inv.hom.app y m) := by
  let M := ((associatedModuleInverseImage g τ).obj
    ((modulePushforward f τ).obj F)).val.obj y
  let N := ((modulePushforward (fibreProductFst f g) τ).obj
    ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj F)).val.obj y
  let e := ((sheafToPresheaf (Y'.associatedTopology τ) AddCommGrpCat.{u + 1}).mapIso
    (moduleBaseChangeForgetIso f g τ F)).app y
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  change e.hom (e.inv (r • m)) = e.hom (r • (show M from e.inv m))
  rw [Iso.inv_hom_id_apply]
  change r • m = (moduleBaseChangeForgetIso f g τ F).hom.hom.app y
    (r • (show M from (moduleBaseChangeForgetIso f g τ F).inv.hom.app y m))
  rw [moduleBaseChangeHom_smul]
  change r • m = r • (show N from e.hom (e.inv m))
  rw [Iso.inv_hom_id_apply]

/-- Reverse module base change is the linear lift of the explicit reverse
additive section transport. -/
def moduleBaseChangeInv_app
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    (modulePushforward (fibreProductFst f g) τ).obj
        ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj F) ⟶
      (associatedModuleInverseImage g τ).obj ((modulePushforward f τ).obj F) where
  val := PresheafOfModules.homMk (moduleBaseChangeForgetIso f g τ F).inv.hom
    (moduleBaseChangeInv_smul f g τ F)

/-- Forgetting reverse module base change gives the specified additive inverse. -/
theorem moduleBaseChangeInv_toSheaf
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    (SheafOfModules.toSheaf (associatedStructureSheaf Y' τ)).map
        (moduleBaseChangeInv_app f g τ F) =
      (moduleBaseChangeForgetIso f g τ F).inv := rfl

/-- The canonical underived module base-change isomorphism. -/
def moduleBaseChangeIso :
    modulePushforward f τ ⋙ associatedModuleInverseImage g τ ≅
      associatedModuleInverseImage (fibreProductSnd f g) τ ⋙
        modulePushforward (fibreProductFst f g) τ :=
  NatIso.ofComponents (fun F ↦
    { hom := (moduleBaseChangeHom f g τ).app F
      inv := moduleBaseChangeInv_app f g τ F
      hom_inv_id := by
        apply (SheafOfModules.toSheaf (associatedStructureSheaf Y' τ)).map_injective
        simp only [Functor.map_comp, Functor.map_id, moduleBaseChangeHom_toSheaf,
          moduleBaseChangeInv_toSheaf]
        exact (moduleBaseChangeForgetIso f g τ F).hom_inv_id
      inv_hom_id := by
        apply (SheafOfModules.toSheaf (associatedStructureSheaf Y' τ)).map_injective
        simp only [Functor.map_comp, Functor.map_id, moduleBaseChangeHom_toSheaf,
          moduleBaseChangeInv_toSheaf]
        exact (moduleBaseChangeForgetIso f g τ F).inv_hom_id })
    (fun α ↦ (moduleBaseChangeHom f g τ).naturality α)

/-- The canonical module base-change map is invertible with the displayed
linear reverse comparison as inverse. -/
instance moduleBaseChangeHom_isIso : IsIso (moduleBaseChangeHom f g τ) :=
  (moduleBaseChangeIso f g τ).isIso_hom

/-- The forward module comparison retains its original linear lift. -/
theorem moduleBaseChangeIso_hom :
    (moduleBaseChangeIso f g τ).hom = moduleBaseChangeHom f g τ := rfl

/-- The inverse module comparison is the specified linear reverse transport. -/
theorem moduleBaseChangeIso_inv_app
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    (moduleBaseChangeIso f g τ).inv.app F = moduleBaseChangeInv_app f g τ F := rfl

/-- Component of the underived module base-change isomorphism at a sheaf of modules. -/
def moduleBaseChangeIso_app
    (G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) :
    (associatedModuleInverseImage g τ).obj ((modulePushforward f τ).obj G) ≅
      (modulePushforward (fibreProductFst f g) τ).obj
        ((associatedModuleInverseImage (fibreProductSnd f g) τ).obj G) :=
  (moduleBaseChangeIso f g τ).app G

end AlgebraicGeometry.GroupoidsOver.Pushforward
