module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LowerShriek

/-!
# Module pushforward on associated sites

Pushforward is computed by compatible families over structured arrows. Higher
direct images are the right derived functors of this module-sheaf functor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

namespace ModulePushforward

/-- The diagram of module sections over arrows from a target object, with scalars
restricted along the structure-sheaf comparison and the structural arrow. -/
def diagram (f : X ⟶ Y) (τ : StandardTopology)
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ) :
    StructuredArrow y (toFunctor f).op ⥤
      ModuleCat.{u + 1} ((associatedStructureSheaf Y τ).obj.obj y) :=
  let component := fun a : StructuredArrow y (toFunctor f).op ↦
    (ModuleCat.restrictScalars
      (((associatedStructureSheafInverseImageIso f τ).hom.hom.app a.right).hom.comp
        ((associatedStructureSheaf Y τ).obj.map a.hom).hom)).obj (F.val.obj a.right)
  { obj := component
    map := fun {a b} k ↦ ModuleCat.ofHom (X := component a) (Y := component b)
      { toFun := fun s ↦ F.val.map k.right s
        map_add' := by intro x y; exact map_add _ x y
        map_smul' := by
          intro r s
          let R := (associatedStructureSheaf Y τ).obj
          let R' := (associatedStructureSheaf X τ).obj
          let α : (toFunctor f).op ⋙ R ⟶ R' :=
            (associatedStructureSheafInverseImageIso f τ).hom.hom
          change F.val.map k.right ((α.app a.right (R.map a.hom r)) • s) =
            (α.app b.right (R.map b.hom r)) • F.val.map k.right s
          refine (F.val.map_smul k.right (α.app a.right (R.map a.hom r))
            (show F.val.obj a.right from s)).trans ?_
          have hn : R.map ((toFunctor f).op.map k.right) ≫ α.app b.right =
              α.app a.right ≫ R'.map k.right := α.naturality k.right
          have e : R.map a.hom ≫ α.app a.right ≫ R'.map k.right =
              R.map b.hom ≫ α.app b.right := by
            calc
              _ = R.map a.hom ≫
                  (R.map ((toFunctor f).op.map k.right) ≫ α.app b.right) :=
                congrArg (fun t ↦ R.map a.hom ≫ t) hn.symm
              _ = (R.map a.hom ≫ R.map ((toFunctor f).op.map k.right)) ≫
                  α.app b.right := (Category.assoc _ _ _).symm
              _ = R.map (a.hom ≫ (toFunctor f).op.map k.right) ≫ α.app b.right :=
                congrArg (fun t ↦ t ≫ α.app b.right) (R.map_comp _ _).symm
              _ = R.map b.hom ≫ α.app b.right :=
                congrArg (fun t ↦ R.map t ≫ α.app b.right) k.w
          exact congrArg (fun t ↦ t • F.val.map k.right s)
            (CategoryTheory.congr_fun e r) }
    map_id := by
      intro a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change F.val.map (𝟙 a.right) x = x
      rw [F.val.map_id]
      simp
    map_comp := by
      intro a b c f g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change F.val.map (f.right ≫ g.right) x = F.val.map g.right (F.val.map f.right x)
      rw [F.val.map_comp]
      rfl }

/-- Compatible sections over all structured arrows out of a target object form a
module over the structure ring at that object. -/
def sections (f : X ⟶ Y) (τ : StandardTopology)
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ) :
    ModuleCat.{u + 1} ((associatedStructureSheaf Y τ).obj.obj y) :=
  ModuleCat.of _ (ModuleCat.sectionsSubmodule (diagram f τ F y))

/-- Precomposition of structural arrows preserves compatible families. -/
theorem restriction_mem (f : X ⟶ Y) (τ : StandardTopology)
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ))
    {y z : Y.totalᵒᵖ} (h : y ⟶ z) (s : sections f τ F y) :
    (fun a : StructuredArrow z (toFunctor f).op ↦
      (show F.val.obj a.right from s.val (StructuredArrow.mk (h ≫ a.hom)))) ∈
        ModuleCat.sectionsSubmodule (diagram f τ F z) := by
  intro a b k
  change F.val.map k.right (s.val (StructuredArrow.mk (h ≫ a.hom))) =
    s.val (StructuredArrow.mk (h ≫ b.hom))
  exact s.property (StructuredArrow.homMk
    (f := StructuredArrow.mk (h ≫ a.hom))
    (f' := StructuredArrow.mk (h ≫ b.hom)) k.right (by
      change (h ≫ a.hom) ≫ (toFunctor f).op.map k.right = h ≫ b.hom
      rw [Category.assoc, k.w]))

/-- A module-sheaf morphism acts componentwise on compatible families. -/
theorem map_mem (f : X ⟶ Y) (τ : StandardTopology)
    {F G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)} (φ : F ⟶ G)
    (y : Y.totalᵒᵖ) (s : sections f τ F y) :
    (fun a : StructuredArrow y (toFunctor f).op ↦
      φ.val.app a.right (show F.val.obj a.right from s.val a)) ∈
        ModuleCat.sectionsSubmodule (diagram f τ G y) := by
  intro a b k
  change G.val.map k.right (φ.val.app a.right (s.val a)) =
    φ.val.app b.right (s.val b)
  rw [← PresheafOfModules.naturality_apply]
  congr 1
  exact s.property k

end ModulePushforward

/-- Pushforward of module sheaves, computed by compatible families over structured
arrows, with restrictions given by precomposition of their structural arrows. -/
def associatedModulePushforward (f : X ⟶ Y) (τ : StandardTopology) :
    SheafOfModules.{u + 1} (associatedStructureSheaf X τ) ⥤
      SheafOfModules.{u + 1} (associatedStructureSheaf Y τ) where
  obj F :=
    { val :=
        { obj := ModulePushforward.sections f τ F
          map := fun {y z} h ↦ ModuleCat.ofHom
            (X := ModulePushforward.sections f τ F y)
            (Y := (ModuleCat.restrictScalars ((associatedStructureSheaf Y τ).obj.map h).hom).obj
              (ModulePushforward.sections f τ F z))
            { toFun := fun s ↦ ⟨fun a ↦
                (show F.val.obj a.right from s.val (StructuredArrow.mk (h ≫ a.hom))),
                ModulePushforward.restriction_mem f τ F h s⟩
              map_add' := by intro x y; rfl
              map_smul' := by
                intro r s
                apply Subtype.ext
                funext a
                change
                  (((associatedStructureSheafInverseImageIso f τ).hom.hom.app a.right)
                    ((associatedStructureSheaf Y τ).obj.map (h ≫ a.hom) r)) •
                      (show F.val.obj a.right from
                        s.val (StructuredArrow.mk (h ≫ a.hom))) =
                  (((associatedStructureSheafInverseImageIso f τ).hom.hom.app a.right)
                    ((associatedStructureSheaf Y τ).obj.map a.hom
                      ((associatedStructureSheaf Y τ).obj.map h r))) •
                      (show F.val.obj a.right from
                        s.val (StructuredArrow.mk (h ≫ a.hom)))
                rw [Functor.map_comp]
                rfl }
          map_id := by
            intro y
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro s
            apply Subtype.ext
            funext a
            change (show F.val.obj a.right from
                s.val (StructuredArrow.mk ((𝟙 y) ≫ a.hom))) =
              (show F.val.obj a.right from s.val a)
            rw [Category.id_comp]
            cases a
            rfl
          map_comp := by
            intro y z w h k
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro s
            apply Subtype.ext
            funext a
            change (show F.val.obj a.right from
                s.val (StructuredArrow.mk ((h ≫ k) ≫ a.hom))) =
              (show F.val.obj a.right from
                s.val (StructuredArrow.mk (h ≫ (k ≫ a.hom))))
            rw [Category.assoc] }
      isSheaf := sorry }
  map {F G} φ :=
    { val :=
        { app := fun y ↦ ModuleCat.ofHom
            (X := ModulePushforward.sections f τ F y) (Y := ModulePushforward.sections f τ G y)
            { toFun := fun s ↦ ⟨fun a ↦
                φ.val.app a.right (show F.val.obj a.right from s.val a),
                ModulePushforward.map_mem f τ φ y s⟩
              map_add' := by
                intro x y
                apply Subtype.ext
                funext a
                change φ.val.app a.right (x.val a + y.val a) =
                  φ.val.app a.right (x.val a) + φ.val.app a.right (y.val a)
                exact (φ.val.app a.right).hom.map_add _ _
              map_smul' := by
                intro r s
                apply Subtype.ext
                funext a
                change φ.val.app a.right
                    (((((associatedStructureSheafInverseImageIso f τ).hom.hom.app a.right).hom.comp
                      ((associatedStructureSheaf Y τ).obj.map a.hom).hom) r) •
                      (show F.val.obj a.right from s.val a)) =
                  (((((associatedStructureSheafInverseImageIso f τ).hom.hom.app a.right).hom.comp
                      ((associatedStructureSheaf Y τ).obj.map a.hom).hom) r) •
                    φ.val.app a.right (show F.val.obj a.right from s.val a))
                exact (φ.val.app a.right).hom.map_smul _ _ }
          naturality := by
            intro y z h
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro s
            apply Subtype.ext
            funext a
            change φ.val.app a.right (s.val (StructuredArrow.mk (h ≫ a.hom))) =
              φ.val.app a.right (s.val (StructuredArrow.mk (h ≫ a.hom)))
            rfl } }
  map_id := by
    intro F
    ext y s
    apply Subtype.ext
    funext a
    rfl
  map_comp := by
    intro F G H φ ψ
    ext y s
    apply Subtype.ext
    funext a
    rfl

/-- Evaluating module pushforward gives the compatible-section module. -/
theorem associatedModulePushforward_obj (f : X ⟶ Y) (τ : StandardTopology)
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (y : Y.totalᵒᵖ) :
    ((associatedModulePushforward f τ).obj F).val.obj y =
      ModulePushforward.sections f τ F y := by rfl

/-- Pushforward applies a module-sheaf morphism to each component of a compatible family. -/
theorem associatedModulePushforward_map_apply (f : X ⟶ Y) (τ : StandardTopology)
    {F G : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)} (φ : F ⟶ G)
    (y : Y.totalᵒᵖ) (s : ModulePushforward.sections f τ F y)
    (a : StructuredArrow y (toFunctor f).op) :
    ((((associatedModulePushforward f τ).map φ).val.app y s).val a) =
      φ.val.app a.right (s.val a) := by rfl

/-- Restriction of pushforward sections precomposes the structural arrow of each
component with the target restriction arrow. -/
theorem associatedModulePushforward_restriction_apply (f : X ⟶ Y) (τ : StandardTopology)
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ))
    {y z : Y.totalᵒᵖ} (h : y ⟶ z) (s : ModulePushforward.sections f τ F y)
    (a : StructuredArrow z (toFunctor f).op) :
    ((((associatedModulePushforward f τ).obj F).val.map h s).val a) =
      s.val (StructuredArrow.mk (h ≫ a.hom)) := by rfl

/-- Module pushforward on associated sites is additive. -/
instance associatedModulePushforward_additive (f : X ⟶ Y) (τ : StandardTopology) :
    (associatedModulePushforward f τ).Additive := by
  constructor
  intro F G φ ψ
  ext y s
  apply Subtype.ext
  funext a
  change φ.val.app a.right (s.val a) + ψ.val.app a.right (s.val a) =
    φ.val.app a.right (s.val a) + ψ.val.app a.right (s.val a)
  rfl

variable (f : X ⟶ Y) (τ : StandardTopology)
variable [HasInjectiveResolutions
    (SheafOfModules.{u + 1} (associatedStructureSheaf X τ))]

/-- The degree-`i` higher direct image functor `R^i f_*` on sheaves of modules. -/
abbrev associatedModuleHigherDirectImageFunctor (i : ℕ) :
    SheafOfModules.{u + 1} (associatedStructureSheaf X τ) ⥤
      SheafOfModules.{u + 1} (associatedStructureSheaf Y τ) :=
  (associatedModulePushforward f τ).rightDerived i

/-- The degree-`i` higher direct image `R^i f_* F` of a sheaf of modules. -/
abbrev associatedModuleHigherDirectImage
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (i : ℕ) :
    SheafOfModules.{u + 1} (associatedStructureSheaf Y τ) :=
  (associatedModuleHigherDirectImageFunctor f τ i).obj F

/-- `associatedModuleHigherDirectImage f τ F i` is the object map of `rightDerived`
of module pushforward. -/
theorem associatedModuleHigherDirectImage_eq
    (F : SheafOfModules.{u + 1} (associatedStructureSheaf X τ)) (i : ℕ) :
    associatedModuleHigherDirectImage f τ F i =
      ((associatedModulePushforward f τ).rightDerived i).obj F :=
  rfl

end AlgebraicGeometry.GroupoidsOver
