module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.SiteExtComparison
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Linear.FunctorCategory

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualLinearSheafHom
variable (Y : Scheme.{u}) (R : Type (u + 1)) [CommRing R]
variable (F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

/-- Local linear morphisms on the actual slice category, with pointwise scalars. -/
def presheaf : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R where
  obj U := ModuleCat.of R ((Over.forget U.unop).op ⋙ F.obj ⟶
    (Over.forget U.unop).op ⋙ G.obj)
  map f := ModuleCat.ofHom
    { toFun := fun α ↦ Functor.whiskerLeft (Over.map f.unop).op α
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact ConcreteCategory.congr_hom ((presheafHom F.obj G.obj).map_id U) α
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact ConcreteCategory.congr_hom ((presheafHom F.obj G.obj).map_comp f g) α

/-- Linear local morphisms glue uniquely because their target is a sheaf. -/
theorem isSheaf : Presheaf.IsSheaf Y.smallEtaleTopology (presheaf Y R F G) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget Y.smallEtaleTopology (presheaf Y R F G)
    (forget (ModuleCat.{u + 1} R))).2
  exact G.property.hom F.obj

/-- The linear internal-Hom sheaf, without a chosen abstract closed structure. -/
def obj : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R) :=
  ⟨presheaf Y R F G, isSheaf Y R F G⟩

/-- Functoriality in the target is pointwise postcomposition. -/
def map {G H : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)} (f : G ⟶ H) :
    obj Y R F G ⟶ obj Y R F H :=
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun α ↦ α ≫ Functor.whiskerLeft (Over.forget U.unop).op f.hom
          map_add' := by intros; exact Preadditive.add_comp _ _ _ _ _ _
          map_smul' := by intros; exact Linear.smul_comp _ _ _ _ _ _ }
      naturality := by intros; rfl }

/-- Actual covariant linear internal Hom with fixed source. -/
def functor : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R) ⥤
    Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R) where
  obj := obj Y R F
  map := map Y R F
  map_id G := by
    ext U α
    change α ≫ 𝟙 _ = α
    exact Category.comp_id α
  map_comp f g := by
    ext U α
    change α ≫ Functor.whiskerLeft (Over.forget U.unop).op (f.hom ≫ g.hom) =
      (α ≫ Functor.whiskerLeft (Over.forget U.unop).op f.hom) ≫
        Functor.whiskerLeft (Over.forget U.unop).op g.hom
    rw [Functor.whiskerLeft_comp, Category.assoc]

instance functor_additive : (functor Y R F).Additive where
  map_add := by
    intro G H f g
    ext U α
    change α ≫ (Functor.whiskerLeft (Over.forget U.unop).op f.hom +
      Functor.whiskerLeft (Over.forget U.unop).op g.hom) =
        (α ≫ Functor.whiskerLeft (Over.forget U.unop).op f.hom) +
          (α ≫ Functor.whiskerLeft (Over.forget U.unop).op g.hom)
    exact Preadditive.comp_add _ _ _ _ _ _

/-- A global local morphism evaluates over the unique map to the terminal etale object. -/
def sectionsToHom (α : (obj Y R F G).obj.obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale Y))) : F ⟶ G :=
  ObjectProperty.homMk
    { app := fun U ↦ α.app (op (Over.mk
        ((MorphismProperty.Over.mkIdTerminal @Etale Y).from U.unop)))
      naturality := by
        intro U V f
        exact α.naturality (Over.homMk f.unop
          ((MorphismProperty.Over.mkIdTerminal @Etale Y).hom_ext _ _) :
            Over.mk ((MorphismProperty.Over.mkIdTerminal @Etale Y).from V.unop) ⟶
              Over.mk ((MorphismProperty.Over.mkIdTerminal @Etale Y).from U.unop)).op }

/-- A sheaf morphism restricts to every object over the terminal etale object. -/
def homToSections (f : F ⟶ G) : (obj Y R F G).obj.obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale Y)) :=
  Functor.whiskerLeft (Over.forget (AlgebraicGeometry.Scheme.Etale.globalEtale Y)).op f.hom

variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation/restriction identifies sections of linear internal Hom with actual morphisms. -/
def sectionsHomIso :
    functor Y R F ⋙ AmbientAssociatedSheaf.sections (X := Y) R ⋙
      forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1} ≅
    ActualHomDerivedExt.homFunctor F :=
  NatIso.ofComponents (fun G ↦
    ({ toFun := sectionsToHom Y R F G
       invFun := homToSections Y R F G
       left_inv := by
         intro α
         apply NatTrans.ext
         funext U
         have h := α.naturality
           (Over.homMk (𝟙 U.unop.left)
             ((MorphismProperty.Over.mkIdTerminal @Etale Y).hom_ext _ _) :
               Over.mk ((MorphismProperty.Over.mkIdTerminal @Etale Y).from U.unop.left) ⟶
                 U.unop).op
         change F.obj.map (𝟙 _) ≫ _ = _ ≫ G.obj.map (𝟙 _) at h
         change α.app (op (Over.mk
           ((MorphismProperty.Over.mkIdTerminal @Etale Y).from U.unop.left))) = α.app U
         dsimp at h ⊢
         simpa using h
       right_inv := by intro f; rfl
       map_add' := by intros; rfl } :
      (obj Y R F G).obj.obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale Y)) ≃+ (F ⟶ G)).toAddCommGrpIso)
    (by
      intro G H f
      ext α
      change sectionsToHom Y R F H
        (α ≫ Functor.whiskerLeft
          (Over.forget (AlgebraicGeometry.Scheme.Etale.globalEtale Y)).op f.hom) =
        sectionsToHom Y R F G α ≫ f
      rfl)

end ActualLinearSheafHom
