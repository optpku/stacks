module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Monoidal.Universe
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Universe
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Comparisons for global Künneth statements

`etaleDerivedPushforwardGammaIso` evaluates the sheaf-valued target of the
geometric Künneth map, over any base and hence over `Spec k`. The K-flat
comparison fixes the maps between two-variable and fixed-right tensor models.
The module comparison below also connects the original bifunctor spelling
used by the finite-type global theorem.

The inverse-image tensor construction is owned by `Derived/InverseImage/Tensor`;
this file does not select any such comparison from an unproved existence law.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open scoped ModuleCat.MonoidalCategoryMax

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace AlgebraicGeometry.Scheme.Etale.KunnethComparison

/-- The universe-polymorphic module tensor agrees with monoidal tensoring when
the module carrier universe is at least that of the ring. -/
theorem moduleTensor_eq_curried (Λ : Type v) [CommRing Λ] :
    ModuleCat.TensorProduct.functor.{v, max u v, max u v} Λ = curriedTensor (ModuleCat.{max u v} Λ) := by
  rfl

section Modules

variable (Λ : Type v) [CommRing Λ] [HasDerivedCategory (ModuleCat.{max u v} Λ)]
variable [∀ K L : CochainComplex (ModuleCat.{max u v} Λ) ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor (ModuleCat.{max u v} Λ))
    (ComplexShape.up ℤ)]
variable [DerivedTensor.Right.Has (C := ModuleCat.{max u v} Λ)]

/-- Expose the definitionally identical source to typeclass search. -/
local instance moduleLegacyHas (E : DerivedCategory (ModuleCat.{max u v} Λ)) :
    (DerivedCategory.Bifunctor.Right.sourceFunctor
      (ModuleCat.TensorProduct.functor Λ) E).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{max u v} Λ) (ComplexShape.up ℤ)) := by
  change (DerivedTensor.Right.sourceFunctor E).HasLeftDerivedFunctor _
  infer_instance

/-- The actual fixed-right module comparison to the original finite-type owner. -/
def moduleFixedRightIso (E : DerivedCategory (ModuleCat.{max u v} Λ)) :
    DerivedTensor.Right.functor E ≅
      DerivedCategory.Bifunctor.Right.functor (ModuleCat.TensorProduct.functor Λ) E :=
  Iso.refl _

/-- This comparison preserves the actual counits of the two fixed-right owners. -/
theorem moduleFixedRightIso_counit (E : DerivedCategory (ModuleCat.{max u v} Λ)) :
    Functor.whiskerLeft (DerivedCategory.Qh (C := ModuleCat.{max u v} Λ))
        (moduleFixedRightIso Λ E).hom ≫
      DerivedCategory.Bifunctor.Right.counit (ModuleCat.TensorProduct.functor Λ) E =
        DerivedTensor.Right.counit E := by
  ext K
  change 𝟙 _ ≫ (DerivedTensor.Right.counit E).app K =
    (DerivedTensor.Right.counit E).app K
  exact Category.id_comp _

/-- The objectwise module comparison used to transport the global tensor term. -/
def moduleFixedRightObjIso (K E : DerivedCategory (ModuleCat.{max u v} Λ)) :
    DerivedTensor.Right.obj K E ≅
      DerivedCategory.Bifunctor.Right.obj (ModuleCat.TensorProduct.functor Λ) K E :=
  (moduleFixedRightIso Λ E).app K

end Modules


section GroundComparison

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {T U : C ⥤ C ⥤ C}
variable [T.Additive] [∀ A : C, (T.obj A).Additive]
variable [U.Additive] [∀ A : C, (U.obj A).Additive]

/-- A specified ground tensor isomorphism acts degreewise on its bicomplex. -/
def groundBicomplexIso (e : T ≅ U) (K L : CochainComplex C ℤ) :
    ((T.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L ≅
      ((U.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L where
  hom := HomologicalComplex₂.homMk
    (fun ij ↦ (e.hom.app (K.X ij.1)).app (L.X ij.2))
    (fun i i' j _ ↦ (NatTrans.congr_app (e.hom.naturality (K.d i i')) (L.X j)).symm)
    (fun i j j' _ ↦ ((e.hom.app (K.X i)).naturality (L.d j j')).symm)
  inv := HomologicalComplex₂.homMk
    (fun ij ↦ (e.inv.app (K.X ij.1)).app (L.X ij.2))
    (fun i i' j _ ↦ (NatTrans.congr_app (e.inv.naturality (K.d i i')) (L.X j)).symm)
    (fun i j j' _ ↦ ((e.inv.app (K.X i)).naturality (L.d j j')).symm)
  hom_inv_id := by
    ext i j
    exact NatTrans.congr_app (e.hom_inv_id_app (K.X i)) (L.X j)
  inv_hom_id := by
    ext i j
    exact NatTrans.congr_app (e.inv_hom_id_app (K.X i)) (L.X j)

variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L T (ComplexShape.up ℤ)]
variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L U (ComplexShape.up ℤ)]

/-- Totalize the specified degreewise comparison, fixing the right complex. -/
def groundFixedComplexIso (e : T ≅ U) (P : CochainComplex C ℤ) :
    T.map₂CochainComplex.flip.obj P ≅ U.map₂CochainComplex.flip.obj P :=
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex₂.total.mapIso (groundBicomplexIso e K P) (ComplexShape.up ℤ))
    (by
      intro K L f
      change HomologicalComplex₂.total.map _ _ ≫ HomologicalComplex₂.total.map _ _ =
        HomologicalComplex₂.total.map _ _ ≫ HomologicalComplex₂.total.map _ _
      rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
      congr 1
      ext i j
      change ((T.map (f.f i)).app (P.X j) ≫
          (T.obj (L.X i)).map (𝟙 (P.X j))) ≫
            (e.hom.app (L.X i)).app (P.X j) =
        (e.hom.app (K.X i)).app (P.X j) ≫
          (U.map (f.f i)).app (P.X j) ≫ (U.obj (L.X i)).map (𝟙 (P.X j))
      rw [(T.obj (L.X i)).map_id (P.X j), (U.obj (L.X i)).map_id (P.X j)]
      simpa only [Category.comp_id, NatTrans.comp_app] using
        NatTrans.congr_app (e.hom.naturality (f.f i)) (P.X j))

variable [HasDerivedCategory C]

/-- Descend the specified ground comparison to the actual fixed-right sources. -/
def groundFixedSourceIso (e : T ≅ U) (E : DerivedCategory C) :
    DerivedCategory.Bifunctor.Right.sourceFunctor T E ≅
      DerivedCategory.Bifunctor.Right.sourceFunctor U E :=
  Functor.isoWhiskerRight
    (Functor.Homotopy.liftIso
      (Functor.Homotopy.BifunctorTotal.rightPreservesHomotopy T _)
      (Functor.Homotopy.BifunctorTotal.rightPreservesHomotopy U _)
      (groundFixedComplexIso e (DerivedCategory.Q.objPreimage E)))
    DerivedCategory.Qh

/-- Derive the specified source isomorphism using the existing derived owners. -/
def groundFixedDerivedIso (e : T ≅ U) (E : DerivedCategory C)
    [(DerivedCategory.Bifunctor.Right.sourceFunctor T E).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    [(DerivedCategory.Bifunctor.Right.sourceFunctor U E).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))] :
    DerivedCategory.Bifunctor.Right.functor T E ≅
      DerivedCategory.Bifunctor.Right.functor U E :=
  Functor.leftDerivedNatIso
    (DerivedCategory.Bifunctor.Right.functor T E)
    (DerivedCategory.Bifunctor.Right.functor U E)
    (DerivedCategory.Bifunctor.Right.counit T E)
    (DerivedCategory.Bifunctor.Right.counit U E)
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) (groundFixedSourceIso e E)

/-- The derived comparison retains its specified source normalization. -/
theorem groundFixedDerivedIso_counit (e : T ≅ U) (E : DerivedCategory C)
    [(DerivedCategory.Bifunctor.Right.sourceFunctor T E).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    [(DerivedCategory.Bifunctor.Right.sourceFunctor U E).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))] :
    Functor.whiskerLeft DerivedCategory.Qh (groundFixedDerivedIso e E).hom ≫
        DerivedCategory.Bifunctor.Right.counit U E =
      DerivedCategory.Bifunctor.Right.counit T E ≫ (groundFixedSourceIso e E).hom :=
  Functor.leftDerivedNatTrans_fac
    (DerivedCategory.Bifunctor.Right.functor T E)
    (DerivedCategory.Bifunctor.Right.functor U E)
    (DerivedCategory.Bifunctor.Right.counit T E)
    (DerivedCategory.Bifunctor.Right.counit U E)
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) (groundFixedSourceIso e E).hom

end GroundComparison

section Sheaves

universe w m
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type w) [CommRing Λ]
variable [HasSheafify J (ModuleCat.{max w m} Λ)]
variable [(J.W (A := ModuleCat.{max w m} Λ)).IsMonoidal]

-- Fix the localization structure explicitly, using the selected module tensor.
local instance : MonoidalCategory (Sheaf J (ModuleCat.{max w m} Λ)) :=
  Sheaf.monoidalCategory J (ModuleCat.{max w m} Λ)

/-- The sectionwise tensor comparison is the identity on each module tensor.
Its presheaf naturality is checked on pure tensors. -/
def presheafGroundTensorIso (F G : Cᵒᵖ ⥤ ModuleCat.{max w m} Λ) :
    ModuleCat.TensorProduct.Presheaf.obj F G ≅ F ⊗ G :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    apply ModuleCat.hom_ext
    apply _root_.TensorProduct.ext'
    intro x y
    rfl)

/-- The sheafified section tensor is compared to localized monoidal tensor by
sheafification's tensorator and the actual sheafification counits. -/
def sheafGroundTensorIso (F G : Sheaf J (ModuleCat.{max w m} Λ)) :
    ((ModuleCat.TensorProduct.Sheaf.functor J Λ).obj F).obj G ≅ F ⊗ G :=
  (presheafToSheaf J (ModuleCat.{max w m} Λ)).mapIso
      (presheafGroundTensorIso Λ F.obj G.obj) ≪≫
    (Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{max w m} Λ)) F.obj G.obj).symm ≪≫
    ((sheafificationIso F).symm ⊗ᵢ (sheafificationIso G).symm)

/-- Naturality of the specified sheafification tensor comparison in both inputs. -/
theorem sheafGroundTensorIso_naturality
    {F F' G G' : Sheaf J (ModuleCat.{max w m} Λ)} (f : F ⟶ F') (g : G ⟶ G') :
    ((ModuleCat.TensorProduct.Sheaf.functor J Λ).map f).app G ≫
        ((ModuleCat.TensorProduct.Sheaf.functor J Λ).obj F').map g ≫
          (sheafGroundTensorIso J Λ F' G').hom =
      (sheafGroundTensorIso J Λ F G).hom ≫ (f ⊗ₘ g) := by
  let a := presheafToSheaf J (ModuleCat.{max w m} Λ)
  let t := ModuleCat.TensorProduct.Presheaf.functor (R := Λ) (C := C)
  let c := (sheafificationAdjunction J (ModuleCat.{max w m} Λ)).counit
  have hc (H : Sheaf J (ModuleCat.{max w m} Λ)) :
      (sheafificationIso H).inv = c.app H := by
    apply Sheaf.hom_ext
    simp [c, sheafificationIso, isoSheafify_inv,
      sheafificationAdjunction_counit_app_val]
  have hp : (t.map f.hom).app G.obj ≫ (t.obj F'.obj).map g.hom ≫
        (presheafGroundTensorIso Λ F'.obj G'.obj).hom =
      (presheafGroundTensorIso Λ F.obj G.obj).hom ≫ (f.hom ⊗ₘ g.hom) := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply _root_.TensorProduct.ext'
    intro x y
    rfl
  change a.map ((t.map f.hom).app G.obj) ≫ a.map ((t.obj F'.obj).map g.hom) ≫
      a.map (presheafGroundTensorIso Λ F'.obj G'.obj).hom ≫
      Functor.OplaxMonoidal.δ a F'.obj G'.obj ≫
      ((sheafificationIso F').inv ⊗ₘ (sheafificationIso G').inv) =
    a.map (presheafGroundTensorIso Λ F.obj G.obj).hom ≫
      Functor.OplaxMonoidal.δ a F.obj G.obj ≫
      ((sheafificationIso F).inv ⊗ₘ (sheafificationIso G).inv) ≫ (f ⊗ₘ g)
  simp only [hc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [hp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc]
  rw [tensorHom_comp_tensorHom]
  have hf := c.naturality f
  have hg := c.naturality g
  change a.map f.hom ≫ c.app F' = c.app F ≫ f at hf
  change a.map g.hom ≫ c.app G' = c.app G ≫ g at hg
  rw [hf, hg, ← tensorHom_comp_tensorHom]

/-- The actual ground bifunctor comparison for the legacy sheaf tensor. -/
def sheafGroundFunctorIso :
    ModuleCat.TensorProduct.Sheaf.functor J Λ ≅
      curriedTensor (Sheaf J (ModuleCat.{max w m} Λ)) :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents (fun G ↦ sheafGroundTensorIso J Λ F G)
      (fun {G G'} g ↦ by
        have h := sheafGroundTensorIso_naturality J Λ (𝟙 F) g
        have hi := CategoryTheory.MonoidalCategory.id_tensorHom F g
        simpa using h.trans (congrArg
          (fun t ↦ (sheafGroundTensorIso J Λ F G).hom ≫ t) hi)))
    (fun f ↦ by
      apply NatTrans.ext
      funext G
      have h := sheafGroundTensorIso_naturality J Λ f (𝟙 G)
      have hi := CategoryTheory.MonoidalCategory.tensorHom_id f G
      simpa using h.trans (congrArg
        (fun t ↦ (sheafGroundTensorIso J Λ _ G).hom ≫ t) hi))

variable [HasDerivedCategory (Sheaf J (ModuleCat.{max w m} Λ))]
variable [MonoidalPreadditive (Sheaf J (ModuleCat.{max w m} Λ))]
variable [∀ K L : CochainComplex (Sheaf J (ModuleCat.{max w m} Λ)) ℤ,
  HomologicalComplex.HasMapBifunctor K L
    (ModuleCat.TensorProduct.Sheaf.functor J Λ) (ComplexShape.up ℤ)]
variable [∀ K L : CochainComplex (Sheaf J (ModuleCat.{max w m} Λ)) ℤ,
  HomologicalComplex.HasMapBifunctor K L
    (curriedTensor (Sheaf J (ModuleCat.{max w m} Λ))) (ComplexShape.up ℤ)]
variable [DerivedTensor.Right.Has (C := Sheaf J (ModuleCat.{max w m} Λ))]

/-- The specified source comparison for the original finite-type sheaf tensor. -/
def sheafFixedSourceIso (E : DerivedCategory (Sheaf J (ModuleCat.{max w m} Λ))) :
    DerivedCategory.Bifunctor.Right.sourceFunctor
        (ModuleCat.TensorProduct.Sheaf.functor J Λ) E ≅
      DerivedTensor.Right.sourceFunctor E :=
  groundFixedSourceIso (sheafGroundFunctorIso J Λ) E

variable [∀ E : DerivedCategory (Sheaf J (ModuleCat.{max w m} Λ)),
  (DerivedCategory.Bifunctor.Right.sourceFunctor
    (ModuleCat.TensorProduct.Sheaf.functor J Λ) E).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (Sheaf J (ModuleCat.{max w m} Λ)) (ComplexShape.up ℤ))]

/-- Comparison with the actual fixed-right sheaf tensor in the original
finite-type statement, obtained by deriving the specified ground isomorphism. -/
def sheafFixedRightIso (E : DerivedCategory (Sheaf J (ModuleCat.{max w m} Λ))) :
    DerivedCategory.Bifunctor.Right.functor
        (ModuleCat.TensorProduct.Sheaf.functor J Λ) E ≅
      DerivedTensor.Right.functor E :=
  groundFixedDerivedIso (sheafGroundFunctorIso J Λ) E

/-- Objectwise comparison for the external tensor in the original finite-type theorem. -/
def sheafFixedRightObjIso (K E : DerivedCategory (Sheaf J (ModuleCat.{max w m} Λ))) :
    DerivedCategory.Bifunctor.Right.obj (ModuleCat.TensorProduct.Sheaf.functor J Λ) K E ≅
      DerivedTensor.Right.obj K E :=
  (sheafFixedRightIso J Λ E).app K

/-- The sheaf comparison intertwines the actual counits and the actual source map. -/
theorem sheafFixedRightIso_counit (E : DerivedCategory (Sheaf J (ModuleCat.{max w m} Λ))) :
    Functor.whiskerLeft DerivedCategory.Qh (sheafFixedRightIso J Λ E).hom ≫
        DerivedTensor.Right.counit E =
      DerivedCategory.Bifunctor.Right.counit
        (ModuleCat.TensorProduct.Sheaf.functor J Λ) E ≫
          (sheafFixedSourceIso J Λ E).hom :=
  groundFixedDerivedIso_counit (sheafGroundFunctorIso J Λ) E

end Sheaves

section Sections

universe w m

open Opposite

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type w) [CommRing Λ] [HasSheafify J (ModuleCat.{m} Λ)]

local instance : (sheafToPresheaf J (ModuleCat.{m} Λ)).IsRightAdjoint :=
  HasSheafify.isRightAdjoint

/-- The ordinary sections tensor map is the sheafification unit evaluated at
an object. In particular its value on pure tensors is fixed before any
invertibility assertion is made. -/
def sectionsTensorMap (U : Cᵒᵖ) (F G : Sheaf J (ModuleCat.{m} Λ)) :
    ModuleCat.TensorProduct.obj Λ (F.obj.obj U) (G.obj.obj U) ⟶
      (ModuleCat.TensorProduct.Sheaf.obj J Λ F G).obj.obj U :=
  (toSheafify J (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)).app U

/-- Naturality in both sheaves follows from naturality of sheafification's unit. -/
theorem sectionsTensorMap_naturality (U : Cᵒᵖ)
    {F F' G G' : Sheaf J (ModuleCat.{m} Λ)} (f : F ⟶ F') (g : G ⟶ G') :
    (ModuleCat.TensorProduct.map Λ (f.hom.app U) (g.hom.app U)) ≫
        sectionsTensorMap J Λ U F' G' =
      sectionsTensorMap J Λ U F G ≫
        (((ModuleCat.TensorProduct.Sheaf.functor J Λ).map f).app G ≫
          ((ModuleCat.TensorProduct.Sheaf.functor J Λ).obj F').map g).hom.app U := by
  have h := NatTrans.congr_app (toSheafify_naturality J
    (((ModuleCat.TensorProduct.Presheaf.functor (R := Λ)).map f.hom).app G.obj ≫
      ((ModuleCat.TensorProduct.Presheaf.functor (R := Λ)).obj F'.obj).map g.hom)) U
  change (ModuleCat.TensorProduct.Presheaf.hom f.hom g.hom).app U ≫ _ = _ at h
  have hm : (ModuleCat.TensorProduct.Presheaf.hom f.hom g.hom).app U =
      ModuleCat.TensorProduct.map Λ (f.hom.app U) (g.hom.app U) := by
    apply ModuleCat.hom_ext
    apply _root_.TensorProduct.ext'
    intro x y
    rfl
  rw [hm] at h
  change ModuleCat.TensorProduct.map Λ (f.hom.app U) (g.hom.app U) ≫
      (toSheafify J (ModuleCat.TensorProduct.Presheaf.obj F'.obj G'.obj)).app U =
    (toSheafify J (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)).app U ≫
      ((presheafToSheaf J (ModuleCat.{m} Λ)).map
        (((ModuleCat.TensorProduct.Presheaf.functor (R := Λ)).map f.hom).app G.obj)).hom.app U ≫
      ((presheafToSheaf J (ModuleCat.{m} Λ)).map
        (((ModuleCat.TensorProduct.Presheaf.functor (R := Λ)).obj F'.obj).map g.hom)).hom.app U
  simpa only [sheafifyMap, Functor.map_comp,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Category.assoc] using h

/-- The actual natural transformation comparing sections tensor sections with
sections of the sheaf tensor, with no exactness or field hypothesis. -/
def sectionsTensorNatTrans (U : Cᵒᵖ) :
    ((sheafSections J (ModuleCat.{m} Λ)).obj U).prod
        ((sheafSections J (ModuleCat.{m} Λ)).obj U) ⋙
          Functor.uncurry.obj (ModuleCat.TensorProduct.functor Λ) ⟶
      Functor.uncurry.obj (ModuleCat.TensorProduct.Sheaf.functor J Λ) ⋙
        (sheafSections J (ModuleCat.{m} Λ)).obj U where
  app FG := sectionsTensorMap J Λ U FG.1 FG.2
  naturality FG FG' fg := by
    change (ModuleCat.TensorProduct.map Λ (fg.1.hom.app U) (𝟙 _) ≫
      ModuleCat.TensorProduct.map Λ (𝟙 _) (fg.2.hom.app U)) ≫ _ = _
    have h : ModuleCat.TensorProduct.map Λ (fg.1.hom.app U) (𝟙 (FG.2.obj.obj U)) ≫
        ModuleCat.TensorProduct.map Λ (𝟙 (FG'.1.obj.obj U)) (fg.2.hom.app U) =
      ModuleCat.TensorProduct.map Λ (fg.1.hom.app U) (fg.2.hom.app U) := by
      apply ModuleCat.hom_ext
      apply _root_.TensorProduct.ext'
      intro x y
      rfl
    rw [h]
    exact sectionsTensorMap_naturality J Λ U fg.1 fg.2

/-- Normalization by the ordinary sheafification unit. -/
theorem sectionsTensorNatTrans_app (U : Cᵒᵖ) (F G : Sheaf J (ModuleCat.{m} Λ)) :
    (sectionsTensorNatTrans J Λ U).app (F, G) =
      (toSheafify J (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)).app U := rfl

/- The following two maps are the concrete source-level comparison used
  before passing to either localization or a right-derived sections owner. -/
variable (U : Cᵒᵖ)
variable [((sheafSections J (ModuleCat.{m} Λ)).obj U).Additive]

def sectionsTensorSourceBifunctor (U : Cᵒᵖ) :
    Sheaf J (ModuleCat.{m} Λ) ⥤ Sheaf J (ModuleCat.{m} Λ) ⥤ ModuleCat.{m} Λ :=
  (sheafSections J (ModuleCat.{m} Λ)).obj U ⋙
    ModuleCat.TensorProduct.functor Λ ⋙
      (Functor.whiskeringLeft (Sheaf J (ModuleCat.{m} Λ))
        (ModuleCat.{m} Λ) (ModuleCat.{m} Λ)).obj
        ((sheafSections J (ModuleCat.{m} Λ)).obj U)

instance sectionsTensorSourceBifunctor_additive :
    (sectionsTensorSourceBifunctor J Λ U).Additive := by
  dsimp [sectionsTensorSourceBifunctor]
  infer_instance

instance sectionsTensorSourceBifunctor_obj_additive (F : Sheaf J (ModuleCat.{m} Λ)) :
    ((sectionsTensorSourceBifunctor J Λ U).obj F).Additive := by
  change (((sheafSections J (ModuleCat.{m} Λ)).obj U) ⋙
    (ModuleCat.TensorProduct.functor Λ).obj
      (((sheafSections J (ModuleCat.{m} Λ)).obj U).obj F)).Additive
  infer_instance

instance sectionsTensorSourceBifunctor_preservesZeroMorphisms :
    (sectionsTensorSourceBifunctor J Λ U).PreservesZeroMorphisms := by
  infer_instance

instance sectionsTensorSourceBifunctor_obj_preservesZeroMorphisms
    (F : Sheaf J (ModuleCat.{m} Λ)) :
    ((sectionsTensorSourceBifunctor J Λ U).obj F).PreservesZeroMorphisms := by
  infer_instance

def sectionsTensorTargetBifunctor (U : Cᵒᵖ) :
    Sheaf J (ModuleCat.{m} Λ) ⥤ Sheaf J (ModuleCat.{m} Λ) ⥤ ModuleCat.{m} Λ :=
  ModuleCat.TensorProduct.Sheaf.functor J Λ ⋙
    (Functor.whiskeringRight (Sheaf J (ModuleCat.{m} Λ))
      (Sheaf J (ModuleCat.{m} Λ)) (ModuleCat.{m} Λ)).obj
      ((sheafSections J (ModuleCat.{m} Λ)).obj U)

instance sectionsTensorTargetBifunctor_additive :
    (sectionsTensorTargetBifunctor J Λ U).Additive := by
  change (ModuleCat.TensorProduct.Sheaf.functor J Λ ⋙
    (Functor.whiskeringRight (Sheaf J (ModuleCat.{m} Λ))
      (Sheaf J (ModuleCat.{m} Λ)) (ModuleCat.{m} Λ)).obj
      ((sheafSections J (ModuleCat.{m} Λ)).obj U)).Additive
  infer_instance

instance sectionsTensorTargetBifunctor_obj_additive (F : Sheaf J (ModuleCat.{m} Λ)) :
    ((sectionsTensorTargetBifunctor J Λ U).obj F).Additive := by
  change ((ModuleCat.TensorProduct.Sheaf.functor J Λ).obj F ⋙
    (sheafSections J (ModuleCat.{m} Λ)).obj U).Additive
  infer_instance

instance sectionsTensorTargetBifunctor_preservesZeroMorphisms :
    (sectionsTensorTargetBifunctor J Λ U).PreservesZeroMorphisms := by
  infer_instance

instance sectionsTensorTargetBifunctor_obj_preservesZeroMorphisms
    (F : Sheaf J (ModuleCat.{m} Λ)) :
    ((sectionsTensorTargetBifunctor J Λ U).obj F).PreservesZeroMorphisms := by
  infer_instance

theorem sectionsTensorBicomplexMap_comm₁ (U : Cᵒᵖ)
    (K L : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ)
    : let S := (((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L
      let T := (((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L
      ∀ (i i' j : ℤ), (ComplexShape.up ℤ).Rel i i' →
        sectionsTensorMap J Λ U (K.X i) (L.X j) ≫ (T.d i i').f j =
          (S.d i i').f j ≫ sectionsTensorMap J Λ U (K.X i') (L.X j) := by
  dsimp only
  intro i i' j h
  change sectionsTensorMap J Λ U (K.X i) (L.X j) ≫
      (((ModuleCat.TensorProduct.Sheaf.functor J Λ).map (K.d i i')).app (L.X j)).hom.app U =
    ModuleCat.TensorProduct.map Λ ((K.d i i').hom.app U) (𝟙 _) ≫
      sectionsTensorMap J Λ U (K.X i') (L.X j)
  have hn := (sectionsTensorMap_naturality J Λ U (K.d i i') (𝟙 (L.X j))).symm
  erw [CategoryTheory.Functor.map_id] at hn
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
    ObjectProperty.FullSubcategory.id_hom] using hn

theorem sectionsTensorBicomplexMap_comm₂ (U : Cᵒᵖ)
    (K L : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ)
    : let S := (((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L
      let T := (((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L
      ∀ (i j j' : ℤ), (ComplexShape.up ℤ).Rel j j' →
        sectionsTensorMap J Λ U (K.X i) (L.X j) ≫ (T.X i).d j j' =
          (S.X i).d j j' ≫ sectionsTensorMap J Λ U (K.X i) (L.X j') := by
  dsimp only
  intro i j j' h
  change sectionsTensorMap J Λ U (K.X i) (L.X j) ≫
      (((ModuleCat.TensorProduct.Sheaf.functor J Λ).obj (K.X i)).map (L.d j j')).hom.app U =
    ModuleCat.TensorProduct.map Λ (𝟙 _) ((L.d j j').hom.app U) ≫
      sectionsTensorMap J Λ U (K.X i) (L.X j')
  have hn := (sectionsTensorMap_naturality J Λ U (𝟙 (K.X i)) (L.d j j')).symm
  erw [CategoryTheory.Functor.map_id, NatTrans.id_app] at hn
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    ObjectProperty.FullSubcategory.id_hom] using hn

def sectionsTensorBicomplexMap (U : Cᵒᵖ)
    (K L : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ) :
    (((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L ⟶
      (((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L :=
  HomologicalComplex₂.homMk
    (fun ij ↦ sectionsTensorMap J Λ U (K.X ij.1) (L.X ij.2))
    (fun i i' j h ↦ sectionsTensorBicomplexMap_comm₁ J Λ U K L i i' j h)
    (fun i j j' h ↦ sectionsTensorBicomplexMap_comm₂ J Λ U K L i j j' h)

def sectionsTensorTotalMap (U : Cᵒᵖ)
    (K L : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ) :
    ((((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L).total
        (ComplexShape.up ℤ) ⟶
      ((((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L).total
        (ComplexShape.up ℤ) :=
  HomologicalComplex₂.total.map (sectionsTensorBicomplexMap J Λ U K L) (ComplexShape.up ℤ)

@[simp]
theorem sectionsTensorBicomplexMap_component (U : Cᵒᵖ)
    (K L : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ) (i j : ℤ) :
    ((sectionsTensorBicomplexMap J Λ U K L).f i).f j =
      sectionsTensorMap J Λ U (K.X i) (L.X j) := rfl

theorem sectionsTensorTotalMap_eq_total_map (U : Cᵒᵖ)
    (K L : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ) :
    sectionsTensorTotalMap J Λ U K L =
      HomologicalComplex₂.total.map (sectionsTensorBicomplexMap J Λ U K L)
        (ComplexShape.up ℤ) := rfl

theorem sectionsTensorBicomplexMap_naturality (U : Cᵒᵖ)
    {K K' L L' : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    sectionsTensorBicomplexMap J Λ U K L ≫
        (((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app L ≫
          (((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
            (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K').map g =
      (((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app L ≫
        (((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K').map g ≫
          sectionsTensorBicomplexMap J Λ U K' L' := by
  ext i j : 2
  change sectionsTensorMap J Λ U (K.X i) (L.X j) ≫
      (((ModuleCat.TensorProduct.Sheaf.functor J Λ).map (f.f i)).app (L.X j)).hom.app U ≫
        (((ModuleCat.TensorProduct.Sheaf.functor J Λ).obj (K'.X i)).map (g.f j)).hom.app U =
    (ModuleCat.TensorProduct.map Λ ((f.f i).hom.app U) (𝟙 _) ≫
      ModuleCat.TensorProduct.map Λ (𝟙 _) ((g.f j).hom.app U)) ≫
        sectionsTensorMap J Λ U (K'.X i) (L'.X j)
  have hm : ModuleCat.TensorProduct.map Λ ((f.f i).hom.app U) (𝟙 (L.X j).obj.obj U) ≫
      ModuleCat.TensorProduct.map Λ (𝟙 (K'.X i).obj.obj U) ((g.f j).hom.app U) =
      ModuleCat.TensorProduct.map Λ ((f.f i).hom.app U) ((g.f j).hom.app U) := by
    apply ModuleCat.hom_ext
    apply _root_.TensorProduct.ext'
    intro x y
    rfl
  erw [hm]
  exact (sectionsTensorMap_naturality J Λ U (f.f i) (g.f j)).symm

theorem sectionsTensorTotalMap_naturality (U : Cᵒᵖ)
    {K K' L L' : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    sectionsTensorTotalMap J Λ U K L ≫
        HomologicalComplex₂.total.map
          ((((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
            (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app L ≫
              (((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
                (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K').map g)
          (ComplexShape.up ℤ) =
      HomologicalComplex₂.total.map
          ((((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
            (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app L ≫
              (((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
                (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K').map g)
          (ComplexShape.up ℤ) ≫ sectionsTensorTotalMap J Λ U K' L' := by
  unfold sectionsTensorTotalMap
  rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
  exact congrArg (fun φ ↦ HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))
    (sectionsTensorBicomplexMap_naturality J Λ U f g)

/-- On every summand, totalization uses the original sections tensor map. -/
theorem sectionsTensorTotalMap_ιTotal (U : Cᵒᵖ)
    (K L : CochainComplex (Sheaf J (ModuleCat.{m} Λ)) ℤ)
    (i j n : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (i, j) = n) :
    ((((sectionsTensorSourceBifunctor J Λ U).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L).ιTotal
        (ComplexShape.up ℤ) i j n h ≫ (sectionsTensorTotalMap J Λ U K L).f n =
      sectionsTensorMap J Λ U (K.X i) (L.X j) ≫
        ((((sectionsTensorTargetBifunctor J Λ U).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L).ιTotal
            (ComplexShape.up ℤ) i j n h :=
  HomologicalComplex₂.ιTotal_map _ _ (sectionsTensorBicomplexMap J Λ U K L)
    (ComplexShape.up ℤ) i j n h

end Sections

section SeparablyClosedPoint

open Opposite

variable (k : Type u) [Field k] [hSep : IsSepClosed k]
variable (Λ : Type u) [CommRing Λ]
variable [HasSheafify (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)]

include hSep in
/-- Over a separably closed field, evaluation of the sheafification unit on
the tensor presheaf is invertible. This is a property of the specified
sections map. -/
theorem specSectionsTensorNatTrans_isIso :
    IsIso (sectionsTensorNatTrans
      (Scheme.smallEtaleTopology (Spec (.of k))) Λ
      (op (globalEtale (Spec (.of k))))) := by
  sorry

/-- The sections tensor isomorphism over a separably closed point. Only the
unique inverse of the specified sheafification-unit map is used. -/
def specSectionsTensorIso :
    ((sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
        (op (globalEtale (Spec (.of k))))).prod
      ((sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
        (op (globalEtale (Spec (.of k))))) ⋙
          Functor.uncurry.obj (ModuleCat.TensorProduct.functor Λ) ≅
    Functor.uncurry.obj
        (ModuleCat.TensorProduct.Sheaf.functor
          (Scheme.smallEtaleTopology (Spec (.of k))) Λ) ⋙
      (sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
        (op (globalEtale (Spec (.of k)))) := by
  letI := specSectionsTensorNatTrans_isIso k Λ
  exact asIso (sectionsTensorNatTrans _ Λ _)

/-- The forward isomorphism has the specified ordinary sections normalization. -/
@[simp]
theorem specSectionsTensorIso_hom :
    (specSectionsTensorIso k Λ).hom =
      sectionsTensorNatTrans (Scheme.smallEtaleTopology (Spec (.of k))) Λ
        (op (globalEtale (Spec (.of k)))) := rfl

variable [∀ U : (Spec (.of k)).Etale,
  HasWeakSheafify ((Scheme.smallEtaleTopology (Spec (.of k))).over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (ModuleCat.{u} Λ)]
variable [((sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
  (op (globalEtale (Spec (.of k))))).Additive]
variable [CategoryTheory.Functor.HasRightDerivedFunctor
  (CategoryTheory.Functor.RightDerived.Cochain.toDerived
    ((sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
      (op (globalEtale (Spec (.of k))))))
  (HomologicalComplex.quasiIso
    (Sheaf (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]

include hSep in
/-- Exactness of sections over a separably closed point makes the actual
right-derived comparison unit invertible on every, possibly unbounded, complex. -/
theorem specDerivedGammaUnit_isIso :
    IsIso (CategoryTheory.Functor.RightDerived.Cochain.unit
      ((sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
        (op (globalEtale (Spec (.of k)))))) := by
  sorry

/-- Comparison of degreewise sections with RΓ on the point, normalized by the
existing right-derived unit, rather than selected from an existence statement. -/
def specDerivedGammaUnitIso :
    CategoryTheory.Functor.RightDerived.Cochain.toDerived
      ((sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
        (op (globalEtale (Spec (.of k))))) ≅
      DerivedCategory.Q ⋙ etaleDerivedGamma (Spec (.of k)) Λ := by
  letI := specDerivedGammaUnit_isIso k Λ
  exact asIso (CategoryTheory.Functor.RightDerived.Cochain.unit _)

/-- Normalization on complexes is exactly the existing RΓ comparison unit. -/
@[simp]
theorem specDerivedGammaUnitIso_hom :
    (specDerivedGammaUnitIso k Λ).hom =
      CategoryTheory.Functor.RightDerived.Cochain.unit
        ((sheafSections (Scheme.smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ)).obj
          (op (globalEtale (Spec (.of k))))) := rfl

end SeparablyClosedPoint


end AlgebraicGeometry.Scheme.Etale.KunnethComparison
