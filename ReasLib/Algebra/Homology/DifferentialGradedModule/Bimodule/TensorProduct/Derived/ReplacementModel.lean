module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.SmallReplacement
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Naturality

/-! # Small-universe explicit replacement tensor model

This leaf does not change the existing derived tensor entry points. Objects and forward
maps are tensors of the small public replacement; localization supplies only the unique
inverses of those specified denominator images.
-/
@[expose] public section
noncomputable section
universe u v w x y
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory
namespace DifferentialGradedBimodule.Tensor.ReplacementModel
variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}
variable [∀ n : ℤ, Small.{v} (A.X n)]

abbrev strictSource (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    K R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedModule.Derived.Category.{u, max v w} B :=
  (dgFunctor N).mapK ⋙ DifferentialGradedModule.Derived.Q B

def source (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    K R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedModule.Derived.Category.{u, max v w} B :=
  DifferentialGradedModule.PropertyP.SmallReplacement.homotopyReplacement A ⋙ strictSource N

/-- Invertibility of each specified denominator image; this supplies no resolving objects. -/
theorem source_inverts (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (DifferentialGradedModule.Homotopy.acyclic.{u, v} A).trW.IsInvertedBy
      (source.{u, v, w, x, y} N) := by
  intro X Y f hf
  haveI := DifferentialGradedModule.PropertyP.SmallReplacement.homotopyReplacement_inverts A f hf
  exact Functor.map_isIso (strictSource N) _

/-- Explicit construction-localization descent, retaining the source universe. -/
def functor (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    DifferentialGradedModule.Derived.Category.{u, v} A ⥤
      DifferentialGradedModule.Derived.Category.{u, max v w} B :=
  Localization.Construction.lift (source N) (source_inverts N)

theorem functor_fac (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    DifferentialGradedModule.Derived.Q A ⋙ functor N = source.{u, v, w, x, y} N :=
  Localization.Construction.fac _ _

/-- Tensor of the same small augmentation. -/
def comparison (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    source.{u, v, w, x, y} N ⟶ strictSource N :=
  Functor.whiskerRight
    (DifferentialGradedModule.PropertyP.SmallReplacement.homotopyAugmentation A)
    (strictSource N)

def counit (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    DifferentialGradedModule.Derived.Q A ⋙ functor N ⟶ strictSource.{u, v, w, x, y} N :=
  (eqToIso (functor_fac N)).hom ≫ comparison N

@[simp] theorem functor_obj (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (M : DifferentialGradedModule.{u, v} A) :
    (functor N).obj ((DifferentialGradedModule.Derived.fromModules A).obj M) =
      (strictSource.{u, v, w, x, y} N).obj ((DifferentialGradedModule.toK A).obj
        (DifferentialGradedModule.PropertyP.SmallReplacement.obj A M)) := rfl

@[simp] theorem functor_map (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y) :
    (functor N).map ((DifferentialGradedModule.Derived.Q A).map f) =
      (source N).map f := Functor.congr_hom (functor_fac N) f

@[simp] theorem counit_app (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (M : DifferentialGradedModule.{u, v} A) :
    (counit N).app ((DifferentialGradedModule.toK A).obj M) =
      (strictSource.{u, v, w, x, y} N).map ((DifferentialGradedModule.toK A).map
        (DifferentialGradedModule.PropertyP.SmallReplacement.π A M)) := by
  change (𝟙 _) ≫ _ = _
  exact Category.id_comp _

/-- Coefficient maps act on the same resolving module. -/
def sourceMap {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    source.{u, v, w, x, y} N ⟶ source N' :=
  Functor.whiskerLeft
    (DifferentialGradedModule.PropertyP.SmallReplacement.homotopyReplacement A)
    (Functor.whiskerRight (sourceK.{u, v, w, x, y} f)
      (DifferentialGradedModule.Derived.Q.{u, max v w, y} B))

def coefficientMap {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    functor.{u, v, w, x, y} N ⟶ functor N' :=
  Localization.Construction.natTransExtension
    ((eqToIso (functor_fac N)).hom ≫ sourceMap f ≫ (eqToIso (functor_fac N')).inv)

@[simp] theorem coefficientMap_app
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N')
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    (coefficientMap f).app ((DifferentialGradedModule.Derived.Q A).obj X) =
      (sourceMap f).app X := by
  dsimp only [coefficientMap, Localization.Construction.natTransExtension]
  rw [Localization.Construction.NatTransExtension.app_eq]
  change ((𝟙 _) ≫ (sourceMap f).app X) ≫ (𝟙 _) = _
  simp

/-- Naturality in coefficients uses exactly the same augmentation. -/
theorem comparison_naturality
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    sourceMap.{u, v, w, x, y} f ≫ comparison N' = comparison N ≫
      Functor.whiskerRight (sourceK.{u, v, w, x, y} f)
        (DifferentialGradedModule.Derived.Q B) := by
  ext X
  exact ((Functor.whiskerRight (sourceK.{u, v, w, x, y} f)
    (DifferentialGradedModule.Derived.Q B)).naturality
      ((DifferentialGradedModule.PropertyP.SmallReplacement.homotopyAugmentation A).app X)).symm

/-- Shift comparison before descent, built from the specified small replacement comparison. -/
def sourceShiftIso (N : DifferentialGradedBimodule.{u, w, x, y} A B) (n : ℤ) :
    shiftFunctor (K R (DifferentialGradedModule.{u, v} A)) n ⋙ source N ≅
      source N ⋙ shiftFunctor _ n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DifferentialGradedModule.PropertyP.SmallReplacement.shiftIso A n) (strictSource N) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (DifferentialGradedModule.PropertyP.SmallReplacement.homotopyReplacement A)
      ((strictSource N).commShiftIso n) ≪≫
    (Functor.associator _ _ _).symm

/-- Shift comparison descended through the explicit localization and its specified shift iso. -/
def shiftMap (N : DifferentialGradedBimodule.{u, w, x, y} A B) (n : ℤ) :
    shiftFunctor (DifferentialGradedModule.Derived.Category.{u, v} A) n ⋙ functor N ⟶
      functor N ⋙ shiftFunctor _ n :=
  Localization.Construction.natTransExtension
    ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((DifferentialGradedModule.Derived.Q A).commShiftIso n).inv
        (functor N) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (shiftFunctor _ n) (eqToIso (functor_fac N)).hom ≫
      (sourceShiftIso N n).hom ≫
      Functor.whiskerRight (eqToIso (functor_fac N)).inv (shiftFunctor _ n) ≫
      (Functor.associator _ _ _).hom)

set_option backward.isDefEq.respectTransparency false in
theorem shiftMap_isIso (N : DifferentialGradedBimodule.{u, w, x, y} A B) (n : ℤ) :
    IsIso (shiftMap.{u, v, w, x, y} N n) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro X
  dsimp only [shiftMap, Localization.Construction.natTransExtension,
    Localization.Construction.NatTransExtension.app]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  repeat' apply IsIso.comp_isIso'
  all_goals first | exact IsIso.id _ | infer_instance

def shiftIso (N : DifferentialGradedBimodule.{u, w, x, y} A B) (n : ℤ) :
    shiftFunctor (DifferentialGradedModule.Derived.Category.{u, v} A) n ⋙ functor N ≅
      functor N ⋙ shiftFunctor _ n :=
  @asIso _ _ _ _ (shiftMap N n) (shiftMap_isIso N n)

theorem shiftIso_zero (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    shiftIso.{u, v, w, x, y} N 0 = Functor.CommShift.isoZero (functor N) ℤ := by
  sorry

theorem shiftIso_add (N : DifferentialGradedBimodule.{u, w, x, y} A B) (a b : ℤ) :
    shiftIso.{u, v, w, x, y} N (a + b) =
      Functor.CommShift.isoAdd (shiftIso N a) (shiftIso N b) := by
  sorry

/-- An explicit shift structure for the model, available to the later integration step. -/
def commShift (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (functor.{u, v, w, x, y} N).CommShift ℤ where
  commShiftIso := shiftIso N
  commShiftIso_zero := shiftIso_zero N
  commShiftIso_add := shiftIso_add N

/-- Universal property of the supplied model and its augmentation; no data is obtained here. -/
theorem isLeftDerived (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (functor.{u, v, w, x, y} N).IsLeftDerivedFunctor (counit N)
      (DifferentialGradedModule.quasiIso.{u, v, x} A) := by
  sorry

end DifferentialGradedBimodule.Tensor.ReplacementModel
