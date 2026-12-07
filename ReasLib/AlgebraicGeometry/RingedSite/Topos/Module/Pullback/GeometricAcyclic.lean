module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Pullback.Complex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.RelativeKFlat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Colimit compatibility of the actual geometric inverse image

The coefficient-varying module adjunction supplies colimit preservation for the
specified `moduleInverseImage`, without choosing a presentation of the topos morphism.
The comparison maps below are `colimit.post`, with their stage-inclusion formulas.
They apply to arbitrary diagrams of modules and to unbounded cochain complexes,
in particular to the sequential diagrams used in cell replacement.

These comparisons and exactness are prerequisites for geometric relative K-flat
preservation. They do not by themselves prove that preservation: a target right-module
test complex need not be the inverse image of a source test complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₀ v₀ u₁ v₁ w uI vI

namespace CategoryTheory.MorphismOfTopoiIn.GeometricInverseImage

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
variable [J₀.HasSheafCompose (forget RingCat.{w})]
variable [J₁.HasSheafCompose (forget RingCat.{w})]
variable (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, w} J₀ J₁)
variable (R : Sheaf J₀ RingCat.{w})

/-- Colimits are preserved by the actual module inverse image via its canonical adjunction.
No flatness or commutativity assumption on the coefficient ring is used. -/
theorem preservesColimits : PreservesColimitsOfSize.{vI, uI} (f.moduleInverseImage R) :=
  (f.moduleAdjunction R).leftAdjoint_preservesColimits

section Colimits

variable {I : Type uI} [Category.{vI} I]
variable (F : I ⥤ SheafOfModules.{w} R) [HasColimit F]

local instance : PreservesColimitsOfSize.{vI, uI} (f.moduleInverseImage R) :=
  preservesColimits f R

/-- The canonical map from the colimit of inverse images to the inverse image of the colimit.
Its data are the universal colimit map, rather than a selected isomorphism. -/
def colimitComparison :
    colimit (F ⋙ f.moduleInverseImage R) ⟶ (f.moduleInverseImage R).obj (colimit F) :=
  colimit.post F (f.moduleInverseImage R)

/-- The comparison is fixed by the inverse images of the original stage inclusions. -/
@[reassoc (attr := simp)]
theorem ι_colimitComparison (i : I) :
    colimit.ι (F ⋙ f.moduleInverseImage R) i ≫ colimitComparison f R F =
      (f.moduleInverseImage R).map (colimit.ι F i) :=
  colimit.ι_post F (f.moduleInverseImage R) i

/-- Invertibility is proved from the existing adjunction, not assumed as extra data. -/
theorem colimitComparison_isIso : IsIso (colimitComparison f R F) := by
  dsimp [colimitComparison]
  infer_instance

end Colimits

local instance : (f.moduleInverseImage R).Additive := f.moduleInverseImage_additive R

/-- The actual geometric inverse image, applied degreewise to unbounded complexes. -/
def complex :
    CochainComplex (SheafOfModules.{w} R) ℤ ⥤
      CochainComplex (SheafOfModules.{w} (f.ringInverseImage.obj R)) ℤ :=
  (f.moduleInverseImage R).mapHomologicalComplex (ComplexShape.up ℤ)

@[simp]
theorem complex_obj_X (K : CochainComplex (SheafOfModules.{w} R) ℤ) (n : ℤ) :
    ((complex f R).obj K).X n = (f.moduleInverseImage R).obj (K.X n) := rfl

@[simp]
theorem complex_map_f {K L : CochainComplex (SheafOfModules.{w} R) ℤ}
    (a : K ⟶ L) (n : ℤ) :
    ((complex f R).map a).f n = (f.moduleInverseImage R).map (a.f n) := rfl

local instance : PreservesColimitsOfSize.{vI, uI} (f.moduleInverseImage R) :=
  preservesColimits f R

/-- Degreewise geometric inverse image preserves diagrams of unbounded complexes.
In particular it preserves the sequential cell colimits, with no boundedness condition. -/
theorem complex_preservesColimitsOfShape {I : Type uI} [Category.{vI} I]
    [HasColimitsOfShape I (SheafOfModules.{w} R)] :
    PreservesColimitsOfShape I (complex f R) := by
  dsimp [complex]
  infer_instance

section ComplexColimits

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (SheafOfModules.{w} R)]
variable (F : I ⥤ CochainComplex (SheafOfModules.{w} R) ℤ)

local instance : PreservesColimitsOfShape I (complex f R) :=
  complex_preservesColimitsOfShape f R

/-- The comparison for the actual complex functor is again the specified `colimit.post`. -/
def complexColimitComparison :
    colimit (F ⋙ complex f R) ⟶ (complex f R).obj (colimit F) :=
  colimit.post F (complex f R)

@[reassoc (attr := simp)]
theorem ι_complexColimitComparison (i : I) :
    colimit.ι (F ⋙ complex f R) i ≫ complexColimitComparison f R F =
      (complex f R).map (colimit.ι F i) :=
  colimit.ι_post F (complex f R) i

/-- On each degree, the colimit comparison uses the image of the given stage inclusion. -/
@[reassoc (attr := simp)]
theorem ι_complexColimitComparison_f (i : I) (n : ℤ) :
    (colimit.ι (F ⋙ complex f R) i).f n ≫ (complexColimitComparison f R F).f n =
      (f.moduleInverseImage R).map ((colimit.ι F i).f n) :=
  congrArg (fun a => a.f n) (ι_complexColimitComparison f R F i)

theorem complexColimitComparison_isIso : IsIso (complexColimitComparison f R F) := by
  dsimp [complexColimitComparison]
  infer_instance

end ComplexColimits

section Model

variable [HasSheafify J₀ AddCommGrpCat.{w}]
variable [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance : PreservesColimitsOfShape ℕ (complex f R) :=
  complex_preservesColimitsOfShape f R

/-- The pulled-back displayed model is the colimit of the pulled-back displayed stages.
Both the tower and its comparison with the original model are the existing cell data. -/
def modelColimitComparison (K : CochainComplex (SheafOfModules.{w} R) ℤ) :
    colimit (SheafOfModules.CellReplacement.stageDiagram K ⋙ complex f R) ⟶
      (complex f R).obj (SheafOfModules.CellReplacement.model K) :=
  complexColimitComparison f R (SheafOfModules.CellReplacement.stageDiagram K) ≫
    (complex f R).map (SheafOfModules.CellReplacement.modelColimitIso K).inv

/-- The model comparison retains each given stage inclusion. -/
@[reassoc (attr := simp)]
theorem ι_modelColimitComparison (K : CochainComplex (SheafOfModules.{w} R) ℤ) (s : ℕ) :
    colimit.ι (SheafOfModules.CellReplacement.stageDiagram K ⋙ complex f R) s ≫
        modelColimitComparison f R K =
      (complex f R).map (colimit.ι (SheafOfModules.CellReplacement.stageDiagram K) s ≫
        (SheafOfModules.CellReplacement.modelColimitIso K).inv) := by
  simp only [modelColimitComparison, ← Category.assoc, ι_complexColimitComparison,
    Functor.map_comp]
  rfl

theorem modelColimitComparison_isIso (K : CochainComplex (SheafOfModules.{w} R) ℤ) :
    IsIso (modelColimitComparison f R K) := by
  letI := complexColimitComparison_isIso f R (SheafOfModules.CellReplacement.stageDiagram K)
  dsimp [modelColimitComparison]
  infer_instance

end Model

/-- Exact geometric inverse image carries an acyclic kernel complex to an acyclic complex. -/
theorem map_acyclic (K : CochainComplex (SheafOfModules.{w} R) ℤ) (hK : K.Acyclic) :
    ((complex f R).obj K).Acyclic := by
  letI := f.moduleInverseImage_preservesFiniteLimits R
  intro n
  exact (hK n).map (f.moduleInverseImage R)

section Exact

variable [HasSheafify J₀ AddCommGrpCat.{w}]
variable [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify J₁ AddCommGrpCat.{w}]
variable [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Exact geometric inverse image preserves quasi-isomorphisms of arbitrary complexes.
This statement does not assert preservation of relative K-flatness. -/
theorem map_quasiIso {K L : CochainComplex (SheafOfModules.{w} R) ℤ}
    (a : K ⟶ L) (ha : QuasiIso a) : QuasiIso ((complex f R).map a) := by
  letI := f.moduleInverseImage_preservesFiniteLimits R
  letI : QuasiIso a := ha
  exact HomologicalComplex.quasiIso_map_of_preservesHomology a (f.moduleInverseImage R)

end Exact

end CategoryTheory.MorphismOfTopoiIn.GeometricInverseImage
