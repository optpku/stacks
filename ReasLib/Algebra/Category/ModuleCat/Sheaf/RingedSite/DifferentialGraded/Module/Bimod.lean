module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Colimit
public import ReasLib.CategoryTheory.Monoidal.Bimod.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded modules as bimodule objects

Right differential graded modules over a differential graded algebra are canonically bimodule
objects between the tensor-unit monoid and the algebra.  Left modules use the opposite orientation.
This realizes relative tensor products as Mathlib's coequalizer-based balanced tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

namespace DifferentialGradedModule

/-- Assemble the homogeneous right action of a differential graded module into a morphism of
cochain complexes. -/
noncomputable def actionHom {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) :
    HomologicalComplex.tensorObj M.toComplex 𝒢.toComplex ⟶ M.toComplex where
  f n := CategoryTheory.GradedObject.Monoidal.actionHom
    M.toComplex.X 𝒢.toComplex.X M.smul n
  comm' := sorry

/-- Extracting a homogeneous component of the assembled DG action recovers the original action
map. -/
@[simp]
theorem actionHom_component {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) (n m : ℤ) :
    HomologicalComplex.Monoidal.tensorHomComponent (actionHom M) n m =
      M.smul n m := by
  change CategoryTheory.GradedObject.Monoidal.ιTensorObj M.toComplex.X 𝒢.toComplex.X
      n m (n + m) rfl ≫
    CategoryTheory.GradedObject.Monoidal.tensorObjDesc
      (fun i j h ↦ M.smul i j ≫ eqToHom (congrArg M.toComplex.X h)) = _
  simp only [CategoryTheory.GradedObject.Monoidal.ι_tensorObjDesc,
    eqToHom_refl, Category.comp_id]

/-- A right differential graded module as a bimodule object from the tensor-unit monoid to its
differential graded algebra. -/
@[stacks 0FSA "right differential graded module as a bimodule object"]
noncomputable def toBimod {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) :
    CategoryTheory.Bimod.RightModule 𝒢.toMon where
  X := M.toComplex
  actLeft := (λ_ M.toComplex).hom
  actRight := actionHom M
  one_actLeft := by dsimp [Mon.trivial]; simp
  left_assoc := by dsimp [Mon.trivial]; simp
  actRight_one := by
    apply (cancel_epi (ρ_ M.toComplex).inv).1
    rw [Iso.inv_hom_id]
    apply HomologicalComplex.Hom.ext
    funext n
    change (HomologicalComplex.rightUnitor' M.toComplex).inv n ≫
        (CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 _)
          (DifferentialGradedAlgebra.oneHom 𝒢).f n ≫
          (actionHom M).f n) = 𝟙 _
    rw [HomologicalComplex.rightUnitor'_inv]
    change (ρ_ (M.toComplex.X n)).inv ≫
        (M.toComplex.X n ◁ (HomologicalComplex.singleObjXSelf (up ℤ) 0
          (𝟙_ (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := 𝒪)))).inv) ≫
          CategoryTheory.GradedObject.Monoidal.ιTensorObj M.toComplex.X
            (HomologicalComplex.tensorUnit
              (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := 𝒪)) (up ℤ)).X
            n 0 n (add_zero n) ≫
          CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 M.toComplex.X)
            (DifferentialGradedAlgebra.oneHom 𝒢).f n ≫
          CategoryTheory.GradedObject.Monoidal.tensorObjDesc
            (fun i j h ↦ M.smul i j ≫ eqToHom (congrArg M.toComplex.X h)) = 𝟙 _
    simp only [CategoryTheory.GradedObject.Monoidal.ι_tensorHom_assoc,
      CategoryTheory.GradedObject.Monoidal.ι_tensorObjDesc]
    change (ρ_ (M.toComplex.X n)).inv ≫
        (M.toComplex.X n ◁ (HomologicalComplex.singleObjXSelf (up ℤ) 0
          (𝟙_ (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := 𝒪)))).inv) ≫
          (𝟙 (M.toComplex.X n) ⊗ₘ (DifferentialGradedAlgebra.oneHom 𝒢).f 0) ≫
            M.smul n 0 ≫ eqToHom (congrArg M.toComplex.X (add_zero n)) = 𝟙 _
    rw [id_tensorHom, ← whiskerLeft_comp_assoc]
    change (ρ_ (M.toComplex.X n)).inv ≫
        (M.toComplex.X n ◁ HomologicalComplex.Monoidal.unitHomComponent
          (DifferentialGradedAlgebra.oneHom 𝒢)) ≫ M.smul n 0 ≫
          eqToHom (congrArg M.toComplex.X (add_zero n)) = 𝟙 _
    rw [DifferentialGradedAlgebra.oneHom_component 𝒢, ← M.one_smul n, Iso.inv_hom_id]
  right_assoc := sorry
  middle_assoc := by
    change (λ_ M.toComplex).hom ▷ 𝒢.toComplex ≫ actionHom M =
      (α_ (𝟙_ _) M.toComplex 𝒢.toComplex).hom ≫
        (𝟙_ _) ◁ actionHom M ≫ (λ_ M.toComplex).hom
    rw [leftUnitor_whiskerRight_assoc, leftUnitor_naturality]

/-- A differential graded module map as a morphism of the associated bimodule objects. -/
noncomputable def toBimodMap {𝒢 : DGA(𝒪)} {M N : Mod(𝒢, d)} (f : M ⟶ N) :
    toBimod M ⟶ toBimod N where
  hom := f.toCochainMap
  left_act_hom := sorry
  right_act_hom := sorry

/-- The canonical functor from right differential graded modules to bimodule objects. -/
@[stacks 0FSA "right differential graded module bimodule functor"]
noncomputable def toBimodFunctor (𝒢 : DGA(𝒪)) :
    Mod(𝒢, d) ⥤ CategoryTheory.Bimod.RightModule 𝒢.toMon where
  obj := toBimod
  map := toBimodMap
  map_id := by intros; exact Bimod.hom_ext _ _ rfl
  map_comp := by intros; exact Bimod.hom_ext _ _ rfl

/-- The underlying cochain complex of the bimodule associated to `M` is `M.toComplex`. -/
@[simp]
theorem toBimod_X {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) :
    (toBimod M).X = M.toComplex := rfl

/-- The right action of the bimodule associated to `M` is its assembled DG action. -/
@[simp]
theorem toBimod_actRight {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) :
    (toBimod M).actRight = actionHom M := rfl

/-- The bimodule bridge sends a DG-module map to its underlying cochain map. -/
@[simp]
theorem toBimodMap_hom {𝒢 : DGA(𝒪)} {M N : Mod(𝒢, d)} (f : M ⟶ N) :
    (toBimodMap f).hom = f.toCochainMap := rfl

end DifferentialGradedModule

namespace DifferentialGradedAlgebra

/-- The category of left differential graded modules over `𝒢`, realized as bimodule objects
from `𝒢` to the tensor-unit monoid. -/
@[stacks 0FSA "left differential graded module category"]
abbrev LeftModule (𝒢 : DGA(𝒪)) :=
  CategoryTheory.Bimod.LeftModule 𝒢.toMon

/-- Scoped notation for left differential graded modules. -/
scoped[SheafOfModules.RingedSite.LeftDifferentialGradedModule] notation:max
    "LMod(" 𝒢:arg ", " "d" ")" =>
  _root_.SheafOfModules.RingedSite.DifferentialGradedAlgebra.LeftModule 𝒢

end DifferentialGradedAlgebra

open scoped SheafOfModules.RingedSite.LeftDifferentialGradedModule

namespace DifferentialGradedModule

/-- Tensoring a fixed right DG `𝒢`-module with left DG `𝒢`-modules, using Mathlib's
balanced tensor product of bimodule objects. -/
@[stacks 0FSA "relative differential graded tensor functor"]
noncomputable def tensorFunctor {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) :
    LMod(𝒢, d) ⥤
      CochainComplex (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := 𝒪)) ℤ :=
  CategoryTheory.Bimod.tensorFunctor (toBimod M)

/-- The relative tensor product of a right and a left differential graded `𝒢`-module. -/
@[stacks 0FSA "relative differential graded tensor product"]
noncomputable abbrev tensor {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) (N : LMod(𝒢, d)) :
    CochainComplex (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := 𝒪)) ℤ :=
  (tensorFunctor M).obj N

/-- The relative tensor product is the underlying coequalizer-based balanced tensor product. -/
@[simp]
theorem tensor_eq {𝒢 : DGA(𝒪)} (M : Mod(𝒢, d)) (N : LMod(𝒢, d)) :
    tensor M N = ((toBimod M).tensorBimod N).X := by
  exact CategoryTheory.Bimod.tensor_eq (toBimod M) N

end DifferentialGradedModule

end

end SheafOfModules.RingedSite

end
