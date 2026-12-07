module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of Scalars for Left Differential Graded Modules

Restriction of scalars for left differential graded modules is obtained canonically by changing
handedness, restricting the resulting right module along the opposite DGA homomorphism, and
changing handedness back.  This avoids a second implementation of the action and its Koszul signs.

The file also names the derived category of left DG modules and the canonical functor into it.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory

namespace CochainDGAlgebra.Hom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R} {E : CochainDGAlgebra.{u, w} R}
  {F : CochainDGAlgebra.{u, x} R}

/-- Restriction of scalars of a left differential graded `E`-module along `φ : Hom A E`,
constructed through right modules over opposite DGAs. -/
def restrictLeftModule (φ : Hom A E) (M : LeftDifferentialGradedModule.{u, y} E) :
    LeftDifferentialGradedModule.{u, y} A :=
  LeftDifferentialGradedModule.unop (φ.opposite.restrictModule M.op)

/-- Left restriction of scalars preserves every underlying graded `R`-module. -/
@[simp]
theorem restrictLeftModule_X (φ : Hom A E)
    (M : LeftDifferentialGradedModule.{u, y} E) (n : ℤ) :
    (φ.restrictLeftModule M).X n = M.X n := by
  rfl

/-- Left restriction of scalars preserves the differential in every degree. -/
@[simp]
theorem restrictLeftModule_d (φ : Hom A E)
    (M : LeftDifferentialGradedModule.{u, y} E) (n : ℤ) :
    (φ.restrictLeftModule M).d n = M.d n := by
  rfl

/-- The restricted left action is obtained by applying `φ` to the algebra input. -/
@[simp]
theorem restrictLeftModule_smul (φ : Hom A E)
    (M : LeftDifferentialGradedModule.{u, y} E)
    (i p : ℤ) (a : A.X i) (x : M.X p) :
    (φ.restrictLeftModule M).smul i p a x = M.smul i p (φ i a) x := by
  exact (LeftDifferentialGradedModule.unitHom_comm_smul M i p (φ i a) x).symm

/-- Restriction of scalars on morphisms of left differential graded modules, obtained by
changing handedness on the original morphism before and after right restriction. -/
def restrictLeftHom (φ : Hom A E)
    {M N : LeftDifferentialGradedModule.{u, y} E} (f : M ⟶ N) :
    φ.restrictLeftModule M ⟶ φ.restrictLeftModule N :=
  LeftDifferentialGradedModule.Hom.unop
    (φ.opposite.restrictHom (LeftDifferentialGradedModule.Hom.op f))

/-- Restricting a left DG-module morphism preserves every degreewise linear map. -/
@[simp]
theorem restrictLeftHom_hom (φ : Hom A E)
    {M N : LeftDifferentialGradedModule.{u, y} E} (f : M ⟶ N) (n : ℤ) :
    (φ.restrictLeftHom f).hom n = f.hom n := by
  rfl

/-- Restricting a left DG-module morphism preserves its values on homogeneous elements. -/
@[simp]
theorem restrictLeftHom_apply (φ : Hom A E)
    {M N : LeftDifferentialGradedModule.{u, y} E} (f : M ⟶ N)
    (n : ℤ) (x : M.X n) :
    (φ.restrictLeftHom f).hom n x = f.hom n x := by
  rfl

/-- The ordinary restriction-of-scalars functor on left differential graded modules. -/
@[stacks 0GZ7 "restriction of scalars for left differential graded modules"]
def restrictLeftFunctor (φ : Hom A E) :
    LeftDifferentialGradedModule.{u, y} E ⥤
      LeftDifferentialGradedModule.{u, y} A :=
  LeftDifferentialGradedModule.opFunctor E ⋙
    φ.opposite.restrictFunctor ⋙ LeftDifferentialGradedModule.unopFunctor A

/-- The left restriction functor acts on objects by `restrictLeftModule`. -/
@[simp]
theorem restrictLeftFunctor_obj (φ : Hom A E)
    (M : LeftDifferentialGradedModule.{u, y} E) :
    φ.restrictLeftFunctor.obj M = φ.restrictLeftModule M := by
  rfl

/-- The left restriction functor acts on morphisms by `restrictLeftHom`. -/
@[simp]
theorem restrictLeftFunctor_map (φ : Hom A E)
    {M N : LeftDifferentialGradedModule.{u, y} E} (f : M ⟶ N) :
    φ.restrictLeftFunctor.map f = φ.restrictLeftHom f := by
  rfl

/-- The degreewise map of the left restriction functor is the original map. -/
@[simp]
theorem restrictLeftFunctor_map_hom (φ : Hom A E)
    {M N : LeftDifferentialGradedModule.{u, y} E} (f : M ⟶ N) (n : ℤ) :
    (φ.restrictLeftFunctor.map f).hom n = f.hom n := by
  rfl

/-- The left restriction functor preserves values on homogeneous elements. -/
@[simp]
theorem restrictLeftFunctor_map_apply (φ : Hom A E)
    {M N : LeftDifferentialGradedModule.{u, y} E} (f : M ⟶ N)
    (n : ℤ) (x : M.X n) :
    (φ.restrictLeftFunctor.map f).hom n x = f.hom n x := by
  rfl

/-- Restricting a left DG-module morphism preserves identity morphisms. -/
theorem restrictLeftHom_id (φ : Hom A E)
    (M : LeftDifferentialGradedModule.{u, y} E) :
    φ.restrictLeftHom (𝟙 M) = 𝟙 (φ.restrictLeftModule M) := by
  rfl

/-- Restricting left DG-module morphisms preserves composition. -/
theorem restrictLeftHom_comp (φ : Hom A E)
    {L M N : LeftDifferentialGradedModule.{u, y} E}
    (f : L ⟶ M) (g : M ⟶ N) :
    φ.restrictLeftHom (f ≫ g) = φ.restrictLeftHom f ≫ φ.restrictLeftHom g := by
  rfl

/-- Restricting along the identity DGA homomorphism leaves a left DG module unchanged. -/
theorem restrictLeftModule_id (A : CochainDGAlgebra.{u, v} R)
    (M : LeftDifferentialGradedModule.{u, y} A) :
    restrictLeftModule (Hom.id A) M = M := by
  have hsmul : (restrictLeftModule (Hom.id A) M).smul = M.smul := by
    funext i p
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    exact restrictLeftModule_smul (Hom.id A) M i p a x
  cases M
  dsimp only [restrictLeftModule, LeftDifferentialGradedModule.unop,
    restrictModule, LeftDifferentialGradedModule.op] at hsmul ⊢
  congr 1

/-- Left restriction along a composite DGA homomorphism is iterated restriction of scalars. -/
theorem restrictLeftModule_comp (ψ : Hom E F) (φ : Hom A E)
    (M : LeftDifferentialGradedModule.{u, y} F) :
    (Hom.comp ψ φ).restrictLeftModule M =
      φ.restrictLeftModule (ψ.restrictLeftModule M) := by
  have hsmul : ((Hom.comp ψ φ).restrictLeftModule M).smul =
      (φ.restrictLeftModule (ψ.restrictLeftModule M)).smul := by
    funext i p
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    exact (restrictLeftModule_smul (Hom.comp ψ φ) M i p a x).trans
      ((restrictLeftModule_smul φ (ψ.restrictLeftModule M) i p a x).trans
        (restrictLeftModule_smul ψ M i p (φ i a) x)).symm
  dsimp only [restrictLeftModule, LeftDifferentialGradedModule.unop,
    restrictModule, LeftDifferentialGradedModule.op] at hsmul ⊢
  congr 1

/-- Equality transport of left DG modules acts by equality transport in each degree. -/
private theorem restrictLeft_eqToHom_hom
    {M N : LeftDifferentialGradedModule.{u, y} A} (h : M = N) (n : ℤ) :
    (eqToHom h).hom n =
      (eqToHom (congrArg (fun P : LeftDifferentialGradedModule.{u, y} A ↦ P.X n) h)).hom := by
  cases h
  rfl

/-- The left restriction functor along an identity DGA homomorphism is the identity functor. -/
theorem restrictLeftFunctor_id (A : CochainDGAlgebra.{u, v} R) :
    restrictLeftFunctor (Hom.id A) = 𝟭 (LeftDifferentialGradedModule.{u, y} A) := by
  refine CategoryTheory.Functor.ext (fun M ↦ restrictLeftModule_id A M) ?_
  intro M N f
  apply LeftDifferentialGradedModule.hom_ext
  intro n x
  change f.hom n x =
    (eqToHom (restrictLeftModule_id A N).symm).hom n
      (f.hom n ((eqToHom (restrictLeftModule_id A M)).hom n x))
  simp only [restrictLeft_eqToHom_hom]
  rfl

/-- Left restriction functors compose in the contravariant order of DGA homomorphisms. -/
theorem restrictLeftFunctor_comp (ψ : Hom E F) (φ : Hom A E) :
    (Hom.comp ψ φ).restrictLeftFunctor =
      ψ.restrictLeftFunctor ⋙ φ.restrictLeftFunctor := by
  refine CategoryTheory.Functor.ext (fun M ↦ restrictLeftModule_comp ψ φ M) ?_
  intro M N f
  apply LeftDifferentialGradedModule.hom_ext
  intro n x
  change f.hom n x =
    (eqToHom (restrictLeftModule_comp ψ φ N).symm).hom n
      (f.hom n ((eqToHom (restrictLeftModule_comp ψ φ M)).hom n x))
  simp only [restrictLeft_eqToHom_hom]
  rfl

end CochainDGAlgebra.Hom

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]

namespace Derived

/-- The derived category of left differential graded `A`-modules, modeled canonically as the
derived category of right differential graded `A.opposite`-modules. -/
abbrev Category (A : CochainDGAlgebra.{u, v} R) :=
  DifferentialGradedModule.Derived.Category.{u, y} A.opposite

end Derived

/-- The canonical functor from left differential graded modules to their derived category. -/
@[stacks 0GZ7 "canonical functor from left DG modules to their derived category"]
noncomputable def toDerived (A : CochainDGAlgebra.{u, v} R) :
    LeftDifferentialGradedModule.{u, y} A ⥤ Derived.Category A :=
  opFunctor A ⋙ DifferentialGradedModule.Derived.fromModules A.opposite

/-- A left DG module is represented in its derived category by its opposite right module. -/
@[simp]
theorem toDerived_obj (A : CochainDGAlgebra.{u, v} R)
    (M : LeftDifferentialGradedModule.{u, y} A) :
    (toDerived A).obj M =
      (DifferentialGradedModule.Derived.fromModules A.opposite).obj M.op := by
  rfl

/-- The canonical left-module-to-derived functor maps a morphism through its opposite right
module morphism. -/
@[simp]
theorem toDerived_map (A : CochainDGAlgebra.{u, v} R)
    {M N : LeftDifferentialGradedModule.{u, y} A} (f : M ⟶ N) :
    (toDerived A).map f =
      (DifferentialGradedModule.Derived.fromModules A.opposite).map
        (LeftDifferentialGradedModule.Hom.op f) := by
  rfl

end LeftDifferentialGradedModule
