module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.Linear
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.UniverseLift.Homotopy.Replacement
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.StandardDerived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.DGDerived
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.ReplacementModel
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Tensoring by a Differential Graded Bimodule

This file derives the concrete relative-tensor DG functor using the specified cellular
replacement and explicit path localization. Under degreewise `Small.{v}` of the left DGA,
the public functor has source carrier `v` and target carrier `max v w`.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

/-- Tensoring by `N`, followed by the canonical localization of right DG `B`-modules.  This is
the homotopy-level source whose total left derived functor is `derivedFunctor.{u, v, w, x, y} N`. -/
@[stacks 09LS "homotopy-level source of derived tensor"]
abbrev derivedSourceFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    K R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedModule.Derived.Category.{u, max v w} B :=
  (dgFunctor N).mapK ⋙ DifferentialGradedModule.Derived.Q B

/-- Tensor the specified public replacement, in the common carrier universe.  This is a
homotopy-level model, with no chosen resolving object and no smallness assumption on `A`.
Its target includes the algebra universe because the public cells are regular `A`-cells. -/
def replacementSourceFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    K R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedModule.Derived.Category.{u, max x v w} B :=
  DifferentialGradedModule.PropertyP.UniverseLift.homotopyReplacement A ⋙
    derivedSourceFunctor.{u, max x v, w, x, y} N

/-- The strict source after raising the module carrier to the same common universe. -/
def liftedSourceFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    K R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedModule.Derived.Category.{u, max x v w} B :=
  (DifferentialGradedModule.uliftDgFunctor.{u, v, x, max x v} A).mapK ⋙
    derivedSourceFunctor.{u, max x v, w, x, y} N

/-- The actual augmentation, followed by tensor and localization.  This comparison uses
exactly the replacement in `replacementSourceFunctor`, including on morphisms. -/
def replacementComparison (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    replacementSourceFunctor.{u, v, w, x, y} N ⟶ liftedSourceFunctor N :=
  Functor.whiskerRight
    (DifferentialGradedModule.PropertyP.UniverseLift.homotopyAugmentation A)
    (derivedSourceFunctor.{u, max x v, w, x, y} N)

/-- Object computation exposes the public telescope quotient itself. -/
@[simp] theorem replacementSourceFunctor_obj
    (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (M : DifferentialGradedModule.{u, v} A) :
    (replacementSourceFunctor N).obj ((DifferentialGradedModule.toK A).obj M) =
      (derivedSourceFunctor.{u, max x v, w, x, y} N).obj
        ((DifferentialGradedModule.toK A).obj
          (DifferentialGradedModule.PropertyP.UniverseLift.obj A M)) := rfl

/-- The comparison is tensor of the public augmentation, rather than a separately selected
replacement comparison. -/
@[simp] theorem replacementComparison_app
    (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (M : DifferentialGradedModule.{u, v} A) :
    (replacementComparison N).app ((DifferentialGradedModule.toK A).obj M) =
      (derivedSourceFunctor.{u, max x v, w, x, y} N).map
        ((DifferentialGradedModule.toK A).map
          (DifferentialGradedModule.PropertyP.UniverseLift.π A M)) := rfl

/-- The specified replacement tensor maps invert quasi-isomorphisms.  This is a
property of the actual maps, not an existence statement selecting a resolving object. -/
theorem replacementSourceFunctor_inverts
    (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (DifferentialGradedModule.Homotopy.acyclic.{u, v} A).trW.IsInvertedBy
      (replacementSourceFunctor.{u, v, w, x, y} N) := by
  sorry

/-- Explicit localization descent of tensor of the public replacement.  Objects and forward
edges are the specified replacement tensors; reverse edges are the unique inverses of their
specified images. No total-derived-functor or resolving-object choice is used. -/
def replacementDerivedFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    DifferentialGradedModule.Derived.Category.{u, v} A ⥤
      DifferentialGradedModule.Derived.Category.{u, max x v w} B :=
  Localization.Construction.lift (replacementSourceFunctor N)
    (replacementSourceFunctor_inverts N)

/-- Restriction of the descended model is exactly tensor of the same replacement. -/
theorem replacementDerivedFunctor_fac
    (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    DifferentialGradedModule.Derived.Q A ⋙ replacementDerivedFunctor N =
      replacementSourceFunctor.{u, v, w, x, y} N :=
  Localization.Construction.fac _ _

/-- Object computation in independent universes retains the public telescope quotient. -/
@[simp] theorem replacementDerivedFunctor_obj
    (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (M : DifferentialGradedModule.{u, v} A) :
    (replacementDerivedFunctor N).obj
        ((DifferentialGradedModule.Derived.Q A).obj ((DifferentialGradedModule.toK A).obj M)) =
      (derivedSourceFunctor.{u, max x v, w, x, y} N).obj
        ((DifferentialGradedModule.toK A).obj
          (DifferentialGradedModule.PropertyP.UniverseLift.obj A M)) := rfl

/-- Forward maps descend the actual replacement map. -/
@[simp] theorem replacementDerivedFunctor_map
    (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y) :
    (replacementDerivedFunctor N).map ((DifferentialGradedModule.Derived.Q A).map f) =
      (replacementSourceFunctor N).map f := by
  exact Functor.congr_hom (replacementDerivedFunctor_fac N) f

/-- The descended model's comparison is the actual public augmentation followed by tensor.
The target is the strict source in the common carrier universe. -/
def replacementDerivedCounit (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    DifferentialGradedModule.Derived.Q A ⋙ replacementDerivedFunctor N ⟶
      liftedSourceFunctor.{u, v, w, x, y} N :=
  (eqToIso (replacementDerivedFunctor_fac N)).hom ≫ replacementComparison N

/-- The descended counit has exactly the public augmentation components. -/
@[simp] theorem replacementDerivedCounit_app
    (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    (replacementDerivedCounit N).app X = (replacementComparison N).app X := by
  change (𝟙 _) ≫ (replacementComparison N).app X = _
  exact Category.id_comp _

/-- In the common source universe, where replacement stays inside the source category,
the augmentation comparison satisfies the universal left-derived property for the
carrier-lifted strict source. No additional smallness assumption is required. -/
theorem replacementDerivedFunctor_isLeftDerived
    (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (replacementDerivedFunctor.{u, max x v, w, x, y} N).IsLeftDerivedFunctor
      (replacementDerivedCounit.{u, max x v, w, x, y} N)
      (DifferentialGradedModule.quasiIso.{u, max x v, x} A) := by
  sorry

/-- Tensoring by a fixed DG bimodule has a source-defined left-derived value at every object.

This compatibility predicate has an independent source-module universe, so callers without an
expected functor type should supply all universe arguments.  New APIs should normally state the
canonical predicate directly on `derivedSourceFunctor`, which carries that universe in its type.
-/
@[stacks 09LS "definedness predicate for derived tensor"]
abbrev HasDerivedFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B) : Prop :=
  Functor.LeftDerived.EverywhereDefined
    (derivedSourceFunctor.{u, v, w, x, y} N)
    (DifferentialGradedModule.quasiIso.{u, v, x} A)

/-- Property-(P) resolutions give existence in a specified module universe when the graded
pieces of the left DGA are small there. This compatibility predicate does not select the
actual common-universe model below. -/
@[stacks 09LS "property-P definedness of derived tensor"]
instance hasDerivedFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    HasDerivedFunctor.{u, v, w, x, y} N := by
  exact DifferentialGradedModule.PropertyP.DGDerived.everywhereLeftDerived_small _

/-- Derived tensor of the specified small replacement. -/
@[stacks 09LS "derived tensor functor", stacks 0FTG "derived tensor product"]
def derivedFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    DifferentialGradedModule.Derived.Category.{u, v} A ⥤
      DifferentialGradedModule.Derived.Category.{u, max v w} B :=
  ReplacementModel.functor.{u, v, w, x, y} N

/-- Tensor of the augmentation of the same small replacement. -/
def derivedCounit (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    DifferentialGradedModule.Derived.Q.{u, v, x} A ⋙ derivedFunctor.{u, v, w, x, y} N ⟶
      derivedSourceFunctor.{u, v, w, x, y} N :=
  ReplacementModel.counit.{u, v, w, x, y} N

@[simp] theorem derivedFunctor_obj (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)]
    (M : DifferentialGradedModule.{u, v} A) :
    (derivedFunctor.{u, v, w, x, y} N).obj ((DifferentialGradedModule.Derived.fromModules A).obj M) =
      (derivedSourceFunctor.{u, v, w, x, y} N).obj ((DifferentialGradedModule.toK A).obj
        (DifferentialGradedModule.PropertyP.SmallReplacement.obj A M)) := rfl

@[simp] theorem derivedFunctor_map (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)]
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y) :
    (derivedFunctor.{u, v, w, x, y} N).map ((DifferentialGradedModule.Derived.Q A).map f) =
      (derivedSourceFunctor.{u, v, w, x, y} N).map
        ((DifferentialGradedModule.PropertyP.SmallReplacement.homotopyReplacement A).map f) :=
  ReplacementModel.functor_map N f

@[simp] theorem derivedCounit_app (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] (M : DifferentialGradedModule.{u, v} A) :
    (derivedCounit.{u, v, w, x, y} N).app ((DifferentialGradedModule.toK A).obj M) =
      (derivedSourceFunctor.{u, v, w, x, y} N).map ((DifferentialGradedModule.toK A).map
        (DifferentialGradedModule.PropertyP.SmallReplacement.π A M)) :=
  ReplacementModel.counit_app N M

instance derivedFunctor_linear (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    (derivedFunctor.{u, v, w, x, y} N).Linear R := sorry

instance derivedFunctor_commShift (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    (derivedFunctor.{u, v, w, x, y} N).CommShift ℤ :=
  ReplacementModel.commShift.{u, v, w, x, y} N

instance derivedFunctor_isTriangulated (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    (derivedFunctor.{u, v, w, x, y} N).IsTriangulated := sorry

instance derivedFunctor_isLeftDerived (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    (derivedFunctor.{u, v, w, x, y} N).IsLeftDerivedFunctor (derivedCounit.{u, v, w, x, y} N)
      (DifferentialGradedModule.quasiIso.{u, v, x} A) :=
  ReplacementModel.isLeftDerived.{u, v, w, x, y} N

/-- Compatibility existence for a source universe containing the left DGA's graded pieces.
The explicit common-universe functor does not use this instance to choose its data. -/
@[stacks 09LS "existence of total derived tensor"]
instance hasLeftDerivedFunctor (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    [∀ n : ℤ, Small.{v} (A.X n)] :
    (derivedSourceFunctor.{u, v, w, x, y} N).HasLeftDerivedFunctor
      (DifferentialGradedModule.quasiIso.{u, v, x} A) := by
  infer_instance

/-- The explicit model separately certifies existence in its actual common source universe. -/
theorem hasLeftDerivedFunctor_of_model (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (derivedSourceFunctor.{u, max v w x, w, x, y} N).HasLeftDerivedFunctor
      (DifferentialGradedModule.quasiIso.{u, max v w x, x} A) :=
  Functor.HasLeftDerivedFunctor.mk'
    (derivedFunctor.{u, max v w x, w, x, y} N) (derivedCounit.{u, max v w x, w, x, y} N)

/-- The specified public replacement computes derived tensor in its common carrier universe.
This is an invertibility obligation for the already specified counit, not a choice of model. -/
theorem replacementCounit_isIso
    (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (X : K R (DifferentialGradedModule.{u, max v w} A)) :
    IsIso ((derivedCounit.{u, max x v w, w, x, y} N).app
      ((DifferentialGradedModule.PropertyP.UniverseLift.homotopyReplacement A).obj X)) := sorry

/-- Localization inverts the actual public augmentation. -/
theorem replacementAugmentation_isIso
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    IsIso ((DifferentialGradedModule.Derived.Q.{u, max x v, x} A).map
      ((DifferentialGradedModule.PropertyP.UniverseLift.homotopyAugmentation A).app X)) :=
  Localization.inverts (DifferentialGradedModule.Derived.Q.{u, max x v, x} A)
    (DifferentialGradedModule.quasiIso A) _
    (DifferentialGradedModule.PropertyP.UniverseLift.homotopyAugmentation_quasiIso A X)

/-- Compute the existing derived tensor endpoint on a carrier-lifted input using the public
replacement of the original input. Both inversions are of specified canonical morphisms. -/
def replacementComputationIso
    (N : DifferentialGradedBimodule.{u, w, x, y} A B)
    (X : K R (DifferentialGradedModule.{u, max v w} A)) :
    (derivedFunctor.{u, max x v w, w, x, y} N).obj
        ((DifferentialGradedModule.Derived.Q A).obj
          ((DifferentialGradedModule.uliftDgFunctor.{u, max v w, x, max x v w} A).mapK.obj X)) ≅
      (replacementSourceFunctor.{u, max v w, w, x, y} N).obj X := by
  letI := replacementAugmentation_isIso.{u, max v w, x} X
  exact ((derivedFunctor.{u, max x v w, w, x, y} N).mapIso
    (asIso ((DifferentialGradedModule.Derived.Q A).map
      ((DifferentialGradedModule.PropertyP.UniverseLift.homotopyAugmentation A).app X))).symm) ≪≫
    @asIso _ _ _ _ ((derivedCounit.{u, max x v w, w, x, y} N).app
      ((DifferentialGradedModule.PropertyP.UniverseLift.homotopyReplacement A).obj X))
      (replacementCounit_isIso.{u, v, w, x, y} N X)

section

variable (N : DifferentialGradedBimodule.{u, w, x, y} A B)

#synth HasDerivedFunctor.{u, max v w x, w, x, y} N
#synth (derivedSourceFunctor.{u, max v w x, w, x, y} N).HasLeftDerivedFunctor
  (DifferentialGradedModule.quasiIso.{u, max v w x, x} A)
#synth (derivedFunctor.{u, max v w x, w, x, y} N).CommShift ℤ
#synth (derivedFunctor.{u, max v w x, w, x, y} N).IsTriangulated

end

end DifferentialGradedBimodule.Tensor
