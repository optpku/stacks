module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation.Underlying

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

private instance bundledZero (A : CommRingCat.{u}) :
    Category (ModuleValuedFunctor.bundled.{u, u} A) :=
  ModuleValuedFunctor.category

private instance bundledZero' (A : CommRingCat.{u}) :
    HasZeroMorphisms (ModuleValuedFunctor.bundled.{u, u} A) :=
  ModuleValuedFunctor.bundledHasZeroMorphisms A

private instance bundledKernel (A : CommRingCat.{u}) :
    HasKernels (ModuleValuedFunctor.bundled.{u, u} A) :=
  ModuleValuedFunctor.bundledHasKernels A

variable {S : Scheme.{u}} {τ : StandardTopology}

/-- Bundled affine evaluation for a module sheaf.  Keeping the module structure in the
target is essential: forgetting to additive groups loses the scalar compatibility
needed by kernel presentations. -/
noncomputable abbrev SheafOfModules.affineEvaluationBundled
    (ℱ : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S))
    (A : CommRingCat.{u}) (f : Scheme.Spec.obj (op A) ⟶ S) :
    ModuleValuedFunctor.bundled.{u, u} A :=
  SheafOfModules.affineEvaluation ℱ.val A f

/--
An adequate module sheaf has an adequate affine-evaluation functor over every
affine algebra over its base scheme.
-/
theorem SheafOfModules.IsAdequate.affineEvaluation
    {ℱ : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)}
    (hℱ : SheafOfModules.IsAdequate ModuleValuedFunctor.tensorExtensionFunctor
      SheafOfModules.affineEvaluationBundled ℱ)
    (A : CommRingCat.{u}) (f : Scheme.Spec.obj (op A) ⟶ S) :
    ModuleValuedFunctor.TensorAdequate
      (SheafOfModules.affineEvaluationBundled ℱ A f) := sorry
