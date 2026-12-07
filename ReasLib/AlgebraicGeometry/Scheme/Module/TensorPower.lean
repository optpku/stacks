module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module

/-!
# Integral tensor powers of invertible scheme modules

This is the scheme-facing specialization of the ringed-space autoequivalence
model.  It keeps the `Invertible` interface and the resulting tensor twist in
one narrow import for cohomology and projectivity arguments.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The integral tensor power of an invertible scheme module, defined by the
corresponding tensor-right autoequivalence applied to the structure module. -/
noncomputable def tensorPowerInt
    (L : X.Modules) [Invertible L] (d : ℤ) : X.Modules :=
  MonoidalCategory.InvertiblePower.eval L
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) d

/-- The autoequivalence expression defining `tensorPowerInt`. -/
theorem tensorPowerInt_def
    (L : X.Modules) [Invertible L] (d : ℤ) :
    tensorPowerInt L d =
      (((tensorRight L).asEquivalence ^ d).functor.obj
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := sorry

/-- The twist of a scheme module by an integral tensor power of an invertible
scheme module. -/
noncomputable def twistByTensorPower
    (L F : X.Modules) [Invertible L] (d : ℤ) : X.Modules :=
  tensorObj F (tensorPowerInt L d)

/-- The tensor-product expression defining `twistByTensorPower`. -/
theorem twistByTensorPower_def
    (L F : X.Modules) [Invertible L] (d : ℤ) :
    twistByTensorPower L F d = tensorObj F (tensorPowerInt L d) := sorry

/-- Every integral tensor power of an invertible scheme module is invertible. -/
@[instance]
theorem tensorPowerInt_isInvertible
    (L : X.Modules) [Invertible L] (d : ℤ) :
    Invertible (tensorPowerInt L d) := sorry

/-- The existing integral-power algebra, specialized to scheme modules.
Its multiplication is `RingedSpace.InvertiblePower.addIso` on pure tensors. -/
abbrev tensorPowerIntGradedAlgebra (L : X.Modules) [Invertible L] :
    SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} X.sheaf ℤ :=
  RingedSpace.InvertiblePower.gradedAlgebra L

@[simp] theorem tensorPowerIntGradedAlgebra_obj (L : X.Modules) [Invertible L] (n : ℤ) :
    (tensorPowerIntGradedAlgebra L).obj n = tensorPowerInt L n := rfl

/-- The nonnegative subalgebra of the integral-power algebra; this is the target of `ψ`
in a relative Proj quadruple, whereas the tensor factor in 01O6 uses all integer degrees. -/
abbrev tensorPowerNatGradedAlgebra (L : X.Modules) [Invertible L] :
    SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} X.sheaf ℕ :=
  (tensorPowerIntGradedAlgebra L).nonneg

@[simp] theorem tensorPowerNatGradedAlgebra_obj (L : X.Modules) [Invertible L] (n : ℕ) :
    (tensorPowerNatGradedAlgebra L).obj n = tensorPowerInt L (n : ℤ) := rfl

/-- All integral powers, acted on by the nonnegative powers through the existing multiplication.
This retains negative components of the tensor factor in 01O6. -/
abbrev tensorPowerIntNatModule (L : X.Modules) [Invertible L] :
    SheafOfModules.RingedSite.NatGradedModuleSheaf.{u, u} (tensorPowerNatGradedAlgebra L) :=
  (tensorPowerIntGradedAlgebra L).toModule.restrictNonneg

@[simp] theorem tensorPowerIntNatModule_obj (L : X.Modules) [Invertible L] (n : ℤ) :
    (tensorPowerIntNatModule L).obj n = tensorPowerInt L n := rfl

end AlgebraicGeometry.Scheme.Modules
