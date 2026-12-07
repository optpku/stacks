module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Ulift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Adjunction.Linear
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Tensor-Hom Adjunction for Differential Graded Bimodules

This leaf derives the concrete homotopy-category tensor-Hom adjunction.  Its public API is
indexed only by the DG bimodule; its pair condition names the actual derived functors
and their counit and unit, independently of how those functors are constructed.  The graded
pieces of both algebras must be small in the module-carrier universe: property-(P) resolutions are used on the tensor side and property-(I)
resolutions on the internal-Hom side.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v w x

namespace DifferentialGradedBimodule.TensorHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

/-- Raise a smaller module to the actual carrier of the tensor-Hom API. -/
abbrev commonModule (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedModule.{u, max v w x} A :=
  DifferentialGradedModule.ulift.{u, v, w, max w x} M

/-- The common carrier consists of the degreewise universe lifts. -/
@[simp] theorem commonModule_X (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    (commonModule.{u, v, w, x} M).X n =
      (ModuleCat.uliftFunctor.{max w x} R).obj (M.X n) := rfl

/-- The lifted differential lowers, differentiates, and raises. -/
@[simp] theorem commonModule_d_apply (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (m : (commonModule.{u, v, w, x} M).X n) :
    (commonModule.{u, v, w, x} M).d n m = ULift.up (M.d n m.down) := rfl

/-- The lifted action lowers the module input and raises the output. -/
@[simp] theorem commonModule_smul (M : DifferentialGradedModule.{u, v} A) (p i : ℤ)
    (m : (commonModule.{u, v, w, x} M).X p) (a : A.X i) :
    (commonModule.{u, v, w, x} M).smul p i m a =
      ULift.up (M.smul p i m.down a) := rfl

/-- A smaller bimodule is lifted as a module over its unchanged enveloping algebra. -/
abbrev commonBimodule (N : DifferentialGradedBimodule.{u, v, w, x} A B) :
    DifferentialGradedBimodule.{u, max v w x, w, x} A B :=
  DifferentialGradedModule.ulift.{u, v, max w x, max w x} N

@[simp] theorem commonBimodule_X (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (n : ℤ) :
    (commonBimodule N).X n = (ModuleCat.uliftFunctor.{max w x} R).obj (N.X n) := rfl

@[simp] theorem commonBimodule_d_apply (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (n : ℤ) (m : (commonBimodule N).X n) :
    (commonBimodule N).d n m = ULift.up (N.d n m.down) := rfl

/-- Computation of the action of the unchanged enveloping algebra. -/
@[simp] theorem commonBimodule_smul (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (p i : ℤ) (m : (commonBimodule N).X p) (a : (CochainDGAlgebra.enveloping A B).X i) :
    (commonBimodule N).smul p i m a = ULift.up (N.smul p i m.down a) := rfl

variable [∀ n : ℤ, Small.{max v w x} (A.X n)] [∀ n : ℤ, Small.{max v w x} (B.X n)]

/-- The specified derived tensor and internal-Hom functors, with their canonical comparison
maps, form the pair required to derive their homotopy-category adjunction. -/
@[stacks 09LT "absolute derived tensor-Hom pair"]
instance derivedPair (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    Adjunction.Derived.HasPair
      (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N)
      (InternalHom.derivedFunctor.{u, max v w x, w, x} N)
      (Tensor.derivedCounit.{u, max v w x, max v w x, w, x} N)
      (InternalHom.derivedUnit.{u, max v w x, w, x} N)
      (DifferentialGradedModule.quasiIso.{u, max v w x, w} A)
      (DifferentialGradedModule.quasiIso.{u, max v w x, x} B) := sorry

/-- Lemma 22.33.5 (09LT): derived tensoring by a DG bimodule is left adjoint to derived
fixed-source internal Hom. -/
@[stacks 09LT, stacks 0FTQ "derived tensor-Hom adjunction"]
noncomputable def derivedAdjunction (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N ⊣ InternalHom.derivedFunctor.{u, max v w x, w, x} N := by
  letI := derivedPair.{u, v, w, x} N
  exact Adjunction.Derived.HasPair.derived (homotopyAdjunction.{u, max v w x, w, x} N)
    (DifferentialGradedModule.quasiIso.{u, max v w x, w} A)
    (DifferentialGradedModule.quasiIso.{u, max v w x, x} B)
    (Tensor.derivedCounit.{u, max v w x, max v w x, w, x} N)
    (InternalHom.derivedUnit.{u, max v w x, w, x} N)

namespace Derived

/-- Derived tensoring by a fixed DG bimodule is recognized as a left adjoint. -/
@[stacks 09LT "derived tensor functor is a left adjoint"]
instance tensorIsLeftAdjoint (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).IsLeftAdjoint :=
  (derivedAdjunction.{u, v, w, x} N).isLeftAdjoint

/-- Derived fixed-source internal Hom is recognized as a right adjoint. -/
@[stacks 09LT "derived internal Hom functor is a right adjoint"]
instance internalHomIsRightAdjoint (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    (InternalHom.derivedFunctor.{u, max v w x, w, x} N).IsRightAdjoint :=
  (derivedAdjunction.{u, v, w, x} N).isRightAdjoint

end Derived

/-- The canonical shift comparisons on derived tensor and derived internal Hom are compatible
with the derived tensor-Hom adjunction. -/
@[stacks 09LT "shift-compatible derived tensor-Hom adjunction"]
instance derivedAdjunction_commShift (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    (derivedAdjunction.{u, v, w, x} N).CommShift ℤ := sorry

/-- The derived tensor-Hom adjunction is an adjunction of triangulated categories. -/
@[stacks 09LT "triangulated derived tensor-Hom adjunction"]
instance derivedAdjunction_isTriangulated (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    (derivedAdjunction.{u, v, w, x} N).IsTriangulated := by
  exact Adjunction.IsTriangulated.mk' (derivedAdjunction.{u, v, w, x} N)

/-- The concrete Hom equivalence of the derived tensor-Hom adjunction. -/
@[stacks 09LT "derived tensor-Hom equivalence",
  stacks 0FTQ "derived tensor-Hom equivalence"]
noncomputable def derivedHomEquiv (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B) :
    ((Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M ⟶ P) ≃
      (M ⟶ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).obj P) :=
  (derivedAdjunction.{u, v, w, x} N).homEquiv M P

/-- Tensor-Hom for smaller strict inputs, after lifting their actual carriers.
The two localizations are applied to the lifted DG modules, not to size witnesses. -/
noncomputable def commonHomEquiv
    (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (M : DifferentialGradedModule.{u, v} A) (P : DifferentialGradedModule.{u, v} B) :=
  derivedHomEquiv.{u, v, w, x} (commonBimodule N)
    ((DifferentialGradedModule.Derived.Q A).obj
      ((DifferentialGradedModule.toK A).obj (commonModule.{u, v, w, x} M)))
    ((DifferentialGradedModule.Derived.Q B).obj
      ((DifferentialGradedModule.toK B).obj (commonModule.{u, v, x, w} P)))

/-- The derived tensor-Hom equivalence as an `R`-linear equivalence. Its two functions are the
canonical currying and uncurrying maps of `derivedAdjunction`. -/
@[stacks 09LT "linear derived tensor-Hom equivalence",
  stacks 0FTQ "linear derived tensor-Hom equivalence"]
noncomputable def derivedHomLinearEquiv
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B) :
    ((Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M ⟶ P) ≃ₗ[R]
      (M ⟶ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).obj P) :=
  (derivedAdjunction.{u, v, w, x} N).homLinearEquiv (k := R) M P

/-- The forward function of `derivedHomLinearEquiv` is derived currying. -/
@[simp, stacks 09LT "forward map of the linear derived tensor-Hom equivalence"]
theorem derivedHomLinearEquiv_apply
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (f : (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M ⟶ P) :
    derivedHomLinearEquiv.{u, v, w, x} N M P f = derivedHomEquiv.{u, v, w, x} N M P f := by
  rfl

/-- The inverse function of `derivedHomLinearEquiv` is derived uncurrying. -/
@[simp, stacks 09LT "inverse map of the linear derived tensor-Hom equivalence"]
theorem derivedHomLinearEquiv_symm_apply
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (f : M ⟶ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).obj P) :
    (derivedHomLinearEquiv.{u, v, w, x} N M P).symm f =
      (derivedHomEquiv.{u, v, w, x} N M P).symm f := by
  rfl

/-- Naturality of derived tensor-Hom currying in the tensor input. -/
@[stacks 09LT "left naturality of derived tensor-Hom currying"]
theorem derivedHomEquiv_naturality_left
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M₁ M₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (m : M₁ ⟶ M₂) (f : (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M₂ ⟶ P) :
    derivedHomEquiv.{u, v, w, x} N M₁ P ((Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).map m ≫ f) =
      m ≫ derivedHomEquiv.{u, v, w, x} N M₂ P f := by
  exact (derivedAdjunction.{u, v, w, x} N).homEquiv_naturality_left m f

/-- Naturality of the linear derived tensor-Hom equivalence in the tensor input. -/
@[stacks 09LT "left naturality of linear derived tensor-Hom currying"]
theorem derivedHomLinearEquiv_naturality_left
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M₁ M₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (m : M₁ ⟶ M₂) (f : (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M₂ ⟶ P) :
    derivedHomLinearEquiv.{u, v, w, x} N M₁ P ((Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).map m ≫ f) =
      m ≫ derivedHomLinearEquiv.{u, v, w, x} N M₂ P f := by
  simpa only [derivedHomLinearEquiv_apply] using
    derivedHomEquiv_naturality_left.{u, v, w, x} N m f

/-- Naturality of the inverse derived tensor-Hom equivalence in the tensor input. -/
@[stacks 09LT "left naturality of inverse derived tensor-Hom currying"]
theorem derivedHomEquiv_symm_naturality_left
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M₁ M₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (m : M₁ ⟶ M₂) (g : M₂ ⟶ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).obj P) :
    (derivedHomEquiv.{u, v, w, x} N M₁ P).symm (m ≫ g) =
      (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).map m ≫ (derivedHomEquiv.{u, v, w, x} N M₂ P).symm g := by
  exact (derivedAdjunction.{u, v, w, x} N).homEquiv_naturality_left_symm m g

/-- Naturality of the inverse linear derived tensor-Hom equivalence in the tensor input. -/
@[stacks 09LT "left naturality of inverse linear derived tensor-Hom currying"]
theorem derivedHomLinearEquiv_symm_naturality_left
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M₁ M₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (m : M₁ ⟶ M₂) (g : M₂ ⟶ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).obj P) :
    (derivedHomLinearEquiv.{u, v, w, x} N M₁ P).symm (m ≫ g) =
      (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).map m ≫ (derivedHomLinearEquiv.{u, v, w, x} N M₂ P).symm g := by
  simpa only [derivedHomLinearEquiv_symm_apply] using
    derivedHomEquiv_symm_naturality_left.{u, v, w, x} N m g

/-- Naturality of derived tensor-Hom currying in the internal-Hom input. -/
@[stacks 09LT "right naturality of derived tensor-Hom currying"]
theorem derivedHomEquiv_naturality_right
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P₁ P₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (p : P₁ ⟶ P₂) (f : (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M ⟶ P₁) :
    derivedHomEquiv.{u, v, w, x} N M P₂ (f ≫ p) =
      derivedHomEquiv.{u, v, w, x} N M P₁ f ≫ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).map p := by
  exact (derivedAdjunction.{u, v, w, x} N).homEquiv_naturality_right f p

/-- Naturality of the linear derived tensor-Hom equivalence in the target. -/
@[stacks 09LT "right naturality of linear derived tensor-Hom currying"]
theorem derivedHomLinearEquiv_naturality_right
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P₁ P₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (p : P₁ ⟶ P₂) (f : (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M ⟶ P₁) :
    derivedHomLinearEquiv.{u, v, w, x} N M P₂ (f ≫ p) =
      derivedHomLinearEquiv.{u, v, w, x} N M P₁ f ≫
        (InternalHom.derivedFunctor.{u, max v w x, w, x} N).map p := by
  simpa only [derivedHomLinearEquiv_apply] using
    derivedHomEquiv_naturality_right.{u, v, w, x} N p f

/-- Naturality of the inverse derived tensor-Hom equivalence in the target. -/
@[stacks 09LT "right naturality of inverse derived tensor-Hom currying"]
theorem derivedHomEquiv_symm_naturality_right
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P₁ P₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (p : P₁ ⟶ P₂) (g : M ⟶ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).obj P₁) :
    (derivedHomEquiv.{u, v, w, x} N M P₂).symm
        (g ≫ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).map p) =
      (derivedHomEquiv.{u, v, w, x} N M P₁).symm g ≫ p := by
  exact (derivedAdjunction.{u, v, w, x} N).homEquiv_naturality_right_symm g p

/-- Naturality of the inverse linear derived tensor-Hom equivalence in the target. -/
@[stacks 09LT "right naturality of inverse linear derived tensor-Hom currying"]
theorem derivedHomLinearEquiv_symm_naturality_right
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P₁ P₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (p : P₁ ⟶ P₂) (g : M ⟶ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).obj P₁) :
    (derivedHomLinearEquiv.{u, v, w, x} N M P₂).symm
        (g ≫ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).map p) =
      (derivedHomLinearEquiv.{u, v, w, x} N M P₁).symm g ≫ p := by
  simpa only [derivedHomLinearEquiv_symm_apply] using
    derivedHomEquiv_symm_naturality_right.{u, v, w, x} N p g

/-- Bifunctoriality of derived tensor-Hom currying when both the tensor input and the
internal-Hom target vary. -/
@[stacks 09LT "bifunctoriality of the derived tensor-Hom equivalence"]
theorem derivedHomEquiv_naturality
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    {M₁ M₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    {P₁ P₂ : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (m : M₁ ⟶ M₂) (f : (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).obj M₂ ⟶ P₁)
    (p : P₁ ⟶ P₂) :
    derivedHomEquiv.{u, v, w, x} N M₁ P₂ ((Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).map m ≫ f ≫ p) =
      m ≫ derivedHomEquiv.{u, v, w, x} N M₂ P₁ f ≫ (InternalHom.derivedFunctor.{u, max v w x, w, x} N).map p := by
  rw [derivedHomEquiv_naturality_left, derivedHomEquiv_naturality_right]

section AdjointInstances

variable (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)

#synth (Tensor.derivedFunctor.{u, max v w x, max v w x, w, x} N).IsLeftAdjoint
#synth (InternalHom.derivedFunctor.{u, max v w x, w, x} N).IsRightAdjoint

end AdjointInstances

end DifferentialGradedBimodule.TensorHom
