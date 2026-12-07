module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.InternalHom.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.StrictlyPerfect.Closed
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect complexes and dualizability

For the canonical derived tensor product on `D(𝒪_X)`, perfectness is exactly right
dualizability.  The characterization is independent of a chosen internal-Hom structure; a
right internal Hom is needed only for its derived comparison maps.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}
variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]

/-- The canonical RHom tensor-to-endomorphism comparison is invertible for a perfect source.
The strict-perfect local-model argument is proposition-valued; this named certificate is the
only input used to form the inverse in the canonical pairing below. -/
@[stacks 0FPC "perfect implies right-dualizable"]
theorem IsPerfect.isIso_tensorIhomUnitToEnd
    {K : ModuleDerived X} (hK : IsPerfect K) :
    letI := InternalHom.monoidalClosed X
    IsIso (MonoidalClosed.tensorIhomUnitToEnd K) := sorry

/-- A perfect derived `𝒪_X`-module is right-dualizable for the canonical derived tensor
product.  The dual is the actual derived `RHom(K, 𝒪_X)` supplied by the concrete closed owner;
the evaluation and coevaluation are the canonical maps of `MonoidalClosed.Dual.exactPairing`. -/
@[stacks 0FPC "perfect implies right-dualizable"]
theorem IsPerfect.isRightDualizable
    {K : ModuleDerived X} (hK : IsPerfect K) :
    IsRightDualizable K := by
  letI := InternalHom.monoidalClosed X
  letI : IsIso (MonoidalClosed.tensorIhomUnitToEnd K) :=
    hK.isIso_tensorIhomUnitToEnd
  exact CategoryTheory.IsRightDualizable.of_exactPairing
    (MonoidalClosed.Dual.exactPairing K)

/-- A right-dualizable derived `𝒪_X`-module is perfect. -/
@[stacks 0FPD "right-dualizable implies perfect"]
theorem isPerfect_of_isRightDualizable
    {K : ModuleDerived X} (hK : IsRightDualizable K) :
    IsPerfect K := sorry

/-- Perfect derived `𝒪_X`-modules are exactly the right-dualizable objects of `D(𝒪_X)`. -/
@[stacks 0FPC "forward implication", stacks 0FPD "reverse implication"]
theorem isPerfect_iff_isRightDualizable (K : ModuleDerived X) :
    IsPerfect K ↔ IsRightDualizable K :=
  ⟨IsPerfect.isRightDualizable, isPerfect_of_isRightDualizable⟩

/-- Lemma 20.50.4 in reusable form: the composition transpose for any chosen right internal Hom
is invertible when its first argument is perfect. -/
@[stacks 0G40 "right-internal-Hom symmetric form"]
theorem IsPerfect.isIso_compTranspose
    {K : ModuleDerived X} (hK : IsPerfect K)
    (H : RightInternalHom (ModuleDerived X)) (L M : ModuleDerived X) :
    IsIso (H.compTranspose K L M) :=
  hK.isRightDualizable.isIso_compTranspose H L M

end AlgebraicGeometry.RingedSpace.ModuleDerived
