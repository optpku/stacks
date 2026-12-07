module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InternalHom.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Derived sheaf internal Hom on a ringed space

The module category of the opens ringed site is the native module category of the ringed
space. This specialization reuses the actual sheaf-valued bifunctor and its shift matrices.
The tensor adjunction specializes the explicit ringed-site construction for the existing
K-flat tensor owner. The final comparison relates this bifunctor to any supplied closed
structure without selecting data from a proposition-level existence theorem.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped Pretriangulated.Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom

variable (X : RingedSpace.{u})

/-- The actual sheaf-valued derived internal-Hom bifunctor of the ringed space's modules. -/
def functor : (ModuleDerived X)ᵒᵖ × ModuleDerived X ⥤ ModuleDerived X :=
  RingedSite.Hom.ModuleDerived.InternalHom.functor
    (J := Opens.grothendieckTopology X) (O := X.sheaf)

/-- The source-first curried form of the actual sheaf-valued derived internal Hom. -/
def curried : (ModuleDerived X)ᵒᵖ ⥤ ModuleDerived X ⥤ ModuleDerived X :=
  Functor.curry.obj (functor X)

/-- The actual contravariant source-variable internal-Hom functor on the native derived category. -/
def sourceFunctor (N : ModuleDerived X) : (ModuleDerived X)ᵒᵖ ⥤ ModuleDerived X :=
  (curried X).flip.obj N

/-- The actual covariant target-variable internal-Hom functor on the native derived category. -/
def targetFunctor (M : ModuleDerived X) : ModuleDerived X ⥤ ModuleDerived X :=
  (curried X).obj (Opposite.op M)

/-- Source-variable shifts are the existing actual negative-source sheaf-Hom comparisons. -/
@[stacks 08I0 "actual sheaf-valued source-variable shift compatibility"]
instance sourceFunctor_commShift (N : ModuleDerived X) :
    (sourceFunctor X N).CommShift ℤ :=
  RingedSite.Hom.ModuleDerived.InternalHom.sourceFunctor_commShift
    (J := Opens.grothendieckTopology X) (O := X.sheaf) N

/-- Target-variable shifts are the existing actual covariant sheaf-Hom comparisons. -/
@[stacks 08I0 "actual sheaf-valued target-variable shift compatibility"]
instance targetFunctor_commShift (M : ModuleDerived X) :
    (targetFunctor X M).CommShift ℤ :=
  RingedSite.Hom.ModuleDerived.InternalHom.targetFunctor_commShift
    (J := Opens.grothendieckTopology X) (O := X.sheaf) M

/-- The actual derived sheaf internal Hom preserves distinguished triangles in its source. -/
@[stacks 08I0 "actual sheaf-valued source-variable triangulated functor"]
instance sourceFunctor_isTriangulated (N : ModuleDerived X) :
    (sourceFunctor X N).IsTriangulated :=
  RingedSite.Hom.ModuleDerived.InternalHom.sourceFunctor_isTriangulated
    (J := Opens.grothendieckTopology X) (O := X.sheaf) N

/-- The actual derived sheaf internal Hom preserves distinguished triangles in its target. -/
@[stacks 08I0 "actual sheaf-valued target-variable triangulated functor"]
instance targetFunctor_isTriangulated (M : ModuleDerived X) :
    (targetFunctor X M).IsTriangulated :=
  RingedSite.Hom.ModuleDerived.InternalHom.targetFunctor_isTriangulated
    (J := Opens.grothendieckTopology X) (O := X.sheaf) M

/-- The K-injective sheaf RHom is right adjoint to the existing K-flat tensor product.
This specializes the explicit ringed-site tensor--Hom adjunction of Stacks (08DI). -/
@[stacks 08DI "K-injective sheaf RHom represents the K-flat tensor--Hom adjunction"]
theorem targetFunctor_nonempty_adjunction
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] (K : ModuleDerived X) :
    Nonempty (MonoidalCategory.tensorLeft K ⊣ targetFunctor X K) :=
  ⟨RingedSite.Hom.ModuleDerived.Tensor.canonicalTensorAdjunction
    (J := Opens.grothendieckTopology X) X.sheaf K⟩

/-- The actual K-injective sheaf RHom and the internal Hom selected by any closed owner
are naturally isomorphic. The comparison is given by right-adjoint uniqueness for the
explicit tensor--Hom adjunction. -/
theorem targetFunctor_nonempty_iso_ihomOf
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] (H : MonoidalClosed (ModuleDerived X))
    (K : ModuleDerived X) :
    Nonempty (targetFunctor X K ≅ MonoidalClosed.ihomOf H K) := by
  obtain ⟨adj⟩ := targetFunctor_nonempty_adjunction X K
  exact ⟨adj.rightAdjointUniq (MonoidalClosed.adjunctionOf H K)⟩

section CanonicalTensor

variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]

/-- The existing ringed-site closed owner, specialized to the opens site.
This is a named local choice, not a global closed instance. -/
abbrev canonicalClosed : MonoidalClosed (ModuleDerived X) :=
  RingedSite.Hom.ModuleDerived.Tensor.monoidalClosed
    (J := Opens.grothendieckTopology X) X.sheaf

/-- The canonical K-flat tensor compared with the actual total-derived tensor. -/
def actualTensorIso (K L : ModuleDerived X) :
    K ⊗ L ≅ RingedSite.Hom.ModuleDerived.Tensor.obj X.sheaf K L :=
  RingedSite.Hom.ModuleDerived.Tensor.canonicalTensorIso X.sheaf K L

/-- Stacks 08DI for the actual K-injective sheaf Hom and the fixed K-flat tensor. -/
@[stacks 08DI "actual derived sheaf tensor--Hom equivalence"]
def actualTensorHomEquiv (K L M : ModuleDerived X) :
    (K ⊗ L ⟶ M) ≃ (K ⟶ (targetFunctor X L).obj M) := by
  letI := canonicalClosed X
  exact MonoidalClosed.braidedHomEquiv K L M

/-- Currying for the actual sheaf Hom is natural in its target. -/
theorem actualTensorHomEquiv_natural_right (K L : ModuleDerived X)
    {M N : ModuleDerived X} (f : K ⊗ L ⟶ M) (g : M ⟶ N) :
    actualTensorHomEquiv X K L N (f ≫ g) =
      actualTensorHomEquiv X K L M f ≫ (targetFunctor X L).map g := by
  exact RingedSite.Hom.ModuleDerived.Tensor.canonicalBraidedHomEquiv_natural_right
    X.sheaf K L f g

/-- Compatibility with the original explicit currying on the total-derived tensor.
In particular the categorical specialization uses the 08DH construction, with its
specified currying maps, rather than an unrelated closed structure. -/
theorem actualTensorHomEquiv_total (K L M : ModuleDerived X)
    (f : RingedSite.Hom.ModuleDerived.Tensor.obj X.sheaf K L ⟶ M) :
    actualTensorHomEquiv X K L M ((actualTensorIso X K L).hom ≫ f) =
      (RingedSite.Hom.ModuleDerived.Tensor.homEquiv X.sheaf K L M).symm f := by
  exact RingedSite.Hom.ModuleDerived.Tensor.braidedHomEquiv_total X.sheaf K L M f

/-- Stacks 08DJ on the actual sheaf-Hom objects, using the existing closed owner.
Its forward and inverse maps are the explicit right-adjoint-uniqueness maps. -/
@[stacks 08DJ "actual iterated derived sheaf Hom"]
def actualInternalHomTensorIso (K L M : ModuleDerived X) :
    (targetFunctor X K).obj ((targetFunctor X L).obj M) ≅
      (targetFunctor X (K ⊗ L)).obj M := by
  letI := canonicalClosed X
  exact MonoidalClosed.internalHomTensorIso K L M

/-- The actual iterated-Hom comparison is natural in its target. -/
theorem actualInternalHomTensorIso_natural_right (K L : ModuleDerived X)
    {M N : ModuleDerived X} (f : M ⟶ N) :
    (targetFunctor X K).map ((targetFunctor X L).map f) ≫
        (actualInternalHomTensorIso X K L N).hom =
      (actualInternalHomTensorIso X K L M).hom ≫
        (targetFunctor X (K ⊗ L)).map f := by
  letI := canonicalClosed X
  exact MonoidalClosed.internalHomTensorIso_natural_right K L f

/-- Functoriality in all three inputs for the existing actual sheaf-Hom bifunctor.
The tensor morphism is the one from the fixed K-flat monoidal owner. -/
theorem actualInternalHomTensorIso_naturality
    {K₁ K₂ L₁ L₂ M₁ M₂ : ModuleDerived X}
    (fK : K₂ ⟶ K₁) (fL : L₂ ⟶ L₁) (fM : M₁ ⟶ M₂) :
    (functor X).map (fK.op, (functor X).map (fL.op, fM)) ≫
        (actualInternalHomTensorIso X K₂ L₂ M₂).hom =
      (actualInternalHomTensorIso X K₁ L₁ M₁).hom ≫
        (functor X).map ((fK ⊗ₘ fL).op, fM) := by
  sorry

end CanonicalTensor

end AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom
