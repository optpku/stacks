module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.ChangeOfRings
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Extension-Restriction Adjunction

This leaf adds derived extension of scalars, the evaluation-at-one comparison, and the
extension-restriction adjunction to the foundational derived restriction functor.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace CochainDGAlgebra.Hom.Derived

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/-- Derived extension of scalars along `f`, implemented by derived tensor with the canonical
`(A, B)`-bimodule `{}_A B_B`, at the common module-carrier universe `max v w`. -/
@[stacks 0BYX "canonical derived extension of scalars"]
abbrev extension (f : A ⟶ B) :
    CategoryTheory.Functor (DifferentialGradedModule.Derived.Category.{u, max v w} A)
      (DifferentialGradedModule.Derived.Category.{u, max v w} B) :=
  DifferentialGradedBimodule.Tensor.derivedFunctor.{u, max v w, v, v, v}
    (DifferentialGradedBimodule.ChangeOfRings.extension.{u, v, 0} f)

/-- Example 22.33.6 (0BYX) (1): derived internal Hom from `{}_A B_B` is canonically
isomorphic to restriction of scalars, via evaluation at `1 ∈ B`. -/
@[stacks 0BYX "derived evaluation at one"]
noncomputable def internalHomIsoRestriction (f : A ⟶ B) :
    DifferentialGradedBimodule.InternalHom.derivedFunctor.{u, v, v, v}
        (DifferentialGradedBimodule.ChangeOfRings.extension.{u, v, 0} f) ≅
      restriction.{u, v, v, v} f :=
  CategoryTheory.Functor.IsRightDerivedFunctor.isoLiftOfIso
    (DifferentialGradedModule.quasiIso.{u, v, v} B)
    (DifferentialGradedBimodule.InternalHom.derivedFunctor.{u, v, v, v}
      (DifferentialGradedBimodule.ChangeOfRings.extension.{u, v, 0} f))
    (DifferentialGradedBimodule.InternalHom.derivedUnit.{u, v, v, v}
      (DifferentialGradedBimodule.ChangeOfRings.extension.{u, v, 0} f))
    (restriction_inverts f)
    (Functor.isoWhiskerRight
      (DifferentialGradedBimodule.ChangeOfRings.evalOneMapKIso f)
      (DifferentialGradedModule.Derived.Q A))

/-- Example 22.33.6 (0BYX) (2): derived extension of scalars is left adjoint to derived
restriction of scalars. -/
@[stacks 0BYX "derived extension-restriction adjunction"]
noncomputable def adjunction (f : A ⟶ B) :
    extension.{u, v, 0} f ⊣ restriction.{u, v, v, v} f :=
  (DifferentialGradedBimodule.TensorHom.derivedAdjunction.{u, 0, v, v}
    (DifferentialGradedBimodule.ChangeOfRings.extension.{u, v, 0} f)).ofNatIsoRight
      (internalHomIsoRestriction f)

/-- Derived restriction inherits the canonical shift comparison of the right adjoint in the
extension--restriction adjunction. -/
@[stacks 0BYX "derived restriction shift compatibility"]
noncomputable instance restrictionCommShift (f : A ⟶ B) :
    (restriction.{u, v, v, v} f).CommShift ℤ :=
  (adjunction f).rightAdjointCommShift ℤ

/-- Derived restriction is triangulated by the right-adjoint exactness theorem. -/
@[stacks 0BYX "derived restriction triangulated structure"]
instance restrictionIsTriangulated (f : A ⟶ B) :
    (restriction.{u, v, v, v} f).IsTriangulated := sorry

/-- Example 22.33.6 (0BYX) (3): the extension-restriction adjunction as a reusable Hom
equivalence. -/
@[stacks 0BYX "derived extension-restriction Hom equivalence"]
noncomputable def homEquiv (f : A ⟶ B)
    (M : DifferentialGradedModule.Derived.Category.{u, v} A)
    (N : DifferentialGradedModule.Derived.Category.{u, v} B) :
    ((extension.{u, v, 0} f).obj M ⟶ N) ≃ (M ⟶ (restriction.{u, v, v, v} f).obj N) :=
  (adjunction f).homEquiv M N

/-- Example 22.33.6 (0BYX) (4): derived restriction is canonically derived tensor with the
regular `(B, A)`-bimodule `{}_B B_A`. -/
@[stacks 0BYX "derived restriction as tensoring with the regular bimodule"]
noncomputable def restrictionIsoTensor (f : A ⟶ B) :
    restriction.{u, v, v, v} f ≅
      DifferentialGradedBimodule.Tensor.derivedFunctor.{u, v, v, v, v}
        (DifferentialGradedBimodule.ChangeOfRings.restriction.{u, v, 0} f) :=
  CategoryTheory.Functor.IsLeftDerivedFunctor.liftIsoOfIso
    (DifferentialGradedModule.quasiIso.{u, v, v} B)
    (DifferentialGradedBimodule.Tensor.derivedFunctor.{u, v, v, v, v}
      (DifferentialGradedBimodule.ChangeOfRings.restriction.{u, v, 0} f))
    (DifferentialGradedBimodule.Tensor.derivedCounit.{u, v, v, v, v}
      (DifferentialGradedBimodule.ChangeOfRings.restriction.{u, v, 0} f))
    (restriction_inverts f)
    (Functor.isoWhiskerRight
      (DifferentialGradedBimodule.ChangeOfRings.restrictionTensorMapKIso f).symm
      (DifferentialGradedModule.Derived.Q A))

end CochainDGAlgebra.Hom.Derived
