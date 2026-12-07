module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.Right
public import ReasLib.Algebra.Homology.DifferentialGradedModule.KFlat
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# K-Flat Base Change Comparisons

K-flatness makes the ordinary tensor representative compute relative derived tensor.
Flatness of the coefficient extension additionally identifies the left- and right-derived models
of ordinary base change.  The DGA carrier universes for
`A` and `S` are independent; the same-universe restriction belongs only to the restriction-square
model.
-/

@[expose] public section

noncomputable section

universe uR uS uA

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.BaseChange

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]

/-- Flat-coefficient comparison used only for the right-derived corollary below.  The
source-facing 0BYZ endpoint is the left-derived statement `tensorDerived_isLeftDerived`. -/
theorem leftRightComparison_isIso_of_isKFlat [Module.Flat R S]
    (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat) :
    IsIso (leftRightComparison (S := S) A) := sorry

/-- The canonical isomorphism between the left- and right-derived ground base-change functors
when `A` is K-flat over `R` and `S` is flat over `R`. -/
noncomputable def leftRightIso [Module.Flat R S] (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat) :
    derivedFunctor (S := S) A ≅ rightDerivedFunctor (S := S) A :=
  @asIso _ _ _ _ (leftRightComparison (S := S) A)
    (leftRightComparison_isIso_of_isKFlat (S := S) A hA)

/-- The forward map of `leftRightIso` is the canonical left-to-right comparison. -/
@[simp]
theorem leftRightIso_hom [Module.Flat R S] (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat) :
    (leftRightIso (S := S) A hA).hom = leftRightComparison (S := S) A := rfl

/-- The inverse map of `leftRightIso` is the canonical inverse of the left-to-right comparison. -/
@[simp]
theorem leftRightIso_inv [Module.Flat R S] (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat) :
    (leftRightIso (S := S) A hA).inv =
      @inv _ _ _ _ (leftRightComparison (S := S) A)
        (leftRightComparison_isIso_of_isKFlat (S := S) A hA) := rfl

/-- For a flat coefficient extension, relative derived tensor extension along
`A ⟶ A ⊗[R] S` is also the total right derived functor of `M ↦ M ⊗[R] S`.
Without flatness, the source-facing statement is left-derived base change (`derivedIso`). -/
noncomputable def derivedRightIso [Module.Flat R S] (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat) :
    DifferentialGradedBimodule.Tensor.derivedFunctor (extension (S := S) A) ≅
      rightDerivedFunctor (S := S) A :=
  (derivedIso (S := S) A).symm.trans (leftRightIso (S := S) A hA)

/-- Auxiliary right-derived unit for the flat-coefficient corollary.  This is not the
source-facing 0BYZ endpoint: mathlib's `IsRightDerivedFunctor` uses the unit in the
opposite direction from the left-derived Property-P calculation in the source proof. -/
noncomputable def tensorDerivedUnit [Module.Flat R S] (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat) :
    sourceFunctor (S := S) A ⟶
      DifferentialGradedModule.Derived.Q A ⋙
        DifferentialGradedBimodule.Tensor.derivedFunctor (extension (S := S) A) :=
  rightDerivedUnit (S := S) A ≫
    Functor.whiskerLeft (DifferentialGradedModule.Derived.Q A)
      (derivedRightIso (S := S) A hA).inv

/-- Flat-coefficient corollary identifying relative tensor with the right-derived model.
The Stacks 0BYZ source proof computes the left-derived base-change functor instead; the
source-facing statement is `tensorDerived_isLeftDerived`, which has no flatness hypothesis. -/
theorem tensorDerived_isRightDerived_of_isKFlat [Module.Flat R S]
    (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat) :
    (DifferentialGradedBimodule.Tensor.derivedFunctor
      (extension (S := S) A)).IsRightDerivedFunctor
        (tensorDerivedUnit (S := S) A hA)
        (DifferentialGradedModule.quasiIso A) := sorry

/-- The counit presenting relative derived tensor as left-derived ordinary base change. -/
@[stacks 0BYZ "left-derived counit for relative base change"]
noncomputable def tensorDerivedCounit (A : CochainDGAlgebra.{uR, uA} R) :
    DifferentialGradedModule.Derived.Q A ⋙
        DifferentialGradedBimodule.Tensor.derivedFunctor (extension (S := S) A) ⟶
      sourceFunctor (S := S) A :=
  Functor.whiskerLeft (DifferentialGradedModule.Derived.Q A)
    (derivedIso (S := S) A).inv ≫ derivedCounit (S := S) A

/-- Relative derived tensor is left-derived ordinary base change.  No flatness of the
coefficient extension is needed for this universal property. -/
@[stacks 0BYZ "relative tensor is the left-derived base-change functor"]
theorem tensorDerived_isLeftDerived (A : CochainDGAlgebra.{uR, uA} R) :
    (DifferentialGradedBimodule.Tensor.derivedFunctor
      (extension (S := S) A)).IsLeftDerivedFunctor
        (tensorDerivedCounit (S := S) A)
        (DifferentialGradedModule.quasiIso A) := by
  exact (Functor.isLeftDerivedFunctor_iff_of_iso
    (LF := DifferentialGradedBimodule.Tensor.derivedFunctor (extension (S := S) A))
    (LF' := derivedFunctor (S := S) A)
    (α := tensorDerivedCounit (S := S) A) (α' := derivedCounit (S := S) A)
    (W := DifferentialGradedModule.quasiIso A) (derivedIso (S := S) A).symm rfl).mpr
      (inferInstance : (derivedFunctor (S := S) A).IsLeftDerivedFunctor
        (derivedCounit (S := S) A) (DifferentialGradedModule.quasiIso A))

/-- Lemma 22.33.8 (0BYZ) (3): if `A` and the underlying `R`-complex of `M` are K-flat, then
`M ⊗[R] S` represents `M ⊗_Aᴸ (A ⊗[R] S)`. -/
@[stacks 0BYZ "K-flat ordinary representative of derived base change"]
theorem representationComparison_isIso_of_isKFlat
    (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat)
    (M : DifferentialGradedModule.{uR, max uA uS} A) (hM : M.IsKFlat) :
    IsIso (representationComparison (S := S) A M) := sorry

/-- The canonical isomorphism from relative derived tensor product to the localized ordinary
base-change model under the K-flatness hypotheses. -/
@[stacks 0BYZ "K-flat derived representation isomorphism"]
noncomputable def representationIso
    (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat)
    (M : DifferentialGradedModule.{uR, max uA uS} A) (hM : M.IsKFlat) :
    (DifferentialGradedBimodule.Tensor.derivedFunctor (extension (S := S) A)).obj
        ((DifferentialGradedModule.Derived.Q A).obj
          ((DifferentialGradedModule.toK A).obj M)) ≅
      (sourceFunctor (S := S) A).obj ((DifferentialGradedModule.toK A).obj M) :=
  @asIso _ _ _ _ (representationComparison (S := S) A M)
    (representationComparison_isIso_of_isKFlat (S := S) A hA M hM)

/-- The forward map of `representationIso` is the canonical derived representation comparison. -/
@[simp, stacks 0BYZ "forward map of the K-flat derived representation isomorphism"]
theorem representationIso_hom
    (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat)
    (M : DifferentialGradedModule.{uR, max uA uS} A) (hM : M.IsKFlat) :
    (representationIso (S := S) A hA M hM).hom =
      representationComparison (S := S) A M := rfl

/-- The inverse map of `representationIso` is the canonical inverse of the representation comparison. -/
@[simp, stacks 0BYZ "inverse map of the K-flat derived representation isomorphism"]
theorem representationIso_inv
    (A : CochainDGAlgebra.{uR, uA} R) (hA : A.IsKFlat)
    (M : DifferentialGradedModule.{uR, max uA uS} A) (hM : M.IsKFlat) :
    (representationIso (S := S) A hA M hM).inv =
      @inv _ _ _ _ (representationComparison (S := S) A M)
        (representationComparison_isIso_of_isKFlat (S := S) A hA M hM) := rfl

end DifferentialGradedModule.BaseChange
