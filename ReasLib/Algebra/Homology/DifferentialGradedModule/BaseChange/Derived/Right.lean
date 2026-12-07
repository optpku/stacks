module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.Basic
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Ulift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.KInjective
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Right
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Right-Derived Base Change

This leaf owns the total right derived functor of ordinary ground-ring base change and its
canonical comparison with the left-derived model.
-/

@[expose] public section

noncomputable section

universe uR uS uA

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.BaseChange

variable {R : Type uR} {S : Type uS} [CommRing R]

/-- Restriction does not change the underlying complexes or their homology maps. -/
private theorem quasiIso_restrict_iff
    {B : CochainDGAlgebra.{uR, uS} R} {A : CochainDGAlgebra.{uR, uA} R}
    (φ : CochainDGAlgebra.Hom A B)
    {X Y : K R (DifferentialGradedModule.{uR, max uA uS} B)} (s : X ⟶ Y) :
    DifferentialGradedModule.quasiIso A (φ.restrictDgFunctor.mapK.map s) ↔
      DifferentialGradedModule.quasiIso B s := by
  have h (n : ℤ) : Homotopy.homologyMap (φ.restrictDgFunctor.mapK.map s) n =
      Homotopy.homologyMap s n := by
    induction s using Quotient.inductionOn with
    | h s => rfl
  constructor <;> intro hs n
  · rw [← h n]
    exact hs n
  · rw [h n]
    exact hs n

/-- The specified resolution at the common module universe. Only scalar carriers are raised;
restriction along the explicit up/down maps leaves the module carriers unchanged. -/
def rightResolution (S : Type uS) (A : CochainDGAlgebra.{uR, uA} R) :
    K R (DifferentialGradedModule.{uR, max uA uS} A) ⥤
      K R (DifferentialGradedModule.{uR, max uA uS} A) :=
  (CochainDGAlgebra.down.{uR, uA, uS} A).restrictDgFunctor.mapK ⋙
    PropertyI.Resolution.homotopyResolution (CochainDGAlgebra.ulift.{uR, uA, uS} A) ⋙
      (CochainDGAlgebra.up.{uR, uA, uS} A).restrictDgFunctor.mapK

/-- Raising and lowering the scalar action fixes the original homotopy-class map. -/
theorem restrict_up_down_map (A : CochainDGAlgebra.{uR, uA} R)
    {X Y : K R (DifferentialGradedModule.{uR, max uA uS} A)} (s : X ⟶ Y) :
    (CochainDGAlgebra.up.{uR, uA, uS} A).restrictDgFunctor.mapK.map
      ((CochainDGAlgebra.down.{uR, uA, uS} A).restrictDgFunctor.mapK.map s) = s := by
  induction s using Quotient.inductionOn with
  | h s => rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified augmentation, restricted back to the original scalar algebra. -/
def rightResolutionUnit (A : CochainDGAlgebra.{uR, uA} R) :
    𝟭 (K R (DifferentialGradedModule.{uR, max uA uS} A)) ⟶ rightResolution (S := S) A where
  app X := (CochainDGAlgebra.up.{uR, uA, uS} A).restrictDgFunctor.mapK.map
    ((PropertyI.Resolution.homotopyAugmentation
      (CochainDGAlgebra.ulift.{uR, uA, uS} A)).app
        ((CochainDGAlgebra.down.{uR, uA, uS} A).restrictDgFunctor.mapK.obj X))
  naturality X Y s := by
    rcases X with ⟨M⟩
    rcases Y with ⟨N⟩
    have h := congrArg
      (CochainDGAlgebra.up.{uR, uA, uS} A).restrictDgFunctor.mapK.map
      ((PropertyI.Resolution.homotopyAugmentation
        (CochainDGAlgebra.ulift.{uR, uA, uS} A)).naturality
          ((CochainDGAlgebra.down.{uR, uA, uS} A).restrictDgFunctor.mapK.map s))
    rw [Functor.map_comp, Functor.map_comp, Functor.id_map, restrict_up_down_map] at h
    exact h

/-- The actual augmentation is a quasi-isomorphism at the independent carrier universes. -/
theorem rightResolutionUnit_quasiIso (A : CochainDGAlgebra.{uR, uA} R)
    (X : K R (DifferentialGradedModule.{uR, max uA uS} A)) :
    DifferentialGradedModule.quasiIso A ((rightResolutionUnit (S := S) A).app X) :=
  (quasiIso_restrict_iff _ _).mpr
    (PropertyI.Resolution.homotopyAugmentation_quasiIso _ _)

/-- The actual resolved maps over quasi-isomorphisms are homotopy equivalences. -/
theorem rightResolution_inverts (A : CochainDGAlgebra.{uR, uA} R) :
    (DifferentialGradedModule.quasiIso A).IsInvertedBy (rightResolution (S := S) A) := by
  intro X Y s hs
  have hUs := (quasiIso_restrict_iff
    (CochainDGAlgebra.down.{uR, uA, uS} A) s).mpr hs
  letI := PropertyI.Resolution.homotopyResolution_inverts _ _ hUs
  exact Functor.map_isIso (CochainDGAlgebra.up.{uR, uA, uS} A).restrictDgFunctor.mapK _

variable [CommRing S] [Algebra R S]

/-- Ordinary base change of the specified resolution, before localization. -/
def rightResolvedSource (A : CochainDGAlgebra.{uR, uA} R) :=
  rightResolution (S := S) A ⋙ sourceFunctor (S := S) A

/-- Resolving first makes ordinary base change invert quasi-isomorphisms. -/
theorem rightResolvedSource_inverts (A : CochainDGAlgebra.{uR, uA} R) :
    (DifferentialGradedModule.quasiIso A).IsInvertedBy (rightResolvedSource (S := S) A) := by
  intro X Y s hs
  letI := rightResolution_inverts (S := S) A s hs
  exact Functor.map_isIso (sourceFunctor (S := S) A) _

/-- The total right derived functor is the localization of the actual resolved source. -/
@[stacks 0BYZ "right-derived ground-ring base change for differential graded modules"]
def rightDerivedFunctor (A : CochainDGAlgebra.{uR, uA} R) :
    CategoryTheory.Functor (DifferentialGradedModule.Derived.Category.{uR, max uA uS} A)
      (DifferentialGradedModule.Derived.Category.{uR, max uA uS} (algebra (S := S) A)) :=
  Localization.lift (rightResolvedSource (S := S) A) (rightResolvedSource_inverts (S := S) A)
    (DifferentialGradedModule.Derived.Q A)

/-- The factorization identifies the derived value with ordinary base change of the specified
resolution. -/
def rightDerivedFactors (A : CochainDGAlgebra.{uR, uA} R) :
    DifferentialGradedModule.Derived.Q A ⋙ rightDerivedFunctor (S := S) A ≅
      rightResolvedSource (S := S) A :=
  Localization.fac (rightResolvedSource (S := S) A) (rightResolvedSource_inverts (S := S) A)
    (DifferentialGradedModule.Derived.Q A)

/-- The unit applies ordinary base change to the actual augmentation and then uses the
localization factorization. -/
@[stacks 0BYZ "ordinary-to-right-derived base-change unit"]
def rightDerivedUnit (A : CochainDGAlgebra.{uR, uA} R) :
    sourceFunctor (S := S) A ⟶
      DifferentialGradedModule.Derived.Q A ⋙ rightDerivedFunctor (S := S) A :=
  (Functor.leftUnitor (sourceFunctor (S := S) A)).inv ≫
    Functor.whiskerRight (rightResolutionUnit (S := S) A) (sourceFunctor (S := S) A) ≫
      (rightDerivedFactors (S := S) A).inv

/-- The specified localization model and augmentation satisfy the right-derived universal
property. The unresolved obligation is a proposition about these fixed data. -/
theorem rightDerivedFunctor_universal (A : CochainDGAlgebra.{uR, uA} R) :
    (rightDerivedFunctor (S := S) A).IsRightDerivedFunctor
      (rightDerivedUnit (S := S) A) (DifferentialGradedModule.quasiIso A) := sorry

/-- The canonical ground-ring base-change model with its unit is a total right derived functor. -/
instance rightDerivedFunctor_isRightDerived (A : CochainDGAlgebra.{uR, uA} R) :
    (rightDerivedFunctor (S := S) A).IsRightDerivedFunctor
      (rightDerivedUnit (S := S) A) (DifferentialGradedModule.quasiIso A) :=
  rightDerivedFunctor_universal (S := S) A

/-- Existence follows from the displayed model, rather than supplying data for its definition. -/
instance hasRightDerivedFunctor (A : CochainDGAlgebra.{uR, uA} R) :
    (sourceFunctor (S := S) A).HasRightDerivedFunctor
      (DifferentialGradedModule.quasiIso A) :=
  Functor.HasRightDerivedFunctor.mk' (rightDerivedFunctor (S := S) A)
    (rightDerivedUnit (S := S) A)

/-- The canonical comparison from left-derived to right-derived ordinary base change.  It is
the unique descent of the composite of the left-derived counit and right-derived unit. -/
@[stacks 0BYZ "left-to-right derived base-change comparison"]
noncomputable def leftRightComparison (A : CochainDGAlgebra.{uR, uA} R) :
    derivedFunctor (S := S) A ⟶ rightDerivedFunctor (S := S) A :=
  (Localization.whiskeringLeftFunctor'
    (DifferentialGradedModule.Derived.Q A) (DifferentialGradedModule.quasiIso A)
    (DifferentialGradedModule.Derived.Category.{uR, max uA uS} (algebra (S := S) A))).preimage
      (derivedCounit (S := S) A ≫ rightDerivedUnit (S := S) A)

/-- Precomposing the left-to-right comparison with localization recovers the composite of the
canonical left-derived counit and right-derived unit. -/
theorem whiskerLeft_leftRightComparison (A : CochainDGAlgebra.{uR, uA} R) :
    Functor.whiskerLeft (DifferentialGradedModule.Derived.Q A)
        (leftRightComparison (S := S) A) =
      derivedCounit (S := S) A ≫ rightDerivedUnit (S := S) A := by
  exact Functor.map_preimage
    (Localization.whiskeringLeftFunctor'
      (DifferentialGradedModule.Derived.Q A) (DifferentialGradedModule.quasiIso A)
      (DifferentialGradedModule.Derived.Category.{uR, max uA uS} (algebra (S := S) A)))
    (derivedCounit (S := S) A ≫ rightDerivedUnit (S := S) A)

end DifferentialGradedModule.BaseChange
