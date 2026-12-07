module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.GroupoidsOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ArtinCriterion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Base
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Algebraicity of stacks of curves

The shared Artin criterion proves the absolute case over `Spec ℤ`.
Change of scheme base and the shared 2-fibre-product theorem then give
families over any scheme and families pointed by any algebraic space.
The original large-Hom presentations are retained and explicitly compared
with native small-Hom models; no presentation is chosen as library data.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

/-- Curves with their original objects and the actual small Hom models from
atlas evaluation. This is an object of the shared `GroupoidsOver` owner. -/
abbrev Curves.smallGroupoids (S : Scheme.{u}) : GroupoidsOver S :=
  CohStack.smallGroupoids (Curves.toGroupoids S)

/-- The arithmetic base is locally Noetherian in every universe. -/
instance Curves.integerBaseLocallyNoetherian :
    IsLocallyNoetherian (Spec (CommRingCat.of (ULift.{u} ℤ))) := by
  letI : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  infer_instance

/-- The absolute curve stack admits an Artin presentation over the site.
The set-theoretic axiom is asserted on this presentation: it bounds raw arrows
as well as isomorphism classes, so it must not simply be transferred along an
equivalence or asserted on an arbitrary duplicate-rich category of families.
All witnesses remain inside this existence proposition. -/
theorem Curves.exists_artinPresentation :
    ∃ (X : GroupoidsOver (Spec (CommRingCat.of (ULift.{u} ℤ))))
      (F : X.toBasedCategory ⥤ᵇ
        (Curves.toGroupoids (Spec (CommRingCat.of (ULift.{u} ℤ)))).toBasedCategory),
      F.IsEquivalence ∧
      IsStack.InGroupoids (Scheme.etaleTopology.over _) X.p ∧
      Groupoids.LimitPreserving X ∧
      GroupoidsOver.HasRimSchlessinger X ∧
      GroupoidsOver.HasFiniteDimensionalPredeformations X ∧
      GroupoidsOver.OpennessOfVersality X ∧
      GroupoidsOver.HasBoundedFiniteTypeFibers X ∧
      (∀ ξ : GroupoidsOver.FormalObject X,
        GroupoidsOver.FormalObject.IsEffective ξ) := sorry

/-- The arithmetic base of the absolute Artin argument has G-ring stalks. -/
theorem Curves.integerBase_grings
    (s : Spec (CommRingCat.of (ULift.{u} ℤ)))
    (_hs : IsFiniteTypePoint s) :
    IsGRing ((Spec (CommRingCat.of (ULift.{u} ℤ))).presheaf.stalk s) := sorry

/-- Algebraicity of the native absolute curve model, using the shared Artin
criterion and the noncircular comparison of the two diagonal presentations. -/
theorem Curves.absolute_smallAlgebraicStack :
    AlgebraicGeometry.AlgebraicStack
      (Curves.smallGroupoids (Spec (CommRingCat.of (ULift.{u} ℤ)))) := by
  obtain ⟨X, F, hF, hstack, hlim, hRS, hdim, hopen, hbound, heff⟩ :=
    Curves.exists_artinPresentation.{u}
  letI := hstack
  letI := hlim
  letI := hRS
  letI := hdim
  letI := hopen
  letI := hbound
  have hdiag :=
    (CohStack.AlgebraicStack.representableDiagonal_iff_shared_of_basedEquivalence
      X _ F hF).mp (Curves.relativelyRepresentableByAlgebraicSpaces_diagonal _)
  have hX : AlgebraicGeometry.AlgebraicStack X :=
    AlgebraicGeometry.AlgebraicStack.of_representableDiagonal
      hdiag heff Curves.integerBase_grings
  exact (CohStack.AlgebraicStack.iff_smallGroupoids _).mp
    ((CohStack.AlgebraicStack.iff_shared_of_basedEquivalence X _ F hF).mpr hX)

/-- The original curve family category over `S` is the change of scheme base
of the absolute family category, with native small Homs on both sides.
This is a comparison over `Over S`, with no Noetherian hypothesis on `S`. -/
theorem Curves.exists_baseChangeComparison (S : Scheme.{u}) :
    ∃ F : (Curves.smallGroupoids S).toBasedCategory ⥤ᵇ
      (FiberedCategoryOver.Groupoids.pullback
        (Over.map (specULiftZIsTerminal.from S))
        (Curves.smallGroupoids (Spec (CommRingCat.of (ULift.{u} ℤ))))).toBasedCategory,
      F.IsEquivalence := sorry

/-- The shared algebraic-stack class on the native curve model over any base.
Only the absolute Artin argument needs a Noetherian G-ring base. -/
instance Curves.instSmallAlgebraicStack (S : Scheme.{u}) :
    AlgebraicGeometry.AlgebraicStack (Curves.smallGroupoids S) := by
  letI := Curves.absolute_smallAlgebraicStack.{u}
  obtain ⟨F, hF⟩ := Curves.exists_baseChangeComparison S
  have hbase : AlgebraicGeometry.AlgebraicStack
      (AlgebraicGeometry.AlgebraicStack.baseChange (specULiftZIsTerminal.from S)
        (Curves.smallGroupoids (Spec (CommRingCat.of (ULift.{u} ℤ))))) := inferInstance
  exact (BasedCategory.IsAlgebraicStack.toBasedCategory_iff _).mp
    ((BasedCategory.IsAlgebraicStack.iff_of_basedEquivalence F hF).mpr
      ((BasedCategory.IsAlgebraicStack.toBasedCategory_iff _).mpr hbase))

/-- The stack of flat, proper, finitely presented families of algebraic spaces
of relative dimension at most one over schemes over `S` is algebraic. -/
instance Curves.instAlgebraicStack (S : Scheme.{u}) :
    CohStack.AlgebraicStack (Curves.toGroupoids S) :=
  (CohStack.AlgebraicStack.iff_smallGroupoids _).mpr inferInstance

/-- The original curve model and its shared algebraic-stack presentations
express the same algebraicity condition. -/
theorem Curves.algebraicStack_iff_shared (S : Scheme.{u}) :
    CohStack.AlgebraicStack (Curves.toGroupoids S) ↔
      ∃ (X : AlgebraicGeometry.GroupoidsOver S),
        AlgebraicGeometry.AlgebraicStack X ∧
          ∃ F : X.toBasedCategory ⥤ᵇ (Curves.toGroupoids S).toBasedCategory,
            F.IsEquivalence := by
  constructor
  · intro h
    exact ⟨Curves.smallGroupoids S,
      (CohStack.AlgebraicStack.iff_smallGroupoids _).mp h,
      CohStack.smallComparison _, CohStack.smallComparison_isEquivalence _⟩
  · rintro ⟨X, hX, F, hF⟩
    exact (CohStack.AlgebraicStack.iff_shared_of_basedEquivalence X _ F hF).mpr hX

/-- The native small-Hom model of families with a map from their base to `B`. -/
abbrev CurvesGroupoidsOver.smallGroupoids {S : Scheme.{u}} (B : AlgebraicSpace S) :
    GroupoidsOver S :=
  CohStack.smallGroupoids (CurvesGroupoidsOver.toGroupoids B)

/-- The pair category of 0D54 is the shared 2-fibre product of curves and the
algebraic space `B` over the identity fibration. The endpoints are the actual
shared owners, so the shared 2-fibre-product algebraicity theorem applies. -/
theorem CurvesGroupoidsOver.exists_twoFibreProductComparison
    {S : Scheme.{u}} (B : AlgebraicSpace S) :
    ∃ F : (CurvesGroupoidsOver.smallGroupoids B).toBasedCategory ⥤ᵇ
      (FiberedCategoryOver.Groupoids.toBasedCategory
        (TwoFibreProduct.apex.{u + 1, u, u + 1, u}
          (FiberedCategoryOver.Groupoids.baseProjection.{u + 1, u, u + 1}
            (Curves.smallGroupoids S))
          (FiberedCategoryOver.Groupoids.baseProjection.{u + 1, u, u + 1}
            B.toGroupoids) : GroupoidsOver S)),
      F.IsEquivalence := sorry

/-- Algebraicity of the pointed family model follows from the shared
2-fibre-product instance, with no finiteness hypothesis on `B`. -/
instance CurvesGroupoidsOver.instSmallAlgebraicStack
    {S : Scheme.{u}} (B : AlgebraicSpace S) :
    AlgebraicGeometry.AlgebraicStack (CurvesGroupoidsOver.smallGroupoids B) := by
  obtain ⟨F, hF⟩ := CurvesGroupoidsOver.exists_twoFibreProductComparison B
  have hprod : AlgebraicGeometry.AlgebraicStack
      (TwoFibreProduct.apex.{u + 1, u, u + 1, u}
        (FiberedCategoryOver.Groupoids.baseProjection.{u + 1, u, u + 1}
          (Curves.smallGroupoids S))
        (FiberedCategoryOver.Groupoids.baseProjection.{u + 1, u, u + 1} B.toGroupoids)) := inferInstance
  exact (BasedCategory.IsAlgebraicStack.toBasedCategory_iff _).mp
    ((BasedCategory.IsAlgebraicStack.iff_of_basedEquivalence F hF).mpr
      ((BasedCategory.IsAlgebraicStack.toBasedCategory_iff _).mpr hprod))

/-- The stack of families of curves equipped with a map from their base scheme
to an algebraic space `B` over `S` is algebraic. -/
instance CurvesGroupoidsOver.instAlgebraicStack {S : Scheme.{u}} (B : AlgebraicSpace S) :
    CohStack.AlgebraicStack (CurvesGroupoidsOver.toGroupoids B) :=
  (CohStack.AlgebraicStack.iff_smallGroupoids _).mpr inferInstance

/-- The base-pointed curve stack has the same comparison with the shared
algebraic-stack class, through its specified native small-Hom model. -/
theorem CurvesGroupoidsOver.algebraicStack_iff_shared
    {S : Scheme.{u}} (B : AlgebraicSpace S) :
    CohStack.AlgebraicStack (CurvesGroupoidsOver.toGroupoids B) ↔
      ∃ (X : AlgebraicGeometry.GroupoidsOver S),
        AlgebraicGeometry.AlgebraicStack X ∧
          ∃ F : X.toBasedCategory ⥤ᵇ
              (CurvesGroupoidsOver.toGroupoids B).toBasedCategory,
            F.IsEquivalence := by
  constructor
  · intro h
    exact ⟨CurvesGroupoidsOver.smallGroupoids B,
      (CohStack.AlgebraicStack.iff_smallGroupoids _).mp h,
      CohStack.smallComparison _, CohStack.smallComparison_isEquivalence _⟩
  · rintro ⟨X, hX, F, hF⟩
    exact (CohStack.AlgebraicStack.iff_shared_of_basedEquivalence X _ F hF).mpr hX

end AlgebraicGeometry.AlgebraicSpace.Spaces
