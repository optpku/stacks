module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Functor
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Invariant

@[expose] public section

/-!
# Sequential Derived Limits in Grothendieck Abelian Categories

This leaf constructs the standard stagewise pro-invariant derived-limit model
under Grothendieck and exact-countable-product hypotheses.
@stack 07KX
@stack 0CQD
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe w wA wSys u v

namespace CategoryTheory.DerivedLimit

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

section Projection

variable (A) [HasLimitsOfShape ℕᵒᵖ A]
variable [(lim : SequentialInverseSystem A ⥤ A).Additive] [HasDerivedFunctor A]

/-- The canonical map from derived inverse limit to stage `n`, obtained by extending the
ordinary limit projection through the total right-derived universal property. -/
noncomputable def towerProjection (n : ℕ) : functor A ⟶ Stage.derivedEvaluation A n :=
  Functor.RightDerived.Homotopy.cochainExtensionDesc
    (lim : SequentialInverseSystem A ⥤ A) (Stage.derivedEvaluation A n)
    (Functor.whiskerRight
      (NatTrans.mapHomologicalComplex (lim.π (Opposite.op n)) (ComplexShape.up ℤ))
      DerivedCategory.Q ≫ Stage.unit A n)

/-- On cochain representatives, the canonical stage map is the ordinary termwise limit
projection, followed by the comparison for exact stage evaluation. In particular this fixes
its normalization on complexes with limit-acyclic terms. -/
theorem towerProjection_cochain_fac (n : ℕ)
    (M : CochainComplex (SequentialInverseSystem A) ℤ) :
    (Functor.RightDerived.Homotopy.cochainUnit
      (lim : SequentialInverseSystem A ⥤ A)).app M ≫
        (towerProjection A n).app (DerivedCategory.Q.obj M) =
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex (lim.π (Opposite.op n))
          (ComplexShape.up ℤ)).app M) ≫ (Stage.unit A n).app M := by
  exact congrArg (fun τ => τ.app M)
    (Functor.RightDerived.Homotopy.cochainExtensionDesc_fac
      (lim : SequentialInverseSystem A ⥤ A) (Stage.derivedEvaluation A n)
      (Functor.whiskerRight
        (NatTrans.mapHomologicalComplex (lim.π (Opposite.op n)) (ComplexShape.up ℤ))
        DerivedCategory.Q ≫ Stage.unit A n))

end Projection

/-- Lemma 15.87.9 (07KX), in Grothendieck-category form: total right derived inverse limit is
a derived limit of the stagewise evaluation tower with its canonical stage maps. The equations
with all product projections prescribe the first map of the Milnor triangle. -/
@[stacks 07KX, stacks 0CQD, stacks 08U1 "stagewise inverse-limit model"]
theorem isDerivedLimit_of_tower
    [IsGrothendieckAbelian.{w} A]
    [IsGrothendieckAbelian.{w} (SequentialInverseSystem A)]
    [HasLimitsOfShape ℕᵒᵖ A]
    [HasCountableProducts A] [CountableAB4Star A]
    [PreservesLimitsOfShape (Discrete ℕ) (lim : SequentialInverseSystem A ⥤ A)]
    (K : DerivedCategory (SequentialInverseSystem A)) :
    ∃ h : IsDerivedLimit (Stage.tower K) ((functor A).obj K),
      ∀ n : ℕ, h.stageProjection n = (towerProjection A n).app K := sorry

/-- Forgetting the prescribed first map recovers the existence of derived-limit data. -/
theorem isDerivedLimit_of_tower_nonempty
    [IsGrothendieckAbelian.{w} A]
    [IsGrothendieckAbelian.{w} (SequentialInverseSystem A)]
    [HasLimitsOfShape ℕᵒᵖ A]
    [HasCountableProducts A] [CountableAB4Star A]
    [PreservesLimitsOfShape (Discrete ℕ) (lim : SequentialInverseSystem A ⥤ A)]
    (K : DerivedCategory (SequentialInverseSystem A)) :
    Nonempty (IsDerivedLimit (Stage.tower K) ((functor A).obj K)) := by
  obtain ⟨h, _⟩ := isDerivedLimit_of_tower K
  exact ⟨h⟩

namespace Pro.Invariant

/-- Grothendieck hypotheses provide the standard stagewise
pro-isomorphism-invariant model of derived sequential inverse limit. -/
@[stacks 07KX, stacks 0CQD, stacks 08U1 "Grothendieck model for derived sequential limits"]
instance ofGrothendieck
    [HasLimitsOfShape ℕᵒᵖ A]
    [(lim : SequentialInverseSystem A ⥤ A).Additive]
    [HasDerivedFunctor A]
    [IsGrothendieckAbelian.{w} A]
    [IsGrothendieckAbelian.{w} (SequentialInverseSystem A)]
    [HasCountableProducts A] [CountableAB4Star A]
    [PreservesLimitsOfShape (Discrete ℕ) (lim : SequentialInverseSystem A ⥤ A)] :
    Pro.Invariant A := sorry

end Pro.Invariant

end CategoryTheory.DerivedLimit
