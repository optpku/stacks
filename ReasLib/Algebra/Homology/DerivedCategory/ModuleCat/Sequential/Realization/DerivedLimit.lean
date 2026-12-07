module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.DerivedLimit
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.Realization
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology

/-!
# Derived inverse limits of realized module towers

A realization of a varying-ring derived module tower has a derived inverse limit over the inverse
limit ring.  This object is a derived limit of the tower after restriction to that fixed base, so
its isomorphism class and Milnor cohomology sequence depend only on the tower.

@stack 07KZ
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem.ModuleSystem.DerivedLimit

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedTower

-- Local instance justification (defeq pin): the comparison uses the standard derived categories
-- on the varying-ring module category and on modules over the inverse-limit ring.
attribute [local instance] HasDerivedCategory.standard

variable {A : ℕ → Type u} [∀ n, CommRing (A n)]
variable {ρ : ∀ n, A (n + 1) →+* A n}

namespace Realization

/-- The ordinary limit projection, applied degreewise to a complex of varying-ring modules.
The target is written as restriction of the evaluated complex, so no derived comparison or
choice of an inverse is needed. -/
def cochainLimitProjection
    (M : CochainComplex (SequentialInverseSystem.SeqRingMod.{u, u} A ρ) ℤ) (n : ℕ) :
    ((ringedModuleInverseLimitFunctor A ρ).mapHomologicalComplex (.up ℤ)).obj M ⟶
      ((ModuleCat.restrictScalars (limitProjection A ρ n)).mapHomologicalComplex (.up ℤ)).obj
        (SequentialInverseSystem.cochainEval
          (SequentialInverseSystem.sequentialRingSystem A ρ) n M) where
  f i := limit.π (ringedModuleLimitTower A ρ (M.X i)) (op n)
  comm' i j _ := by
    exact (limMap_π ((limitTowerFunctor A ρ).map (M.d i j)) (op n)).symm

/-- Remark 15.88.6 (1): the derived inverse limit of a realization is a derived limit of the
prescribed tower after restricting every stage to the inverse-limit ring. -/
@[stacks 07KZ "(1), a realization computes the derived limit"]
theorem isDerivedLimit
    {T : DerivedTower (SequentialInverseSystem.sequentialRingSystem A ρ)}
    {K : DerivedCategory (SequentialInverseSystem.SeqRingMod.{u, u} A ρ)}
    (hK : T.Realization K) :
    Nonempty (CategoryTheory.IsDerivedLimit
      (T.restrict
        (getLimitCone (SequentialInverseSystem.sequentialRingSystem A ρ)).cone)
      ((ringedModuleDerivedInverseLimitFunctor A ρ).obj K)) := sorry

/-- Remark 15.88.6 (2): the derived inverse limits of any two realizations of the same tower are
isomorphic over the inverse-limit ring. -/
@[stacks 07KZ "(2), independence of the realization"]
theorem derivedInverseLimitIsomorphic
    {T : DerivedTower (SequentialInverseSystem.sequentialRingSystem A ρ)}
    {K L : DerivedCategory (SequentialInverseSystem.SeqRingMod.{u, u} A ρ)}
    (hK : T.Realization K) (hL : T.Realization L) :
    IsIsomorphic
      ((ringedModuleDerivedInverseLimitFunctor A ρ).obj K)
      ((ringedModuleDerivedInverseLimitFunctor A ρ).obj L) := sorry

/-- Remark 15.88.6 (3): every realization has the Milnor short exact sequence relating the
cohomology of its derived inverse limit to `lim` and `R¹ lim` of the stage cohomology.
The last equation fixes the exit map: its stage components, transported along the realization
and then the replacement augmentation, are the canonical limit projections.  The evaluated
augmentation is a quasi-isomorphism, so this characterizes the cohomology-to-limit map without
selecting an inverse through a deferred exactness proof. -/
@[stacks 07KZ "(3), Milnor cohomology short exact sequence"]
theorem cohomologyShortExact
    {T : DerivedTower (SequentialInverseSystem.sequentialRingSystem A ρ)}
    {K : DerivedCategory (SequentialInverseSystem.SeqRingMod.{u, u} A ρ)}
    (hK : T.Realization K) (p : ℤ) :
    let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
      (SequentialInverseSystem.SeqRingMod.{u, u} A ρ)).obj hK.representative
    let α : (ringedModuleInverseLimitFunctor A ρ).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ ringedModuleDerivedInverseLimitFunctor A ρ := by
      -- Both APIs retain the canonical cochain comparison unit.  The second is the
      -- presentation used by older compiled baselines of the same derived-limit owner.
      first
      | exact Functor.KInjectiveModel.unit.{u} (ringedModuleInverseLimitFunctor A ρ)
      | exact Functor.RightDerived.KInjective.unit (ringedModuleInverseLimitFunctor A ρ)
    ∃ (ι : CategoryTheory.DerivedLimit.R1
        (T.restrict
          (getLimitCone (SequentialInverseSystem.sequentialRingSystem A ρ)).cone ⋙
            DerivedCategory.homologyFunctor
              (limitModule A ρ) (p - 1)) ⟶
        (DerivedCategory.homologyFunctor
          (limitModule A ρ) p).obj
            ((ringedModuleDerivedInverseLimitFunctor A ρ).obj K))
      (π : (DerivedCategory.homologyFunctor
          (limitModule A ρ) p).obj
            ((ringedModuleDerivedInverseLimitFunctor A ρ).obj K) ⟶
        limit (T.restrict
          (getLimitCone (SequentialInverseSystem.sequentialRingSystem A ρ)).cone ⋙
            DerivedCategory.homologyFunctor
              (limitModule A ρ) p))
      (h : ι ≫ π = 0),
      (ShortComplex.mk ι π h).ShortExact ∧
        ∀ n : ℕ,
          (DerivedCategory.homologyFunctor (limitModule A ρ) p).map
              (α.app I ≫ (ringedModuleDerivedInverseLimitFunctor A ρ).map
                ((Functor.KInjectiveModel.inputAugmentationIso hK.representative).inv ≫
                  hK.objectIso.hom)) ≫
            π ≫ limit.π (T.restrict
              (getLimitCone (SequentialInverseSystem.sequentialRingSystem A ρ)).cone ⋙
                DerivedCategory.homologyFunctor (limitModule A ρ) p) (op n) ≫
            (DerivedCategory.homologyFunctor (limitModule A ρ) p).map
              ((derivedRestrictionOfScalars (limitProjection A ρ n)).map
                ((hK.stageIso n).inv ≫ DerivedCategory.Q.map
                  ((SequentialInverseSystem.cochainEvaluation
                    (SequentialInverseSystem.sequentialRingSystem A ρ) n).map
                      ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
                        (SequentialInverseSystem.SeqRingMod.{u, u} A ρ)).app
                          hK.representative)))) =
            (DerivedCategory.homologyFunctor (limitModule A ρ) p).map
              (DerivedCategory.Q.map (cochainLimitProjection I n) ≫
                (ModuleCat.restrictScalars (limitProjection A ρ n)).mapDerivedCategoryFactors.inv.app
                  (SequentialInverseSystem.cochainEval
                    (SequentialInverseSystem.sequentialRingSystem A ρ) n I)) := sorry

end Realization

end CategoryTheory.ModuleCat.DerivedTower
