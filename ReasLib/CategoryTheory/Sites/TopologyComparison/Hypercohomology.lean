module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Derived
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Preimage.Homology
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Hypercohomology under a topology comparison

The comparison-situation data and the derived inverse image are owned by the topology-comparison
leaves.  This file owns the source-facing hypercohomology consequence, so chapter files can use a
recall block without importing another chapter.
-/

open CategoryTheory CategoryTheory.Limits
open DerivedCategory
open scoped CategoryTheory CategoryTheory.GrothendieckTopology
  DerivedCategory.CohomologyIn GrothendieckTopology GrothendieckTopologyDerivedSections

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.TopologyComparison.Hypercohomology

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

section ComparisonMap

variable (hle : τ' ≤ τ) (X : C)
variable [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]

/-- Pullback of sections along the topology comparison, obtained by evaluating its sheaf
adjunction unit. No coefficient or vanishing hypothesis is needed to construct this map. -/
def sectionsPullback :
    siteAbelianSectionsFunctor (τ'.over X) (Over.mk (𝟙 X)) ⟶
      comparisonTopologyPullbackAb hle X ⋙
        siteAbelianSectionsFunctor (τ.over X) (Over.mk (𝟙 X)) where
  app F := ((comparisonTopologyAdjunction AddCommGrpCat.{max u v} hle X).unit.app F).hom.app
    (Opposite.op (Over.mk (𝟙 X)))
  naturality F G f := by
    exact congrArg (fun α => α.hom.app (Opposite.op (Over.mk (𝟙 X))))
      ((comparisonTopologyAdjunction AddCommGrpCat.{max u v} hle X).unit.naturality f)

variable [IsGrothendieckAbelian (SiteAbelianSheafCat (τ.over X))]
variable [IsGrothendieckAbelian (SiteAbelianSheafCat (τ'.over X))]

/-- The cochain comparison obtained from pullback of sections and the derived-sections unit.
This specifies the canonical comparison before localization. -/
def comparisonUnit :
    Functor.RightDerived.Cochain.toDerived
        (siteAbelianSectionsFunctor (τ'.over X) (Over.mk (𝟙 X))) ⟶
      DerivedCategory.Q ⋙ ((comparisonTopologyPullbackAb hle X).mapDerivedCategory ⋙
        RΓ[τ.over X](Over.mk (𝟙 X))) :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex (sectionsPullback hle X) (ComplexShape.up ℤ))
      DerivedCategory.Q ≫
    Functor.RightDerived.Cochain.ExactFirst.unit (comparisonTopologyPullbackAbExact hle X)
      (siteAbelianSectionsFunctor (τ.over X) (Over.mk (𝟙 X)))

/-- The canonical `RΓ_{τ'} ⟶ ε_X⁻¹ ⋙ RΓ_τ`, induced by pullback of sections and the universal
property of the total right-derived functor. This is the derived-unit/Leray comparison without
requiring a separately chosen Leray isomorphism. -/
def comparison :
    RΓ[τ'.over X](Over.mk (𝟙 X)) ⟶
      (comparisonTopologyPullbackAb hle X).mapDerivedCategory ⋙
        RΓ[τ.over X](Over.mk (𝟙 X)) := by
  -- Use the proved native universal property of the chosen total right-derived functor,
  -- rather than the legacy `Cochain.isRightDerived` proof placeholder.
  letI : (RΓ[τ'.over X](Over.mk (𝟙 X))).IsRightDerivedFunctor
      (Functor.RightDerived.Cochain.unit
        (siteAbelianSectionsFunctor (τ'.over X) (Over.mk (𝟙 X))))
      (HomologicalComplex.quasiIso (SiteAbelianSheafCat (τ'.over X)) (ComplexShape.up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit _ _ _
  exact (RΓ[τ'.over X](Over.mk (𝟙 X))).rightDerivedDesc
    (Functor.RightDerived.Cochain.unit
      (siteAbelianSectionsFunctor (τ'.over X) (Over.mk (𝟙 X))))
    (HomologicalComplex.quasiIso (SiteAbelianSheafCat (τ'.over X)) (ComplexShape.up ℤ))
    _ (comparisonUnit hle X)

/-- The canonical comparison factors the cochain-level pullback of sections. -/
theorem comparison_fac :
    Functor.RightDerived.Cochain.unit
        (siteAbelianSectionsFunctor (τ'.over X) (Over.mk (𝟙 X))) ≫
      Functor.whiskerLeft DerivedCategory.Q (comparison hle X) = comparisonUnit hle X := by
  exact (RΓ[τ'.over X](Over.mk (𝟙 X))).rightDerived_fac _ _ _ _

/-- The canonical topology-comparison map on degree-`n` hypercohomology. -/
def comparisonMap (L : DerivedCategory (SiteAbelianSheafCat (τ'.over X))) (n : ℤ) :
    (homologyFunctor AddCommGrpCat.{max u v} n).obj
        ((RΓ[τ'.over X](Over.mk (𝟙 X))).obj L) ⟶
      (homologyFunctor AddCommGrpCat.{max u v} n).obj
        ((RΓ[τ.over X](Over.mk (𝟙 X))).obj
          ((comparisonTopologyPullbackAb hle X).mapDerivedCategory.obj L)) :=
  (homologyFunctor AddCommGrpCat.{max u v} n).map ((comparison hle X).app L)

end ComparisonMap

section

variable (hle : τ' ≤ τ)
variable (P : MorphismProperty C)
variable (A' : ∀ X : C,
  ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))

variable [∀ X : C, HasWeakSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasExt (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C,
  HasInjectiveResolutions (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ.over X))]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ'.over X))]

/-- Lemma 21.30.4 (0EZB): in a topology-comparison situation, `(V_n)` and the source
cohomology range make the canonical degree-`n` hypercohomology comparison invertible. The
negative-degree and `A'_X` hypotheses are kept in their source-facing form; downstream users may package them with
`DerivedCategory.IsGE` and `CohomologyIn` when that is more convenient.
-/
@[stacks 0EZB]
theorem comparisonMap_isIso_of_conditionV
    (h : Situation τ τ' P A')
    (n : ℕ)
    (hVn : h.LocalVanishing n)
    (X : C)
    (L : DerivedCategory (SiteAbelianSheafCat (τ'.over X)))
    (hLneg : ∀ i : ℤ, i < 0 → IsZero ((homologyFunctor _ i).obj L))
    (hLA' : ∀ i : ℕ, i ≤ n → A' X ((homologyFunctor _ (i : ℤ)).obj L)) :
    IsIso (comparisonMap hle X L (n : ℤ)) := sorry

/-- Lemma 21.30.4 (0EZB): in a topology-comparison situation, `(V_n)` and the source
cohomology range identify degree-`n` hypercohomology on the coarser site with the degree-`n`
hypercohomology after the canonical inverse image to the finer site.  The negative-degree and
`A'_X` hypotheses are kept in their source-facing form; downstream users may package them with
`DerivedCategory.IsGE` and `CohomologyIn` when that is more convenient.
-/
@[stacks 0EZB "objectwise view"]
theorem isomorphic_of_conditionV
    (h : Situation τ τ' P A')
    (n : ℕ)
    (hVn : h.LocalVanishing n)
    (X : C)
    (L : DerivedCategory (SiteAbelianSheafCat (τ'.over X)))
    (hLneg : ∀ i : ℤ, i < 0 → IsZero ((homologyFunctor _ i).obj L))
    (hLA' : ∀ i : ℕ, i ≤ n → A' X ((homologyFunctor _ (i : ℤ)).obj L)) :
    IsIsomorphic
      ((homologyFunctor AddCommGrpCat.{max u v} (n : ℤ)).obj
        ((RΓ[τ'.over X](Over.mk (𝟙 X))).obj L))
      ((homologyFunctor AddCommGrpCat.{max u v} (n : ℤ)).obj
        ((RΓ[τ.over X](Over.mk (𝟙 X))).obj
          (((ε[hle]_(X)⁻¹).mapDerivedCategory).obj L))) := by
  letI := comparisonMap_isIso_of_conditionV hle P A' h n hVn X L hLneg hLA'
  exact ⟨asIso (comparisonMap hle X L (n : ℤ))⟩

end

section Degreewise

variable (hle : τ' ≤ τ)
variable (P : MorphismProperty C)
variable (A' : ∀ X : C,
  ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))
variable [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasExt (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C, HasExt (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]

/-- Lemma 21.30.10 (0EZH) (1): with the all-degree vanishing certificate from 0EZF, the canonical
coarse-to-fine cohomology map for a selected coefficient sheaf is invertible in every degree. -/
@[stacks 0EZH "(1)"]
theorem pullbackMap_isIso_of_mem
    (h : Situation τ τ' P A')
    (hV : Situation.AllVanishing h)
    (X : C)
    (F' : Sheaf (τ'.over X) AddCommGrpCat.{max u v})
    (hF' : A' X F')
    (n : ℕ) :
    IsIso (Cohomology.pullbackMap hle X F' n) := sorry

/-- The objectwise `IsIsomorphic` view of `pullbackMap_isIso_of_mem`, retaining the same vanishing
certificate as the canonical map statement. -/
@[stacks 0EZH "(1), objectwise view"]
theorem cohomology_isomorphic_of_mem
    (h : Situation τ τ' P A')
    (hV : Situation.AllVanishing h)
    (X : C)
    (F' : Sheaf (τ'.over X) AddCommGrpCat.{max u v})
    (hF' : A' X F')
    (n : ℕ) :
    IsIsomorphic
      ((Sheaf.functorH (τ'.over X) n).obj F')
      ((Sheaf.functorH (τ.over X) n).obj
        ((comparisonTopologyPullbackAb hle X).obj F')) := sorry

end Degreewise

section Plus

variable (hle : τ' ≤ τ)
variable (P : MorphismProperty C)
variable (A' : ∀ X : C,
  ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))
variable [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasExt (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C,
  HasInjectiveResolutions (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
variable [∀ {X Y : C} (f : X ⟶ Y),
  Functor.Additive
    ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{max u v}
      (τ'.over X) (τ'.over Y))]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ.over X))]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ'.over X))]

/-- Lemma 21.30.10 (0EZH) (2): with the all-degree vanishing certificate from 0EZF, bounded-below
selected complexes have an invertible canonical hypercohomology comparison in every integer
degree. -/
@[stacks 0EZH "(2)"]
theorem comparisonMap_isIso_of_plus
    (h : Situation τ τ' P A')
    (hV : Situation.AllVanishing h)
    (X : C)
    (K' : D⁺[A' X])
    (n : ℤ) :
    IsIso (comparisonMap hle X ((Plus.CohomologyIn.ambient (A' X)).obj K') n) := sorry

/-- Lemma 21.30.10 (0EZH) (2): with the all-degree vanishing certificate from 0EZF, bounded-below
selected complexes have the same hypercohomology in every integer degree after the canonical
inverse image. -/
@[stacks 0EZH "(2), objectwise view"]
theorem hypercohomology_isomorphic_of_plus
    (h : Situation τ τ' P A')
    (hV : Situation.AllVanishing h)
    (X : C)
    (K' : D⁺[A' X])
    (n : ℤ) :
    IsIsomorphic
      ((homologyFunctor AddCommGrpCat.{max u v} n).obj
        ((RΓ[τ'.over X](Over.mk (𝟙 X))).obj
          ((Plus.CohomologyIn.ambient (A' X)).obj K')))
      ((homologyFunctor AddCommGrpCat.{max u v} n).obj
        ((RΓ[τ.over X](Over.mk (𝟙 X))).obj
            ((comparisonTopologyPullbackAb hle X).mapDerivedCategory.obj
            ((Plus.CohomologyIn.ambient (A' X)).obj K')))) := by
  letI := comparisonMap_isIso_of_plus hle P A' h hV X K' n
  exact ⟨asIso (comparisonMap hle X ((Plus.CohomologyIn.ambient (A' X)).obj K') n)⟩

end Plus

end CategoryTheory.GrothendieckTopology.TopologyComparison.Hypercohomology
