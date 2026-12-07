module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.PrincipalCohomology
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.KoszulLimit
public import ReasLib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
public import ReasLib.CategoryTheory.Linear.PrincipalPower.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal derived-completion cohomology diagram

This file names the seven objects and the comparison diagram that relate ordinary principal-adic
completion of cohomology to cohomology of principal derived completion.  The four exact sequences
are retained as `ShortComplex` data, while the two derived-limit error terms are connected by the
bottom isomorphism from the source diagram.

The tower index is zero-based: stage `n` uses the two-term Koszul complex on `f ^ (n + 1)`.

@stack 0H32
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem

universe u

-- Local instance justification (defeq pin): use the standard derived-category model uniformly
-- in the completion, tensor-product, and cohomology objects below.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram

variable {A : Type u} [CommRing A]

/-- Degree-`p` cohomology on `D(A)`. -/
@[stacks 0H32 "principal completion cohomology functor"]
abbrev homology (p : ℤ) :
    DerivedCategory (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} A) p

/-- The inverse system `K ⊗ᴸ_A K(A; f ^ (n + 1))`. -/
@[stacks 0H32 "principal Koszul tensor tower"]
abbrev koszulTensorSystem (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    SequentialInverseSystem (DerivedCategory (ModuleCat.{u} A)) :=
  KoszulComplex.PowerTower.derivedSystem (fun _ : Fin 1 ↦ f) ⋙
    DerivedCategory.derivedTensorProduct K

/-- The ordinary `f`-adic completion of `H^p(K)`, presented as a quotient-system limit. -/
@[stacks 0H32 "comparison diagram top-left object"]
abbrev topLeft (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.{u} A :=
  limit (ModuleCat.PrincipalPower.quotientSystem f ((homology p).obj K))

/-- The limit of the degree-`p` cohomology system of the principal Koszul tensor tower. -/
@[stacks 0H32 "comparison diagram top-middle object"]
abbrev topMiddle (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.{u} A :=
  limit (koszulTensorSystem f K ⋙ homology p)

/-- Degree-zero cohomology of the derived completion of `H^p(K)[0]`. -/
@[stacks 0H32 "comparison diagram middle-left object"]
abbrev middleLeft (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.{u} A :=
  PrincipalCompletion.moduleHomology f ((homology p).obj K) 0

/-- Degree-`p` cohomology of the principal derived completion of `K`. -/
@[stacks 0H32 "comparison diagram middle-middle object"]
abbrev middleMiddle (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.{u} A :=
  (homology p).obj
    (DerivedCategory.derivedCompletionOf (principalIdeal f) (principalIdeal_fg f) K)

/-- The principal Tate module of `H^(p+1)(K)`, shared by the top and middle rows. -/
@[stacks 0H32 "comparison diagram right object"]
abbrev right (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.{u} A :=
  ModuleCat.PrincipalPower.tateModule f ((homology (p + 1)).obj K)

/-- The first derived limit of the principal-power torsion system of `H^p(K)`. -/
@[stacks 0H32 "comparison diagram bottom-left object"]
abbrev bottomLeft (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.{u} A :=
  firstDerivedLimit (ModuleCat.PrincipalPower.torsionSystem f ((homology p).obj K))

/-- The first derived limit of `H^(p-1)` of the principal Koszul tensor tower. -/
@[stacks 0H32 "comparison diagram bottom-middle object"]
abbrev bottomMiddle (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.{u} A :=
  firstDerivedLimit (koszulTensorSystem f K ⋙ homology (p - 1))

namespace Canonical

open CategoryTheory.Pretriangulated

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Each actual Koszul tensor stage is killed homotopically by a power of `f`, hence complete.
No derived-limit or comparison-diagram witness is selected here. -/
theorem koszulStage_isDerivedComplete (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (n : ℕ) :
    ((koszulTensorSystem f K).obj (Opposite.op n)).IsDerivedCompleteWithRespectTo
      (principalIdeal f) := sorry

/-- The canonical projection from the selected completion to an actual Koszul tensor stage,
obtained by extending its specified Koszul unit. -/
def completionToStage (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    DerivedCategory.derivedCompletionOf.{u, u} (principalIdeal f) (principalIdeal_fg f) K ⟶
      (koszulTensorSystem f K).obj (Opposite.op n) :=
  DerivedCategory.DerivedCompletion.lift.{u, u} (principalIdeal f) (principalIdeal_fg f)
    (koszulStage_isDerivedComplete f K n) (KoszulLimit.toStage (fun _ : Fin 1 => f) K n)

/-- The completion projection is normalized by the actual Koszul unit. -/
@[reassoc]
theorem unit_completionToStage (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    DerivedCategory.toDerivedCompletion.{u, u} (principalIdeal f) (principalIdeal_fg f) K ≫
        completionToStage f K n = KoszulLimit.toStage (fun _ : Fin 1 => f) K n :=
  DerivedCategory.DerivedCompletion.toDerivedCompletion_comp_lift _ _ _ _

/-- The extended Koszul units are compatible with the powered transitions. -/
@[reassoc]
theorem completionToStage_step (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    completionToStage f K (n + 1) ≫ (koszulTensorSystem f K).stepMap n =
      completionToStage f K n := by
  apply PrincipalCompletion.completion_hom_ext f (koszulStage_isDerivedComplete f K n)
  rw [← Category.assoc, unit_completionToStage, unit_completionToStage]
  exact KoszulLimit.toStage_comp_stepMap (fun _ : Fin 1 => f) K n

/-- The upper map in the middle column: cohomology of the canonical stage projections. -/
def middleTopMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    middleMiddle f K p ⟶ topMiddle f K p :=
  limit.lift _ {
    pt := middleMiddle f K p
    π := NatTrans.ofOpSequence (G := koszulTensorSystem f K ⋙ homology p)
      (fun n => (homology p).map (completionToStage f K n)) (by
      intro n
      change (𝟙 _ ≫ (homology p).map (completionToStage f K n)) =
        (homology p).map (completionToStage f K (n + 1)) ≫
          (homology p).map ((koszulTensorSystem f K).stepMap n)
      rw [Category.id_comp, ← Functor.map_comp, completionToStage_step]) }

/-- The middle-column comparison is characterized by its stage projections. -/
@[reassoc]
theorem middleTopMap_π (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) (n : ℕ) :
    middleTopMap f K p ≫ limit.π (koszulTensorSystem f K ⋙ homology p) (Opposite.op n) =
      (homology p).map (completionToStage f K n) := by
  apply limit.lift_π

/-- The upper map in the left column, induced by the concrete quotient-stage projections. -/
def leftTopMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    middleLeft f K p ⟶ topLeft f K p :=
  PrincipalCompletion.toOrdinaryCompletion f ((homology p).obj K)

/-- Calculation rule for the upper left-column arrow. -/
@[reassoc]
theorem leftTopMap_π (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) (n : ℕ) :
    leftTopMap f K p ≫
        limit.π (ModuleCat.PrincipalPower.quotientSystem f ((homology p).obj K))
          (Opposite.op n) =
      PrincipalCompletion.homologyToQuotientStage f ((homology p).obj K) n :=
  PrincipalCompletion.toOrdinaryCompletion_π f ((homology p).obj K) n

/-- Any Milnor presentation whose projections are the prescribed completion lifts gives
exactly the canonical upper middle-column arrow. This interface does not choose a presentation. -/
theorem middleTopMap_eq_milnor (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ)
    (h : IsDerivedLimit (koszulTensorSystem f K)
      (DerivedCategory.derivedCompletionOf.{u, u} (principalIdeal f) (principalIdeal_fg f) K))
    (hh : ∀ n, h.stageProjection n = completionToStage f K n) :
    middleTopMap f K p = h.cohomologyToLimit p := by
  apply limit.hom_ext
  intro n
  rw [middleTopMap_π, IsDerivedLimit.cohomologyToLimit_π, hh]

/-- The Koszul unit on cohomology kills the `(n+1)`st principal-power submodule. -/
theorem submodule_le_ker_toStage (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) (n : ℕ) :
    ModuleCat.PrincipalPower.submodule f ((homology p).obj K) (n + 1) ≤
      LinearMap.ker ((homology p).map
        (KoszulLimit.toStage (fun _ : Fin 1 => f) K n)).hom := sorry

/-- The canonical stage map in the top row is the quotient descent of the Koszul unit. -/
def quotientToStage (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) (n : ℕ) :
    ModuleCat.PrincipalPower.quotientStage f ((homology p).obj K) n ⟶
      (homology p).obj ((koszulTensorSystem f K).obj (Opposite.op n)) :=
  ModuleCat.ofHom <|
    (ModuleCat.PrincipalPower.submodule f ((homology p).obj K) (n + 1)).liftQ
      ((homology p).map (KoszulLimit.toStage (fun _ : Fin 1 => f) K n)).hom
      (submodule_le_ker_toStage f K p n)

/-- Calculation on quotient representatives fixes the top-row stage map. -/
@[reassoc]
theorem quotientProjection_quotientToStage (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) (n : ℕ) :
    PrincipalCompletion.quotientProjection f ((homology p).obj K) n ≫
        quotientToStage f K p n =
      (homology p).map (KoszulLimit.toStage (fun _ : Fin 1 => f) K n) := by
  ext x
  rfl

/-- The quotient-descended units commute with the powered Koszul transitions. -/
@[reassoc]
theorem quotientToStage_step (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ)
    (n : ℕ) :
    ModuleCat.PrincipalPower.quotientStep f ((homology p).obj K) n ≫
        quotientToStage f K p n =
      quotientToStage f K p (n + 1) ≫
        (homology p).map ((koszulTensorSystem f K).stepMap n) := by
  haveI : Epi (PrincipalCompletion.quotientProjection f ((homology p).obj K) (n + 1)) :=
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  apply (cancel_epi (PrincipalCompletion.quotientProjection f ((homology p).obj K) (n + 1))).1
  rw [← Category.assoc, PrincipalCompletion.quotientProjection_step,
    quotientProjection_quotientToStage, ← Category.assoc, quotientProjection_quotientToStage,
    ← Functor.map_comp, KoszulLimit.toStage_comp_stepMap]

/-- The morphism of inverse systems whose components are the quotient-descended Koszul units. -/
def quotientToKoszulSystem (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ModuleCat.PrincipalPower.quotientSystem f ((homology p).obj K) ⟶
      koszulTensorSystem f K ⋙ homology p :=
  NatTrans.ofOpSequence (quotientToStage f K p) (by
    intro n
    simpa only [ModuleCat.PrincipalPower.quotientSystem,
      Functor.ofOpSequence_map_homOfLE_succ, Functor.comp_map]
      using quotientToStage_step f K p n)

/-- The first map of the top row, induced by the actual quotient-to-Koszul tower morphism. -/
def topLeftMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    topLeft f K p ⟶ topMiddle f K p :=
  limMap (quotientToKoszulSystem f K p)

/-- The first top-row map is computed by the quotient descent at every stage. -/
@[reassoc]
theorem topLeftMap_π (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) (n : ℕ) :
    topLeftMap f K p ≫ limit.π (koszulTensorSystem f K ⋙ homology p) (Opposite.op n) =
      limit.π (ModuleCat.PrincipalPower.quotientSystem f ((homology p).obj K))
        (Opposite.op n) ≫ quotientToStage f K p n := by
  apply limit.lift_π

namespace MilnorModel

/-- The strict tensor tower underlying the actual principal Koszul tensor tower. -/
abbrev system (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ) :=
  KoszulComplex.PowerTower.cochainSystem (fun _ : Fin 1 => f) ⋙
    CategoryTheory.MonoidalCategory.tensorRight K.as.obj

/-- The specified derived-tensor counit compares each actual stage with its strict model. -/
def stageComparison (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    (koszulTensorSystem f K).obj (Opposite.op n) ⟶
      DerivedCategory.Q.obj ((system f K).obj (Opposite.op n)) :=
  (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (KoszulComplex.PowerTower.derivedStage (fun _ : Fin 1 => f) n) K).hom ≫
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
      (KoszulComplex.PowerTower.cochainStage (fun _ : Fin 1 => f) n) K.as.obj

/-- The powered Koszul complex is bounded finite free, so the specified tensor counit is an
isomorphism, without a flatness hypothesis on `K`. -/
theorem stageComparison_isIso (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    IsIso (stageComparison f K n) := sorry

/-- The concrete mapping-cocone model of the principal Koszul homotopy limit. -/
abbrev obj (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Q.obj (CochainComplex.mappingCocone (system f K).milnorDifferenceMap)

/-- The actual Milnor triangle on the localized termwise product. Its product object is
specified before localization, so no derived-category product object is selected from a
product-existence theorem. -/
def triangle (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    Triangle (DerivedCategory (ModuleCat.{u} A)) :=
  (DerivedCategory.Q : CochainComplex (ModuleCat.{u} A) ℤ ⥤
    DerivedCategory (ModuleCat.{u} A)).mapTriangle.obj
      (CochainComplex.mappingCocone.triangle (system f K).milnorDifferenceMap)

/-- The actual localized mapping-cocone triangle is distinguished. -/
theorem triangle_distinguished (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    triangle f K ∈ distTriang _ := by
  exact DerivedCategory.mappingCocone_triangle_distinguished (system f K).milnorDifferenceMap

/-- The specified tensor counits commute with the powered Koszul transitions. -/
theorem stageComparison_step (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    (koszulTensorSystem f K).stepMap n ≫ stageComparison f K n =
      stageComparison f K (n + 1) ≫
        DerivedCategory.Q.map ((system f K).stepMap n) := sorry

/-- The actual tensor counits form the comparison of the actual and strict Koszul towers. -/
def systemComparison (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    koszulTensorSystem f K ⟶ system f K ⋙ DerivedCategory.Q :=
  NatTrans.ofOpSequence (stageComparison f K) (by
    intro n
    exact stageComparison_step f K n)

/-- The actual cochain unit from the regular single complex to a principal Koszul stage. -/
def cochainUnit (f : A) (n : ℕ) :
    (CochainComplex.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj (ModuleCat.of A A) ⟶
      KoszulComplex.PowerTower.cochainStage (fun _ : Fin 1 => f) n :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
    (ModuleCat.of A A) (0 : ℕ) (0 : ℤ) rfl).inv ≫
    KoszulComplex.PowerTower.Fin.unitComponent (fun _ : Fin 1 => f) n

/-- The strict Koszul unit tensored with the underlying complex of `K`. -/
def toStage (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    K.as.obj ⟶ (system f K).obj (Opposite.op n) :=
  (HomologicalComplex.leftUnitor K.as.obj).inv ≫
    HomologicalComplex.tensorHom (cochainUnit f n) (𝟙 K.as.obj)

/-- The concrete principal cochain units commute with adjacent power transitions. -/
theorem cochainUnit_step (f : A) (n : ℕ) :
    cochainUnit f (n + 1) ≫
      KoszulComplex.PowerTower.cochainStep (fun _ : Fin 1 => f) n = cochainUnit f n := by
  simpa only [cochainUnit, Category.assoc, Category.id_comp] using
    congrArg (fun g =>
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
        (ModuleCat.of A A) (0 : ℕ) (0 : ℤ) rfl).inv ≫ g)
      (KoszulComplex.PowerTower.Fin.unitComponent_naturality (fun _ : Fin 1 => f) n).symm

set_option maxHeartbeats 800000 in
/-- The strict tensor units form a cone over the actual powered tower. -/
theorem toStage_step (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    toStage f K (n + 1) ≫ (system f K).stepMap n = toStage f K n := by
  let M : CochainComplex (ModuleCat.{u} A) ℤ := K.as.obj
  let T : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
    CategoryTheory.MonoidalCategory.tensorRight M
  change ((HomologicalComplex.leftUnitor M).inv ≫ T.map (cochainUnit f (n + 1))) ≫
      T.map ((KoszulComplex.PowerTower.cochainSystem (fun _ : Fin 1 => f)).stepMap n) =
    (HomologicalComplex.leftUnitor M).inv ≫ T.map (cochainUnit f n)
  rw [KoszulComplex.PowerTower.cochainSystem_stepMap, Category.assoc,
    ← Functor.map_comp, cochainUnit_step]

/-- The strict compatible unit cone is killed by the Milnor difference. -/
theorem unit_difference (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    Pi.lift (toStage f K) ≫ (system f K).milnorDifferenceMap = 0 := by
  apply Pi.hom_ext
  intro n
  simp only [SequentialInverseSystem.milnorDifferenceMap, Preadditive.comp_sub,
    Category.comp_id, Preadditive.sub_comp, Category.assoc, Pi.map'_comp_π, Pi.lift_π, Limits.zero_comp]
  rw [sub_eq_zero, ← Category.assoc, Pi.lift_π]
  exact (toStage_step f K n).symm

/-- The actual model unit is the mapping-cocone lift of the strict Koszul unit cone. -/
def unit (f : A) (K : DerivedCategory (ModuleCat.{u} A)) : K ⟶ obj f K :=
  DerivedCategory.Q.map (CochainComplex.mappingCocone.lift (system f K).milnorDifferenceMap
    (Pi.lift (toStage f K)) 0 (by rw [unit_difference]; simp))

/-- The principal Koszul homotopy-limit model is derived complete. -/
theorem obj_isDerivedComplete (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    (obj f K).IsDerivedCompleteWithRespectTo (principalIdeal f) := sorry

/-- Extend the actual model unit through the selected completion reflector. -/
def completionComparison (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    DerivedCategory.derivedCompletionOf.{u, u} (principalIdeal f) (principalIdeal_fg f) K ⟶ obj f K :=
  DerivedCategory.DerivedCompletion.lift.{u, u} (principalIdeal f) (principalIdeal_fg f)
    (obj_isDerivedComplete f K) (unit f K)

/-- The specified completion comparison extends the actual strict mapping-cocone unit. -/
@[reassoc]
theorem unit_completionComparison (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    DerivedCategory.toDerivedCompletion.{u, u} (principalIdeal f) (principalIdeal_fg f) K ≫
      completionComparison f K = unit f K :=
  DerivedCategory.DerivedCompletion.toDerivedCompletion_comp_lift _ _ _ _

/-- The specified unit-preserving completion comparison is invertible. This is a D1
obligation on one fixed morphism, not an isomorphism-existence assertion. -/
theorem completionComparison_isIso (f : A) (K : DerivedCategory (ModuleCat.{u} A)) :
    IsIso (completionComparison f K) := sorry

/-- The actual Milnor connecting homomorphism on the product of preceding strict-stage
cohomologies. Only the specified homology-product comparison is inverted. -/
def connectingFromProduct (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    ∏ᶜ SequentialInverseSystem.family (system f K ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ⟶
      (homology p).obj (obj f K) :=
  inv (DerivedCategory.Product.homologyProductComparison (p - 1) (system f K).family) ≫
    DerivedCategory.HomologySequence.δ (triangle f K) (p - 1) p (by omega)

/-- The specified homology-product comparison intertwines the two actual Milnor differences. -/
theorem homologyProductComparison_difference (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) :
    (homology (p - 1)).map (DerivedCategory.Q.map (system f K).milnorDifferenceMap) ≫
        DerivedCategory.Product.homologyProductComparison (p - 1) (system f K).family =
      DerivedCategory.Product.homologyProductComparison (p - 1) (system f K).family ≫
        SequentialInverseSystem.milnorDifferenceMap
          (system f K ⋙ DerivedCategory.Q ⋙ homology (p - 1)) := by
  let H := homology (A := A) (p - 1)
  let S := system f K
  let T : SequentialInverseSystem (ModuleCat.{u} A) := S ⋙ DerivedCategory.Q ⋙ H
  let e : H.obj (DerivedCategory.Q.obj (∏ᶜ S.family)) ⟶ ∏ᶜ T.family :=
    DerivedCategory.Product.homologyProductComparison (p - 1) S.family
  have heπ (n : ℕ) :
      e ≫ Pi.π T.family n =
        H.map (DerivedCategory.Q.map (Pi.π S.family n)) := by
    apply Pi.lift_π
  change H.map (DerivedCategory.Q.map S.milnorDifferenceMap) ≫ e = e ≫ T.milnorDifferenceMap
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, heπ, ← Functor.map_comp, ← Functor.map_comp,
    SequentialInverseSystem.milnorDifferenceMap_comp_π,
    Functor.map_sub, Functor.map_sub, Functor.map_comp, Functor.map_comp,
    Category.assoc, SequentialInverseSystem.milnorDifferenceMap_comp_π,
    Preadditive.comp_sub, heπ, ← Category.assoc, heπ]
  rfl

/-- Naturality of the specified homology-product comparison makes the connecting map kill
the cohomological Milnor difference. -/
theorem difference_connectingFromProduct (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) :
    SequentialInverseSystem.milnorDifferenceMap
        (system f K ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ≫
      connectingFromProduct f K p = 0 := by
  let e := DerivedCategory.Product.homologyProductComparison (p - 1) (system f K).family
  have hd := homologyProductComparison_difference f K p
  change (homology (p - 1)).map
      (DerivedCategory.Q.map (system f K).milnorDifferenceMap) ≫ e =
    e ≫ SequentialInverseSystem.milnorDifferenceMap
      (system f K ⋙ DerivedCategory.Q ⋙ homology (p - 1)) at hd
  apply (cancel_epi e).1
  dsimp only [connectingFromProduct]
  rw [Limits.comp_zero, ← Category.assoc, ← hd, Category.assoc,
    IsIso.hom_inv_id_assoc]
  exact DerivedCategory.HomologySequence.comp_δ (triangle f K)
    (triangle_distinguished f K) (p - 1) p (by omega)

/-- Descend the actual connecting homomorphism through the concrete Milnor cokernel. -/
def fromFirstDerivedLimit (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    firstDerivedLimit (system f K ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ⟶
      (homology p).obj (obj f K) :=
  cokernel.desc _ (connectingFromProduct f K p) (difference_connectingFromProduct f K p)

/-- The lower Milnor edge is computed on the quotient from the product. -/
@[reassoc]
theorem fromFirstDerivedLimit_π (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    DerivedLimit.R1.π (system f K ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ≫
        fromFirstDerivedLimit f K p = connectingFromProduct f K p := by
  apply cokernel.π_desc

end MilnorModel

/-- The lower middle-column arrow is the actual Milnor connecting homomorphism of the
strict product model, transported by the specified tensor counits and completion comparison. -/
def middleBottomMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    bottomMiddle f K p ⟶ middleMiddle f K p :=
  letI := MilnorModel.completionComparison_isIso f K
  firstDerivedLimitMap
      (Functor.whiskerRight (MilnorModel.systemComparison f K) (homology (p - 1))) ≫
    MilnorModel.fromFirstDerivedLimit f K p ≫
      (homology p).map (inv (MilnorModel.completionComparison f K))

/-- The boundary of the actual principal Koszul tensor stage. The shift comparison and the
regular-module action are the canonical derived-tensor ones. -/
def stageBoundary (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    (koszulTensorSystem f K).obj (Opposite.op n) ⟶ K⟦(1 : ℤ)⟧ :=
  letI := derivedTensorProduct_commShift K
  (DerivedCategory.derivedTensorProduct K).map
      (KoszulComplex.PowerTower.Principal.derivedBoundary f n) ≫
    ((DerivedCategory.derivedTensorProduct K).commShiftIso (1 : ℤ)).hom.app
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj (ModuleCat.of A A)) ≫
    (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
      (ModuleCat.DerivedAction.fixedRightActionIso K).hom

/-- The principal Koszul cone triangle, with both maps explicitly specified. -/
def stageTriangle (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (n : ℕ) :
    Triangle (DerivedCategory (ModuleCat.{u} A)) :=
  Triangle.mk (f ^ (n + 1) • 𝟙 K)
    (KoszulLimit.toStage (fun _ : Fin 1 => f) K n) (stageBoundary f K n)

/-- The specified principal Koszul maps give the cone triangle of multiplication by
`f ^ (n+1)`. In particular the chosen sign is compatible with the Koszul unit. -/
theorem stageTriangle_distinguished (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (n : ℕ) : stageTriangle f K n ∈ distTriang _ := sorry

/-- The stage connecting homomorphism, with mathlib's cone sign from `derivedBoundary`. -/
def stageConnecting (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) (n : ℕ) :
    (homology p).obj ((koszulTensorSystem f K).obj (Opposite.op n)) ⟶
      (homology (p + 1)).obj K :=
  DerivedCategory.HomologySequence.δ (stageTriangle f K n) p (p + 1) rfl

/-- The Koszul connecting map lands in the prescribed power-torsion submodule. -/
theorem stageConnecting_mem_torsion (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) (n : ℕ)
    (x : (homology p).obj ((koszulTensorSystem f K).obj (Opposite.op n))) :
    stageConnecting f K p n x ∈
      ModuleCat.PrincipalPower.torsionSubmodule f ((homology (p + 1)).obj K) (n + 1) := by
  have h := DerivedCategory.HomologySequence.δ_comp (stageTriangle f K n)
    (stageTriangle_distinguished f K n) p (p + 1) rfl
  change stageConnecting f K p n ≫
    (homology (p + 1)).map (f ^ (n + 1) • 𝟙 K) = 0 at h
  rw [Functor.map_smul, Functor.map_id] at h
  change f ^ (n + 1) • stageConnecting f K p n x = 0
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- Restrict the actual connecting map to its concrete torsion codomain. -/
def stageToTorsion (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) (n : ℕ) :
    (homology p).obj ((koszulTensorSystem f K).obj (Opposite.op n)) ⟶
      ModuleCat.PrincipalPower.torsionStage f ((homology (p + 1)).obj K) n :=
  ModuleCat.ofHom <| LinearMap.codRestrict
    (ModuleCat.PrincipalPower.torsionSubmodule f ((homology (p + 1)).obj K) (n + 1))
    (stageConnecting f K p n).hom (stageConnecting_mem_torsion f K p n)

/-- The underlying element of the torsion-valued map is the actual connecting homomorphism. -/
@[simp]
theorem stageToTorsion_val (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) (n : ℕ)
    (x : (homology p).obj ((koszulTensorSystem f K).obj (Opposite.op n))) :
    (stageToTorsion f K p n x).val = stageConnecting f K p n x := rfl

/-- Principal Koszul connecting homomorphisms respect the multiplication-by-`f` torsion tower. -/
theorem stageToTorsion_step (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) (n : ℕ) :
    (homology p).map ((koszulTensorSystem f K).stepMap n) ≫ stageToTorsion f K p n =
      stageToTorsion f K p (n + 1) ≫
        ModuleCat.PrincipalPower.torsionStep f ((homology (p + 1)).obj K) n := sorry

/-- The actual Koszul connecting homomorphisms define a morphism to the torsion tower. -/
def toTorsionSystem (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    koszulTensorSystem f K ⋙ homology p ⟶
      ModuleCat.PrincipalPower.torsionSystem f ((homology (p + 1)).obj K) :=
  NatTrans.ofOpSequence (stageToTorsion f K p) (by
    intro n
    simpa only [Functor.comp_map, ModuleCat.PrincipalPower.torsionSystem,
      Functor.ofOpSequence_map_homOfLE_succ] using stageToTorsion_step f K p n)

/-- The second top-row map is the inverse-limit map of the actual connecting homomorphisms. -/
def topRightMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    topMiddle f K p ⟶ right f K p :=
  limMap (toTorsionSystem f K p)

/-- Computation of the top-right map on each Tate-module projection. -/
@[reassoc]
theorem topRightMap_π (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) (n : ℕ) :
    topRightMap f K p ≫ limit.π
        (ModuleCat.PrincipalPower.torsionSystem f ((homology (p + 1)).obj K))
          (Opposite.op n) =
      limit.π (koszulTensorSystem f K ⋙ homology p) (Opposite.op n) ≫
        stageToTorsion f K p n := by
  apply limit.lift_π

/-- The second middle-row map, using the canonical Milnor edge and actual Koszul boundary. -/
def middleRightMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    middleMiddle f K p ⟶ right f K p :=
  middleTopMap f K p ≫ topRightMap f K p

/-- The upper right square commutes with the identity of the shared Tate module. -/
theorem rightTopSquare (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    CommSq (middleRightMap f K p) (middleTopMap f K p)
      (𝟙 (right f K p)) (topRightMap f K p) := by
  constructor
  simp [middleRightMap]

/-- The error-term comparison in the direction specified directly by the connecting maps. -/
def errorTermMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    bottomMiddle f K p ⟶ bottomLeft f K p := by
  simpa only [sub_add_cancel] using
    firstDerivedLimitMap (toTorsionSystem f K (p - 1))

/-- The quotient part of the stage short exact sequence has surjective transitions, so its
first derived limit vanishes and the specified error-term map is invertible. -/
theorem errorTermMap_isIso (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    IsIso (errorTermMap f K p) := sorry

/-- The bottom isomorphism is the unique inverse of the specified error-term comparison.
Its use of a named invertibility theorem is the D1 inverse obligation. -/
def bottomIso (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    bottomLeft f K p ≅ bottomMiddle f K p :=
  letI := errorTermMap_isIso f K p
  (asIso (errorTermMap f K p)).symm

/-- The inverse direction of the bottom isomorphism is the actual first-derived-limit map. -/
@[simp]
theorem bottomIso_inv (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    (bottomIso f K p).inv = errorTermMap f K p := rfl

/-- Identify the target of the module Koszul connecting map using the canonical
cohomology isomorphism for a module placed in degree zero. -/
def moduleConnecting (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    (homology (-1)).obj ((koszulTensorSystem f
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)).obj
        (Opposite.op n)) ⟶ M :=
  stageConnecting f ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)
      (-1) n ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app M

/-- The module identification preserves the prescribed power-torsion submodule. -/
theorem moduleConnecting_mem_torsion (f : A) (M : ModuleCat.{u} A) (n : ℕ)
    (x : (homology (-1)).obj ((koszulTensorSystem f
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)).obj
        (Opposite.op n))) :
    moduleConnecting f M n x ∈ ModuleCat.PrincipalPower.torsionSubmodule f M (n + 1) := by
  have hx := stageConnecting_mem_torsion f
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M) (-1) n x
  change f ^ (n + 1) •
    (stageConnecting f ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)
      (-1) n x) = 0 at hx
  change f ^ (n + 1) • ((DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleCat.{u} A) 0).hom.app M).hom
      (stageConnecting f ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)
        (-1) n x) = 0
  rw [← map_smul, hx, map_zero]

/-- The concrete torsion-valued module connecting map. -/
def moduleToTorsionStage (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    (homology (-1)).obj ((koszulTensorSystem f
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)).obj
        (Opposite.op n)) ⟶ ModuleCat.PrincipalPower.torsionStage f M n :=
  ModuleCat.ofHom <| LinearMap.codRestrict
    (ModuleCat.PrincipalPower.torsionSubmodule f M (n + 1))
    (moduleConnecting f M n).hom (moduleConnecting_mem_torsion f M n)

/-- Module Koszul connecting maps commute with the power-torsion transitions. -/
theorem moduleToTorsionStage_step (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    (homology (-1)).map ((koszulTensorSystem f
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)).stepMap n) ≫
        moduleToTorsionStage f M n =
      moduleToTorsionStage f M (n + 1) ≫ ModuleCat.PrincipalPower.torsionStep f M n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let S := (DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app M
  have hx := congrArg (fun a => (a x).val) (stageToTorsion_step f S (-1) n)
  change stageConnecting f S (-1) n
      ((homology (-1)).map ((koszulTensorSystem f S).stepMap n) x) =
    f • stageConnecting f S (-1) (n + 1) x at hx
  change e.hom (stageConnecting f S (-1) n
      ((homology (-1)).map ((koszulTensorSystem f S).stepMap n) x)) =
    f • e.hom (stageConnecting f S (-1) (n + 1) x)
  rw [← map_smul]
  exact congrArg e.hom hx

/-- The canonical comparison of module Koszul degree-minus-one cohomology with the
concrete power-torsion tower. -/
def moduleTorsionComparison (f : A) (M : ModuleCat.{u} A) :
    koszulTensorSystem f ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M) ⋙
        homology (-1) ⟶ ModuleCat.PrincipalPower.torsionSystem f M :=
  NatTrans.ofOpSequence (moduleToTorsionStage f M) (by
    intro n
    simpa only [Functor.comp_map, ModuleCat.PrincipalPower.torsionSystem,
      Functor.ofOpSequence_map_homOfLE_succ] using moduleToTorsionStage_step f M n)

/-- For a module in degree zero the specified connecting comparison is an isomorphism
of towers. -/
theorem moduleTorsionComparison_isIso (f : A) (M : ModuleCat.{u} A) :
    IsIso (moduleTorsionComparison f M) := sorry

/-- The lower left-column map comes from the module's actual Milnor connecting map,
after the unique inverse of its specified torsion comparison. -/
def leftBottomMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    bottomLeft f K p ⟶ middleLeft f K p :=
  let M := (homology p).obj K
  letI := moduleTorsionComparison_isIso f M
  firstDerivedLimitMap (inv (moduleTorsionComparison f M)) ≫
    middleBottomMap f ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M) 0

namespace Truncation

/-- The actual canonical truncation used in the source construction of the middle-left map. -/
abbrev complex (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ := CochainComplex.truncLE K.as.obj p

/-- Cycles in the top degree map to cohomology, with the standard localization comparison. -/
def projectionComponent (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    (complex K p).X p ⟶ (homology p).obj K :=
  (CochainComplex.truncLEXIsoCycles K.as.obj p).hom ≫ K.as.obj.homologyπ p ≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) p).inv.app K.as.obj

/-- The top-degree projection kills boundaries. -/
theorem differential_projectionComponent (K : DerivedCategory (ModuleCat.{u} A))
    (p i : ℤ) (hi : (ComplexShape.up ℤ).Rel i p) :
    (complex K p).d i p ≫ projectionComponent K p = 0 := sorry

/-- The canonical projection `τ≤p K → H^p(K)[-p]`, constructed on the actual complex. -/
def projection (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    complex K p ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) p).obj
      ((homology p).obj K) :=
  HomologicalComplex.mkHomToSingle (projectionComponent K p)
    (differential_projectionComponent K p)

/-- Shifted completed modules remain complete. This property is used only to extend the
specified shifted completion unit. -/
theorem shiftedModule_isDerivedComplete (f : A) (M : ModuleCat.{u} A) (p : ℤ) :
    ((PrincipalCompletion.ofModule f M)⟦(-p)⟧).IsDerivedCompleteWithRespectTo
      (principalIdeal f) := by
  intro g hg E
  let F := (ModuleCat.restrictScalars (algebraMap A (Localization.Away g))).mapDerivedCategory
  let L := PrincipalCompletion.ofModule f M
  haveI : Subsingleton (F.obj (E⟦p⟧) ⟶ L) :=
    DerivedCategory.derivedCompletionOf_isDerivedComplete
      (principalIdeal f) (principalIdeal_fg f)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M) g hg (E⟦p⟧)
  let t : (F.obj E ⟶ L⟦(-p)⟧) → (F.obj (E⟦p⟧) ⟶ L) := fun a =>
    (F.commShiftIso p).hom.app E ≫ (shiftFunctor _ p).map a ≫
      (shiftNegShift L p).hom
  apply Function.Injective.subsingleton (f := t)
  intro a b hab
  apply (shiftFunctor _ p).map_injective
  apply (cancel_epi ((F.commShiftIso p).hom.app E)).1
  apply (cancel_mono (shiftNegShift L p).hom).1
  simpa only [t, Category.assoc] using hab

/-- Extend the shifted module-completion unit through completion in degree `p`. -/
def shiftedModuleComparison (f : A) (M : ModuleCat.{u} A) (p : ℤ) :
    DerivedCategory.derivedCompletionOf.{u, u} (principalIdeal f) (principalIdeal_fg f)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) p).obj M) ⟶
      (PrincipalCompletion.ofModule f M)⟦(-p)⟧ :=
  DerivedCategory.DerivedCompletion.lift.{u, u} (principalIdeal f) (principalIdeal_fg f)
    (shiftedModule_isDerivedComplete f M p)
    (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso (-p) p 0 (by omega)).inv.app M ≫
      (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-p)).map
        (DerivedCategory.toDerivedCompletion.{u, u} (principalIdeal f) (principalIdeal_fg f)
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)))

/-- The specified comparison `H^p((τ≤p K)^∧) → H^0(H^p(K)^∧)`, induced by the
truncation projection and the shifted completion unit. -/
def comparison (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    (homology p).obj (DerivedCategory.derivedCompletionOf.{u, u} (principalIdeal f) (principalIdeal_fg f)
        (DerivedCategory.Q.obj (complex K p))) ⟶ middleLeft f K p :=
  by
    let M := (homology p).obj K
    let q : DerivedCategory.Q.obj (complex K p) ⟶
        (PrincipalCompletion.ofModule f M)⟦(-p)⟧ :=
      DerivedCategory.Q.map (projection K p) ≫
        ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso (-p) p 0 (by omega)).inv.app M ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-p)).map
          (DerivedCategory.toDerivedCompletion.{u, u} (principalIdeal f) (principalIdeal_fg f)
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M))
    let c : DerivedCategory.derivedCompletionOf.{u, u} (principalIdeal f) (principalIdeal_fg f)
        (DerivedCategory.Q.obj (complex K p)) ⟶ (PrincipalCompletion.ofModule f M)⟦(-p)⟧ :=
      DerivedCategory.DerivedCompletion.lift.{u, u} (principalIdeal f) (principalIdeal_fg f)
        (shiftedModule_isDerivedComplete f M p) q
    exact (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftMap c p 0 (by omega)

/-- Principal completion has cohomological amplitude `[-1,0]`; hence the specified
truncation comparison is invertible in the top degree. -/
theorem comparison_isIso (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    IsIso (comparison f K p) := sorry

end Truncation

/-- The first middle-row arrow is completion of `τ≤p K → K`, preceded by the unique
inverse of the specified truncation comparison. -/
def middleLeftMap (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    middleLeft f K p ⟶ middleMiddle f K p :=
  letI := Truncation.comparison_isIso f K p
  inv (Truncation.comparison f K p) ≫
    (homology p).map
      ((DerivedCategory.derivedCompletion.{u, u} (principalIdeal f) (principalIdeal_fg f)).map
        (DerivedCategory.Q.map (CochainComplex.ιTruncLE K.as.obj p)))

/-- The middle-left map recovers the completion of the actual truncation inclusion. -/
@[reassoc]
theorem truncationComparison_middleLeftMap (f : A) (K : DerivedCategory (ModuleCat.{u} A))
    (p : ℤ) :
    Truncation.comparison f K p ≫ middleLeftMap f K p =
      (homology p).map
        ((DerivedCategory.derivedCompletion.{u, u} (principalIdeal f) (principalIdeal_fg f)).map
          (DerivedCategory.Q.map (CochainComplex.ιTruncLE K.as.obj p))) := by
  letI := Truncation.comparison_isIso f K p
  simp only [middleLeftMap, IsIso.hom_inv_id_assoc]

/-- The upper left square compares the actual truncation, quotient and Milnor maps. -/
theorem leftTopSquare (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    CommSq (middleLeftMap f K p) (leftTopMap f K p)
      (middleTopMap f K p) (topLeftMap f K p) := sorry

/-- The bottom square compares the actual two Milnor connecting maps through the specified
error-term isomorphism. -/
theorem bottomSquare (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    CommSq (bottomIso f K p).hom (leftBottomMap f K p)
      (middleBottomMap f K p) (middleLeftMap f K p) := sorry

end Canonical

/-- The comparison diagram for principal derived completion in one cohomological degree. -/
@[stacks 0H32 "principal derived-completion cohomology comparison diagram"]
structure Comparison (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) where
  /-- The first map in the top row. -/
  topLeftMap : topLeft f K p ⟶ topMiddle f K p
  /-- The second map in the top row. -/
  topRightMap : topMiddle f K p ⟶ right f K p
  /-- The top-row composite vanishes. -/
  topRowZero : topLeftMap ≫ topRightMap = 0
  /-- The first map in the middle row. -/
  middleLeftMap : middleLeft f K p ⟶ middleMiddle f K p
  /-- The second map in the middle row. -/
  middleRightMap : middleMiddle f K p ⟶ right f K p
  /-- The middle-row composite vanishes. -/
  middleRowZero : middleLeftMap ≫ middleRightMap = 0
  /-- The lower map in the left column. -/
  leftBottomMap : bottomLeft f K p ⟶ middleLeft f K p
  /-- The upper map in the left column. -/
  leftTopMap : middleLeft f K p ⟶ topLeft f K p
  /-- The left-column composite vanishes. -/
  leftColumnZero : leftBottomMap ≫ leftTopMap = 0
  /-- The lower map in the middle column. -/
  middleBottomMap : bottomMiddle f K p ⟶ middleMiddle f K p
  /-- The upper map in the middle column. -/
  middleTopMap : middleMiddle f K p ⟶ topMiddle f K p
  /-- The middle-column composite vanishes. -/
  middleColumnZero : middleBottomMap ≫ middleTopMap = 0
  /-- The bottom comparison between the two first-derived-limit terms. -/
  bottomIso : bottomLeft f K p ≅ bottomMiddle f K p
  /-- The morphism from the middle short exact row to the top short exact row. -/
  middleToTop :
    ShortComplex.mk middleLeftMap middleRightMap middleRowZero ⟶
      ShortComplex.mk topLeftMap topRightMap topRowZero
  /-- The left component of `middleToTop` is the upper left-column map. -/
  middleToTopLeft : middleToTop.τ₁ = leftTopMap
  /-- The middle component of `middleToTop` is the upper middle-column map. -/
  middleToTopMiddle : middleToTop.τ₂ = middleTopMap
  /-- The right component of `middleToTop` is the identity of the common Tate term. -/
  middleToTopRight : middleToTop.τ₃ = 𝟙 (right f K p)
  /-- The top row is short exact. -/
  topRowShortExact :
    (ShortComplex.mk topLeftMap topRightMap topRowZero).ShortExact
  /-- The middle row is short exact. -/
  middleRowShortExact :
    (ShortComplex.mk middleLeftMap middleRightMap middleRowZero).ShortExact
  /-- The left column is short exact. -/
  leftColumnShortExact :
    (ShortComplex.mk leftBottomMap leftTopMap leftColumnZero).ShortExact
  /-- The middle column is short exact. -/
  middleColumnShortExact :
    (ShortComplex.mk middleBottomMap middleTopMap middleColumnZero).ShortExact
  /-- The bottom square commutes through the bottom comparison isomorphism. -/
  bottomSquare :
    CommSq bottomIso.hom leftBottomMap middleBottomMap middleLeftMap

namespace Comparison

/-- The top short complex of a principal derived-completion comparison diagram. -/
@[stacks 0H32 "top row of the principal completion diagram"]
abbrev topRow {f : A} {K : DerivedCategory (ModuleCat.{u} A)} {p : ℤ}
    (D : Comparison f K p) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk D.topLeftMap D.topRightMap D.topRowZero

/-- The middle short complex of a principal derived-completion comparison diagram. -/
@[stacks 0H32 "middle row of the principal completion diagram"]
abbrev middleRow {f : A} {K : DerivedCategory (ModuleCat.{u} A)} {p : ℤ}
    (D : Comparison f K p) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk D.middleLeftMap D.middleRightMap D.middleRowZero

/-- The left-column short complex of a principal derived-completion comparison diagram. -/
@[stacks 0H32 "left column of the principal completion diagram"]
abbrev leftColumn {f : A} {K : DerivedCategory (ModuleCat.{u} A)} {p : ℤ}
    (D : Comparison f K p) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk D.leftBottomMap D.leftTopMap D.leftColumnZero

/-- The middle-column short complex of a principal derived-completion comparison diagram. -/
@[stacks 0H32 "middle column of the principal completion diagram"]
abbrev middleColumn {f : A} {K : DerivedCategory (ModuleCat.{u} A)} {p : ℤ}
    (D : Comparison f K p) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk D.middleBottomMap D.middleTopMap D.middleColumnZero

/-- The bundled source specification: both rows and both columns are short exact, the row
comparison uses the two column maps and the identity on the Tate term, and the bottom square
commutes through the chosen isomorphism. -/
@[stacks 0H32 "principal completion comparison diagram specification"]
theorem spec {f : A} {K : DerivedCategory (ModuleCat.{u} A)} {p : ℤ}
    (D : Comparison f K p) :
    D.topRow.ShortExact ∧ D.middleRow.ShortExact ∧
      D.leftColumn.ShortExact ∧ D.middleColumn.ShortExact ∧
      D.middleToTop.τ₁ = D.leftColumn.g ∧
      D.middleToTop.τ₂ = D.middleColumn.g ∧
      D.middleToTop.τ₃ = 𝟙 (right f K p) ∧
      CommSq D.bottomIso.hom D.leftColumn.f D.middleColumn.f D.middleRow.f := sorry

end Comparison

/-- Lemma 15.95.6 (Stacks `0H32`): for every `p : ℤ`, the ordinary `f`-adic completion
of `H^p(K)`, the cohomology of the principal derived completion of `K`, and their two Milnor
error terms fit into the comparison diagram with short exact top and middle rows, short exact
left and middle columns, identity right edge, and an isomorphism along the bottom. -/
@[stacks 0H32]
theorem existsComparison (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    Nonempty (Comparison f K p) := sorry

end CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram
