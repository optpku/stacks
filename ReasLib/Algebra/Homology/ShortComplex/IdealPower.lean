module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of short complexes modulo powers of an ideal

@stack 0EGU

This file owns the canonical comparison

`H(S) / I ^ (n + 1) H(S) ⟶ H(S / I ^ (n + 1) S)`

for a short complex `S` of modules.  The zero-based sequential systems use exponent `n + 1`.
The quotient functor, the stage complexes, both towers, and the comparison morphisms are explicit;
the Noetherian finite-term theorem is stated separately from this data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.ShortComplex.IdealPower

variable {A : Type u} [CommRing A]

/-- Quotienting by `I ^ (n + 1)` as an endofunctor of `ModuleCat A`. -/
@[stacks 0EGU "positive ideal-power quotient endofunctor"]
noncomputable def quotientFunctor (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A ⥤ ModuleCat.{v} A where
  obj M := Ideal.PowerQuotient.positiveStage I M n
  map f := Ideal.PowerQuotient.positiveMapApp I f n
  map_id M := Ideal.PowerQuotient.positiveMapApp_id I M n
  map_comp f g := Ideal.PowerQuotient.positiveMapApp_comp I f g n

/-- The positive ideal-power quotient functor maps zero morphisms to zero. -/
@[stacks 0EGU "zero law for the positive ideal-power quotient functor"]
theorem quotientFunctor_map_zero (I : Ideal A) (n : ℕ)
    (M N : ModuleCat.{v} A) :
    (quotientFunctor I n).map (0 : M ⟶ N) = 0 := sorry

/-- The positive ideal-power quotient functor canonically preserves zero morphisms. -/
@[stacks 0EGU "positive ideal-power quotients preserve zero morphisms"]
noncomputable instance quotientFunctor_preservesZeroMorphisms
    (I : Ideal A) (n : ℕ) :
    (quotientFunctor (A := A) I n).PreservesZeroMorphisms where
  map_zero M N := quotientFunctor_map_zero I n M N

/-- Consecutive positive quotient maps are natural in the module. -/
@[stacks 0EGU "naturality of positive ideal-power quotient transitions"]
theorem quotientStep_naturality (I : Ideal A) (n : ℕ)
    {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    Ideal.PowerQuotient.positiveMapApp I f (n + 1) ≫
        Ideal.PowerQuotient.positiveStep I N n =
      Ideal.PowerQuotient.positiveStep I M n ≫
        Ideal.PowerQuotient.positiveMapApp I f n := sorry

/-- The natural transition from quotient exponent `n + 2` to exponent `n + 1`. -/
@[stacks 0EGU "natural transition between positive ideal-power quotient functors"]
noncomputable def quotientStep (I : Ideal A) (n : ℕ) :
    quotientFunctor (A := A) I (n + 1) ⟶ quotientFunctor I n where
  app M := Ideal.PowerQuotient.positiveStep I M n
  naturality _ _ f := quotientStep_naturality I n f

/-- The canonical projection of a module to its quotient by `I ^ (n + 1)`. -/
@[stacks 0EGU "projection to a positive ideal-power quotient"]
noncomputable def quotientProjection (I : Ideal A) (n : ℕ) (M : ModuleCat.{v} A) :
    M ⟶ Ideal.PowerQuotient.positiveStage I M n :=
  ModuleCat.ofHom (Submodule.mkQ (I ^ (n + 1) • (⊤ : Submodule A M)))

/-- Positive ideal-power quotient projections are natural in the module. -/
@[stacks 0EGU "naturality of positive ideal-power quotient projections"]
theorem quotientProjection_naturality (I : Ideal A) (n : ℕ)
    {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    f ≫ quotientProjection I n N =
      quotientProjection I n M ≫ Ideal.PowerQuotient.positiveMapApp I f n := sorry

/-- The natural projection from a module to its positive ideal-power quotient. -/
@[stacks 0EGU "natural projection to positive ideal-power quotients"]
noncomputable def toQuotient (I : Ideal A) (n : ℕ) :
    Functor.id (ModuleCat.{v} A) ⟶ quotientFunctor I n where
  app M := quotientProjection I n M
  naturality _ _ f := quotientProjection_naturality I n f

/-- The short complex obtained by reducing every term of `S` modulo `I ^ (n + 1)`. -/
@[stacks 0EGU "positive ideal-power quotient stage of a short complex"]
abbrev stage (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ShortComplex (ModuleCat.{v} A) :=
  S.map (quotientFunctor I n)

/-- The transition morphism between consecutive quotient short complexes. -/
@[stacks 0EGU "transition between quotient stages of a short complex"]
noncomputable abbrev step
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    stage S I (n + 1) ⟶ stage S I n :=
  S.mapNatTrans (quotientStep I n)

/-- The homology of the quotient short complex at exponent `n + 1`. -/
@[stacks 0EGU "homology stage of an ideal-power quotient short complex"]
noncomputable abbrev stageHomology
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A :=
  (stage S I n).homology

/-- The homology map induced by the transition between consecutive quotient complexes. -/
@[stacks 0EGU "transition on ideal-power quotient homology"]
noncomputable abbrev stageHomologyStep
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    stageHomology S I (n + 1) ⟶ stageHomology S I n :=
  ShortComplex.homologyMap (step S I n)

/-- The sequential system `n ↦ H(S / I ^ (n + 1) S)`. -/
@[stacks 0EGU "homology tower of positive ideal-power quotient short complexes"]
noncomputable def tower
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) :
    SequentialInverseSystem (ModuleCat.{v} A) :=
  Functor.ofOpSequence (X := fun n ↦ stageHomology S I n) (stageHomologyStep S I)

/-- The object of the quotient-complex homology tower at index `n`. -/
@[stacks 0EGU "object formula for the ideal-power quotient homology tower"]
theorem tower_obj
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    (tower S I).obj (Opposite.op n) = stageHomology S I n := rfl

/-- The successor map of the quotient-complex homology tower. -/
@[stacks 0EGU "successor formula for the ideal-power quotient homology tower"]
theorem tower_stepMap
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    (tower S I).stepMap n = stageHomologyStep S I n := by
  simp [tower, SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap]

/-- The positive ideal-power quotient of the ambient homology `H(S)` at stage `n`. -/
@[stacks 0EGU "positive ideal-power quotient of ambient short-complex homology"]
noncomputable abbrev ambientStage
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A :=
  Ideal.PowerQuotient.positiveStage I S.homology n

/-- The canonical positive ideal-power quotient tower of the ambient homology `H(S)`. -/
@[stacks 0EGU "positive ideal-power quotient tower of ambient homology"]
noncomputable abbrev ambientTower
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) :
    SequentialInverseSystem (ModuleCat.{v} A) :=
  Ideal.PowerQuotient.positiveSystem I S.homology

/-- The object of the ambient-homology quotient tower at index `n`. -/
@[stacks 0EGU "object formula for the ambient homology quotient tower"]
theorem ambientTower_obj
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    (ambientTower S I).obj (Opposite.op n) = ambientStage S I n := rfl

/-- The successor map of the ambient-homology quotient tower. -/
@[stacks 0EGU "successor formula for the ambient homology quotient tower"]
theorem ambientTower_stepMap
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    (ambientTower S I).stepMap n =
      Ideal.PowerQuotient.positiveStep I S.homology n := rfl

/-- The map from ambient homology to the homology of the quotient complex. -/
@[stacks 0EGU "ambient homology map to quotient-complex homology"]
noncomputable def toStage
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    S.homology ⟶ stageHomology S I n :=
  ShortComplex.homologyMap (S.mapNatTrans (toQuotient I n))

/-- The map from ambient homology to quotient-complex homology kills
`I ^ (n + 1) H(S)`. -/
@[stacks 0EGU "descent condition for ideal-power quotient homology"]
theorem toStage_pow_le_ker
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    I ^ (n + 1) • (⊤ : Submodule A S.homology) ≤
      LinearMap.ker (toStage S I n).hom := sorry

/-- The canonical stage comparison
`H(S) / I ^ (n + 1) H(S) ⟶ H(S / I ^ (n + 1) S)`, explicitly descended by
`Submodule.liftQ`. -/
@[stacks 0EGU "canonical comparison on ideal-power quotient homology stages"]
noncomputable def comparisonApp
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ambientStage S I n ⟶ stageHomology S I n :=
  ModuleCat.ofHom <|
    Submodule.liftQ
      (I ^ (n + 1) • (⊤ : Submodule A S.homology))
      (toStage S I n).hom (toStage_pow_le_ker S I n)

/-- Precomposing the stage comparison with the quotient projection recovers `toStage`. -/
@[stacks 0EGU "stage comparison on ambient homology representatives"]
theorem quotientProjection_comp_comparisonApp
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    quotientProjection I n S.homology ≫ comparisonApp S I n = toStage S I n := by
  ext x
  rfl

/-- The stage comparisons commute with the explicit positive quotient and homology transitions. -/
@[stacks 0EGU "explicit transition compatibility of the ideal-power homology comparison"]
theorem comparisonApp_step
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    Ideal.PowerQuotient.positiveStep I S.homology n ≫ comparisonApp S I n =
      comparisonApp S I (n + 1) ≫ stageHomologyStep S I n := sorry

/-- The stage comparisons commute with the successor maps of the two inverse systems. -/
@[stacks 0EGU "naturality of the ideal-power homology comparison"]
theorem comparisonApp_naturality
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    (ambientTower S I).stepMap n ≫ comparisonApp S I n =
      comparisonApp S I (n + 1) ≫ (tower S I).stepMap n := sorry

/-- The canonical stage comparisons assemble into a morphism from the ambient homology quotient
tower to the quotient-complex homology tower. -/
@[stacks 0EGU "comparison of ideal-power homology towers"]
noncomputable def comparison
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) :
    ambientTower S I ⟶ tower S I :=
  NatTrans.ofOpSequence (comparisonApp S I) (comparisonApp_naturality S I)

/-- The component of the tower comparison at stage `n` is `comparisonApp S I n`. -/
@[stacks 0EGU "component formula for the ideal-power homology tower comparison"]
theorem comparison_app
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    (comparison S I).app (Opposite.op n) = comparisonApp S I n := rfl

/-- The canonical comparison between the inverse limits of the two ideal-power homology towers. -/
@[stacks 0EGU "canonical limit comparison for ideal-power homology"]
noncomputable def limitComparison
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) :
    limit (ambientTower S I) ⟶ limit (tower S I) :=
  Limits.lim.map (comparison S I)

/-- Projecting `limitComparison` to stage `n` applies the stage comparison after the ambient
limit projection. -/
@[stacks 0EGU "projection formula for the ideal-power homology limit comparison"]
theorem limitComparison_comp_π
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    limitComparison S I ≫ limit.π (tower S I) (Opposite.op n) =
      limit.π (ambientTower S I) (Opposite.op n) ≫ comparisonApp S I n := sorry

namespace Comparison

/-- A reverse comparison from the homology tower shifted by `c` to the ambient-homology
quotient tower. -/
@[stacks 0EGU "shifted reverse ideal-power homology comparison"]
abbrev Shift
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c : ℕ) :=
  (tower S I).shift c ⟶ ambientTower S I

/-- The canonical morphism of pro-objects induced by the stage comparisons. -/
@[stacks 0EGU "canonical pro-morphism for ideal-power homology"]
noncomputable def proMap
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) :
    (Pro.lim (C := ModuleCat.{v} A) ℕᵒᵖ).obj (ambientTower S I) ⟶
      (Pro.lim (C := ModuleCat.{v} A) ℕᵒᵖ).obj (tower S I) :=
  (Pro.SequentialHom.ofNatTrans (comparison S I)).toHom

/-- After the fixed shift `c`, the image of the transition to stage `n` is the image of
the canonical map from ambient homology. -/
@[stacks 0EGU "stabilized image of ideal-power quotient homology"]
def ImageStabilizes
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c n : ℕ) : Prop :=
  imageSubobject ((tower S I).transitionMap (Nat.le_add_left n c)) =
    imageSubobject (toStage S I n)

/-- The kernel of the stage comparison is annihilated by `I ^ c`. -/
@[stacks 0EGU "kernel bound for ideal-power homology comparison"]
def HasKernelBound
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c n : ℕ) : Prop :=
  Module.IsTorsionBySet A (LinearMap.ker (comparisonApp S I n).hom)
    (I ^ c : Ideal A)

/-- The cokernel of the stage comparison is annihilated by `I ^ c`. -/
@[stacks 0EGU "cokernel bound for ideal-power homology comparison"]
def HasCokernelBound
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c n : ℕ) : Prop :=
  Module.IsTorsionBySet A
    (stageHomology S I n ⧸ LinearMap.range (comparisonApp S I n).hom)
    (I ^ c : Ideal A)

/-- One exponent uniformly annihilates the kernels and cokernels of every stage comparison. -/
@[stacks 0EGU "uniform kernel-cokernel bound for ideal-power homology"]
def HasUniformBound
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c : ℕ) : Prop :=
  ∀ n : ℕ, HasKernelBound S I c n ∧ HasCokernelBound S I c n

/-- The quotient of `toStage S I m` modulo `I ^ (n + 1)`. -/
@[stacks 0EGU "quotient of the ambient-to-stage homology map"]
noncomputable def toStageQuotient
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (m n : ℕ) :
    ambientStage S I n ⟶ Ideal.PowerQuotient.positiveStage I (stageHomology S I m) n :=
  Ideal.PowerQuotient.positiveMapApp I (toStage S I m) n

/-- The shifted reverse comparison agrees on `I ^ c` with direct reduction modulo
`I ^ (n + 1)`. -/
@[stacks 0EGU "power compatibility for shifted ideal-power homology comparison"]
def PowerCompatible
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c : ℕ)
    (β : Shift S I c) (n : ℕ) : Prop :=
  ∀ x : (I ^ c • (⊤ : Submodule A (stageHomology S I (c + n))) :
      Submodule A (stageHomology S I (c + n))),
    (eqToHom (tower_obj S I (c + n)).symm ≫ β.app (Opposite.op n) ≫
        toStageQuotient S I (c + n) n).hom x =
      (quotientProjection I n (stageHomology S I (c + n))).hom x

end Comparison

/-- The homology class of a genuine cycle, using mathlib's concrete module homology model. -/
noncomputable def cycleClass (S : ShortComplex (ModuleCat.{v} A)) :
    LinearMap.ker S.g.hom →ₗ[A] S.homology :=
  (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom

/-- Concrete cycles represent every homology class. -/
theorem cycleClass_surjective (S : ShortComplex (ModuleCat.{v} A)) :
    Function.Surjective (cycleClass S) := by
  exact (ModuleCat.epi_iff_surjective
    (S.moduleCatCyclesIso.inv ≫ S.homologyπ)).mp inferInstance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the cycle-class map consists exactly of boundaries. -/
theorem cycleClass_eq_zero_iff (S : ShortComplex (ModuleCat.{v} A))
    (z : LinearMap.ker S.g.hom) :
    cycleClass S z = 0 ↔ (z : S.X₂) ∈ LinearMap.range S.f.hom := by
  have he : (S.moduleCatCyclesIso.inv ≫ S.homologyπ) =
      S.moduleCatLeftHomologyData.π ≫ S.moduleCatHomologyIso.inv :=
    S.moduleCatCyclesIso_inv_π
  unfold cycleClass
  rw [he]
  change S.moduleCatHomologyIso.inv (Submodule.Quotient.mk z) = 0 ↔ _
  erw [← map_zero S.moduleCatHomologyIso.inv.hom,
    ((ModuleCat.mono_iff_injective S.moduleCatHomologyIso.inv).mp inferInstance).eq_iff,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

/-- A morphism of complexes induces the usual linear map on genuine cycles. -/
def mapCyclesLinear {S T : ShortComplex (ModuleCat.{v} A)} (φ : S ⟶ T) :
    LinearMap.ker S.g.hom →ₗ[A] LinearMap.ker T.g.hom :=
  (φ.τ₂.hom.comp (LinearMap.ker S.g.hom).subtype).codRestrict _ (by
    intro z
    change T.g.hom (φ.τ₂.hom z) = 0
    have he := congrArg (fun f : S.X₂ ⟶ T.X₃ ↦ f.hom z) φ.comm₂₃
    change T.g.hom (φ.τ₂.hom z) = φ.τ₃.hom (S.g.hom z) at he
    rw [z.property, map_zero] at he
    exact he)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Taking a cycle class commutes with a morphism of complexes. -/
theorem cycleClass_naturality {S T : ShortComplex (ModuleCat.{v} A)}
    (φ : S ⟶ T) (z : LinearMap.ker S.g.hom) :
    (ShortComplex.homologyMap φ).hom (cycleClass S z) =
      cycleClass T (mapCyclesLinear φ z) := by
  have hc : S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ =
      ModuleCat.ofHom (mapCyclesLinear φ) ≫ T.moduleCatCyclesIso.inv := by
    apply (cancel_mono T.iCycles).mp
    simp only [Category.assoc, ShortComplex.cyclesMap_i,
      S.moduleCatCyclesIso_inv_iCycles_assoc, T.moduleCatCyclesIso_inv_iCycles]
    rfl
  have he : S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ ShortComplex.homologyMap φ =
      ModuleCat.ofHom (mapCyclesLinear φ) ≫ T.moduleCatCyclesIso.inv ≫ T.homologyπ := by
    rw [ShortComplex.homologyπ_naturality, ← Category.assoc, hc, Category.assoc]
  exact congrArg (fun f ↦ f.hom z) he

/-- Representatives of cycles modulo `I ^ (n + 1)` before quotienting the middle term. -/
abbrev stageCycles (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    Submodule A S.X₂ :=
  (I ^ (n + 1) • (⊤ : Submodule A S.X₃)).comap S.g.hom

/-- Reduction sends an approximate cycle to a genuine cycle in the quotient complex. -/
def stageCycleReduction (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    stageCycles S I n →ₗ[A] LinearMap.ker (stage S I n).g.hom where
  toFun y := ⟨(quotientProjection I n S.X₂).hom y, by
    change (Submodule.Quotient.mk (S.g.hom y) :
      Ideal.PowerQuotient.positiveStage I S.X₃ n) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr y.property⟩
  map_add' x y := Subtype.ext ((quotientProjection I n S.X₂).hom.map_add x y)
  map_smul' r x := Subtype.ext ((quotientProjection I n S.X₂).hom.map_smul r x)

/-- Every cycle in the quotient complex has an approximate-cycle representative. -/
theorem stageCycleReduction_surjective
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    Function.Surjective (stageCycleReduction S I n) := by
  intro x
  obtain ⟨y, hy⟩ := (I ^ (n + 1) • (⊤ : Submodule A S.X₂)).mkQ_surjective x.val
  have hgy : S.g.hom y ∈ I ^ (n + 1) • (⊤ : Submodule A S.X₃) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (stage S I n).g.hom ((quotientProjection I n S.X₂).hom y) = 0
    change (stage S I n).g.hom ((I ^ (n + 1) • (⊤ : Submodule A S.X₂)).mkQ y) = 0
    rw [hy]
    exact x.property
  exact ⟨⟨y, hgy⟩, Subtype.ext hy⟩

/-- The canonical map from approximate cycles to stage homology. -/
noncomputable def stageClass (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    stageCycles S I n →ₗ[A] stageHomology S I n :=
  (cycleClass (stage S I n)).comp (stageCycleReduction S I n)

/-- Approximate cycles represent all of stage homology. -/
theorem stageClass_surjective
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    Function.Surjective (stageClass S I n) :=
  (cycleClass_surjective (stage S I n)).comp (stageCycleReduction_surjective S I n)

/-- A stage representative vanishes precisely modulo boundaries and the ambient ideal power. -/
theorem stageClass_eq_zero_iff
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ)
    (y : stageCycles S I n) :
    stageClass S I n y = 0 ↔
      (y : S.X₂) ∈ LinearMap.range S.f.hom ⊔ I ^ (n + 1) • (⊤ : Submodule A S.X₂) := by
  rw [stageClass, LinearMap.comp_apply, cycleClass_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, hv⟩ := (I ^ (n + 1) • (⊤ : Submodule A S.X₁)).mkQ_surjective x
    have he : (Submodule.Quotient.mk (S.f.hom v) :
        Ideal.PowerQuotient.positiveStage I S.X₂ n) = Submodule.Quotient.mk (y : S.X₂) := by
      change (stage S I n).f.hom ((I ^ (n + 1) • (⊤ : Submodule A S.X₁)).mkQ v) = _
      rw [hv]
      exact hx
    have hm := (Submodule.Quotient.eq _).mp he
    exact Submodule.mem_sup.mpr
      ⟨S.f.hom v, ⟨v, rfl⟩, (y : S.X₂) - S.f.hom v,
        by simpa only [neg_sub] using
          (I ^ (n + 1) • (⊤ : Submodule A S.X₂)).neg_mem hm, by abel⟩
  · intro hy
    obtain ⟨b, ⟨v, rfl⟩, w, hw, hbw⟩ := Submodule.mem_sup.mp hy
    refine ⟨(I ^ (n + 1) • (⊤ : Submodule A S.X₁)).mkQ v, ?_⟩
    change (Submodule.Quotient.mk (S.f.hom v) :
      Ideal.PowerQuotient.positiveStage I S.X₂ n) = Submodule.Quotient.mk (y : S.X₂)
    apply (Submodule.Quotient.eq _).mpr
    have he : S.f.hom v - (y : S.X₂) = -w := by rw [← hbw]; abel
    rw [he]
    exact (I ^ (n + 1) • (⊤ : Submodule A S.X₂)).neg_mem hw

/-- The cycle-class map followed by reduction of ambient homology. -/
noncomputable def ambientCycleClass
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    LinearMap.ker S.g.hom →ₗ[A] ambientStage S I n :=
  (quotientProjection I n S.homology).hom.comp (cycleClass S)

/-- True cycles represent all classes in the ideal-power quotient of ambient homology. -/
theorem ambientCycleClass_surjective
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    Function.Surjective (ambientCycleClass S I n) :=
  ((I ^ (n + 1) • (⊤ : Submodule A S.homology)).mkQ_surjective).comp
    (cycleClass_surjective S)

/-- A boundary has zero class in every ambient quotient. -/
theorem ambientCycleClass_boundary
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) (v : S.X₁) :
    ambientCycleClass S I n (S.moduleCatToCycles v) = 0 := by
  have hz : cycleClass S (S.moduleCatToCycles v) = 0 :=
    (cycleClass_eq_zero_iff S _).mpr ⟨v, rfl⟩
  simp [ambientCycleClass, hz]

/-- The ambient cycle-class map kills precisely the required ideal-power cycles in this
 direction; no quotient of the entire middle term is used as ambient homology. -/
theorem ambientCycleClass_pow_eq_zero
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ)
    (z : LinearMap.ker S.g.hom)
    (hz : (z : S.X₂) ∈ I ^ (n + 1) • LinearMap.ker S.g.hom) :
    ambientCycleClass S I n z = 0 := by
  have hz' : z ∈ I ^ (n + 1) • (⊤ : Submodule A (LinearMap.ker S.g.hom)) :=
    (Submodule.mem_smul_top_iff (I ^ (n + 1)) (LinearMap.ker S.g.hom) z).mpr hz
  have hp : (cycleClass S) z ∈ I ^ (n + 1) • (⊤ : Submodule A S.homology) := by
    have hm : (I ^ (n + 1) • (⊤ : Submodule A (LinearMap.ker S.g.hom))).map
        (cycleClass S) ≤ I ^ (n + 1) • (⊤ : Submodule A S.homology) := by
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    exact hm (Submodule.mem_map_of_mem hz')
  exact (Submodule.Quotient.mk_eq_zero _).mpr hp

/-- Stage homology is canonically the quotient of approximate cycles by boundaries plus the
ambient ideal power, restricted to the approximate-cycle submodule. -/
noncomputable def stageHomologyPresentation
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    (stageCycles S I n ⧸
      (LinearMap.range S.f.hom ⊔ I ^ (n + 1) • (⊤ : Submodule A S.X₂)).comap
        (stageCycles S I n).subtype) ≃ₗ[A] stageHomology S I n := by
  have hk : LinearMap.ker (stageClass S I n) =
      (LinearMap.range S.f.hom ⊔ I ^ (n + 1) • (⊤ : Submodule A S.X₂)).comap
        (stageCycles S I n).subtype := by
    ext y
    exact stageClass_eq_zero_iff S I n y
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    ((stageClass S I n).quotKerEquivOfSurjective (stageClass_surjective S I n))

/-- The presentation identifies a representative with its actual stage homology class. -/
@[simp]
theorem stageHomologyPresentation_mk
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ)
    (y : stageCycles S I n) :
    stageHomologyPresentation S I n (Submodule.Quotient.mk y) = stageClass S I n y := by
  rfl

/-- Approximate cycles at a deeper stage are also approximate cycles at every earlier stage. -/
theorem stageCycles_mono (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
    {n m : ℕ} (h : n ≤ m) : stageCycles S I m ≤ stageCycles S I n := by
  intro y hy
  exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.succ_le_succ h))) hy

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A successor transition sends the class of a representative to the class of the same element. -/
theorem stageClass_step (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ)
    (y : stageCycles S I (n + 1)) :
    ((tower S I).stepMap n).hom (stageClass S I (n + 1) y) =
      stageClass S I n ⟨y, stageCycles_mono S I (Nat.le_succ n) y.property⟩ := by
  rw [tower_stepMap]
  change (ShortComplex.homologyMap (step S I n)).hom
    (cycleClass (stage S I (n + 1)) (stageCycleReduction S I (n + 1) y)) = _
  rw [cycleClass_naturality]
  change _ = cycleClass (stage S I n) (stageCycleReduction S I n
    ⟨y, stageCycles_mono S I (Nat.le_succ n) y.property⟩)
  congr 1

/-- Every tower transition is reduction of the same approximate-cycle representative. -/
theorem stageClass_transition (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
    {n m : ℕ} (h : n ≤ m) (y : stageCycles S I m) :
    ((tower S I).transitionMap h).hom (stageClass S I m y) =
      stageClass S I n ⟨y, stageCycles_mono S I h y.property⟩ := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [SequentialInverseSystem.transitionMap_refl]
    rfl
  | succ m h ih =>
    rw [SequentialInverseSystem.transitionMap_succ_factor _ h]
    change ((tower S I).transitionMap h).hom
      (((tower S I).stepMap m).hom (stageClass S I (m + 1) y)) = _
    rw [stageClass_step]
    exact ih _

/-- Ambient quotient transitions preserve the representing genuine cycle. -/
theorem ambientCycleClass_step
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ)
    (z : LinearMap.ker S.g.hom) :
    ((ambientTower S I).stepMap n).hom (ambientCycleClass S I (n + 1) z) =
      ambientCycleClass S I n z := by
  rw [ambientTower_stepMap]
  rfl

/-- Every ambient tower transition preserves the representing genuine cycle. -/
theorem ambientCycleClass_transition
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) {n m : ℕ} (h : n ≤ m)
    (z : LinearMap.ker S.g.hom) :
    ((ambientTower S I).transitionMap h).hom (ambientCycleClass S I m z) =
      ambientCycleClass S I n z := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [SequentialInverseSystem.transitionMap_refl]
    rfl
  | succ m h ih =>
    rw [SequentialInverseSystem.transitionMap_succ_factor _ h]
    change ((ambientTower S I).transitionMap h).hom
      (((ambientTower S I).stepMap m).hom (ambientCycleClass S I (m + 1) z)) = _
    rw [ambientCycleClass_step]
    exact ih

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison sends an ambient cycle to its class in the quotient complex. -/
theorem comparisonApp_on_cycle
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ)
    (z : LinearMap.ker S.g.hom) :
    (comparisonApp S I n).hom (ambientCycleClass S I n z) =
      stageClass S I n ⟨z, by
        change S.g.hom z ∈ I ^ (n + 1) • (⊤ : Submodule A S.X₃)
        rw [z.property]
        exact Submodule.zero_mem _⟩ := by
  change (quotientProjection I n S.homology ≫ comparisonApp S I n).hom
    (cycleClass S z) = _
  rw [quotientProjection_comp_comparisonApp]
  change (ShortComplex.homologyMap (S.mapNatTrans (toQuotient I n))).hom
    (cycleClass S z) = _
  erw [cycleClass_naturality (S.mapNatTrans (toQuotient I n)) z]
  change _ = cycleClass (stage S I n) (stageCycleReduction S I n _)
  congr 1

/-- Finiteness of precisely the three terms of a short complex. -/
@[stacks 0EGU "finite terms of a short complex"]
def FiniteTerms (S : ShortComplex (ModuleCat.{v} A)) : Prop :=
  Module.Finite A S.X₁ ∧ Module.Finite A S.X₂ ∧ Module.Finite A S.X₃

/-- Three inferred finite-module instances imply `FiniteTerms`. -/
@[stacks 0EGU "finite short-complex terms from finite-module instances"]
theorem finiteTerms_of_instances (S : ShortComplex (ModuleCat.{v} A))
    [Module.Finite A S.X₁] [Module.Finite A S.X₂] [Module.Finite A S.X₃] :
    FiniteTerms S := ⟨inferInstance, inferInstance, inferInstance⟩

namespace FiniteTerms

/-- The left term is finite under an explicit `FiniteTerms` hypothesis. -/
@[stacks 0EGU "left-term projection of finite short-complex terms"]
theorem finiteX₁ (S : ShortComplex (ModuleCat.{v} A)) (h : FiniteTerms S) :
    Module.Finite A S.X₁ := h.1

/-- The middle term is finite under an explicit `FiniteTerms` hypothesis. -/
@[stacks 0EGU "middle-term projection of finite short-complex terms"]
theorem finiteX₂ (S : ShortComplex (ModuleCat.{v} A)) (h : FiniteTerms S) :
    Module.Finite A S.X₂ := h.2.1

/-- The right term is finite under an explicit `FiniteTerms` hypothesis. -/
@[stacks 0EGU "right-term projection of finite short-complex terms"]
theorem finiteX₃ (S : ShortComplex (ModuleCat.{v} A)) (h : FiniteTerms S) :
    Module.Finite A S.X₃ := h.2.2

/-- The two Artin–Rees estimates needed for the shifted reverse comparison.
The first controls approximate cycles; the second controls ambiguity between true cycles. -/
theorem existsArtinReesBounds [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    ∃ c₁ c₂ : ℕ,
      (∀ k, c₁ ≤ k →
        (I ^ k • (⊤ : Submodule A S.X₃)).comap S.g.hom ≤
          LinearMap.ker S.g.hom ⊔ I ^ (k - c₁) • (⊤ : Submodule A S.X₂)) ∧
      (∀ k, c₂ ≤ k →
        LinearMap.ker S.g.hom ⊓ I ^ k • (⊤ : Submodule A S.X₂) ≤
          I ^ (k - c₂) • LinearMap.ker S.g.hom) := by
  letI : Module.Finite A S.X₂ := h.2.1
  letI : Module.Finite A S.X₃ := h.2.2
  obtain ⟨c₁, hc₁⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range S.g.hom)
  obtain ⟨c₂, hc₂⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.ker S.g.hom)
  refine ⟨c₁, c₂, ?_, ?_⟩
  · intro k hk y hy
    have hgy : S.g.hom y ∈ I ^ k • (⊤ : Submodule A S.X₃) ⊓
        LinearMap.range S.g.hom := ⟨hy, ⟨y, rfl⟩⟩
    rw [hc₁ k hk] at hgy
    have hmap : I ^ (k - c₁) •
        (I ^ c₁ • (⊤ : Submodule A S.X₃) ⊓ LinearMap.range S.g.hom) ≤
        (I ^ (k - c₁) • (⊤ : Submodule A S.X₂)).map S.g.hom := by
      rw [Submodule.map_smul'']
      apply smul_mono_right
      rw [Submodule.map_top]
      exact inf_le_right
    obtain ⟨w, hw, hwy⟩ := Submodule.mem_map.mp (hmap hgy)
    apply Submodule.mem_sup.mpr
    refine ⟨y - w, ?_, w, hw, sub_add_cancel y w⟩
    change S.g.hom (y - w) = 0
    rw [map_sub, hwy, sub_self]
  · intro k hk
    rw [inf_comm, hc₂ k hk]
    exact smul_mono_right _ inf_le_right

/-- Split an approximate cycle as a genuine cycle plus a sufficiently deep ideal-power term. -/
theorem artinRees_cycle_decomposition
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) {c₁ m : ℕ}
    (hc₁ : ∀ k, c₁ ≤ k →
      (I ^ k • (⊤ : Submodule A S.X₃)).comap S.g.hom ≤
        LinearMap.ker S.g.hom ⊔ I ^ (k - c₁) • (⊤ : Submodule A S.X₂))
    (hm : c₁ ≤ m + 1) (y : stageCycles S I m) :
    ∃ z : LinearMap.ker S.g.hom, ∃ w : S.X₂,
      w ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂) ∧ (y : S.X₂) = z + w := by
  obtain ⟨z, hz, w, hw, he⟩ := Submodule.mem_sup.mp (hc₁ (m + 1) hm y.property)
  exact ⟨⟨z, hz⟩, w, hw, he.symm⟩

/-- Changing either the stage representative or its Artin–Rees decomposition leaves the
class in the actual quotient of ambient homology unchanged. -/
theorem artinRees_cycle_decomposition_independent
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) {c₁ c₂ m n : ℕ}
    (hc₂ : ∀ k, c₂ ≤ k →
      LinearMap.ker S.g.hom ⊓ I ^ k • (⊤ : Submodule A S.X₂) ≤
        I ^ (k - c₂) • LinearMap.ker S.g.hom)
    (hm : c₂ ≤ m + 1 - c₁) (hn : n + 1 ≤ m + 1 - c₁ - c₂)
    (y y' : stageCycles S I m) (z z' : LinearMap.ker S.g.hom) (w w' : S.X₂)
    (hw : w ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂))
    (hw' : w' ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂))
    (hy : (y : S.X₂) = z + w) (hy' : (y' : S.X₂) = z' + w')
    (he : stageClass S I m y = stageClass S I m y') :
    ambientCycleClass S I n z = ambientCycleClass S I n z' := by
  have hzero : stageClass S I m (y - y') = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨b, ⟨v, rfl⟩, u, hu, hvu⟩ :=
    Submodule.mem_sup.mp ((stageClass_eq_zero_iff S I m (y - y')).mp hzero)
  let t : LinearMap.ker S.g.hom := z - z' - S.moduleCatToCycles v
  have htval : (t : S.X₂) = u - w + w' := by
    change (z : S.X₂) - (z' : S.X₂) - S.f.hom v = u - w + w'
    calc
      (z : S.X₂) - (z' : S.X₂) - S.f.hom v =
          ((z : S.X₂) + w - ((z' : S.X₂) + w')) - S.f.hom v - w + w' := by abel
      _ = (S.f.hom v + u) - S.f.hom v - w + w' := by
        rw [← hy, ← hy']
        exact congrArg (fun a : S.X₂ ↦ a - S.f.hom v - w + w') hvu.symm
      _ = u - w + w' := by abel
  have hu' : u ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂) :=
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.sub_le _ _))) hu
  have ht : (t : S.X₂) ∈ I ^ (m + 1 - c₁ - c₂) • LinearMap.ker S.g.hom := by
    apply hc₂ _ hm
    exact ⟨t.property, htval.symm ▸
      (I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂)).add_mem
        ((I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂)).sub_mem hu' hw) hw'⟩
  have htn : (t : S.X₂) ∈ I ^ (n + 1) • LinearMap.ker S.g.hom :=
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right hn)) ht
  have htz := ambientCycleClass_pow_eq_zero S I n t htn
  have hz : z = z' + S.moduleCatToCycles v + t := by dsimp [t]; abel
  rw [hz, map_add, map_add, ambientCycleClass_boundary, htz, add_zero, add_zero]

/-- The decomposition formula defines a linear map on approximate cycles. -/
theorem exists_artinRees_reverse_on_cycles
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) {c₁ c₂ m n : ℕ}
    (hc₁ : ∀ k, c₁ ≤ k →
      (I ^ k • (⊤ : Submodule A S.X₃)).comap S.g.hom ≤
        LinearMap.ker S.g.hom ⊔ I ^ (k - c₁) • (⊤ : Submodule A S.X₂))
    (hc₂ : ∀ k, c₂ ≤ k →
      LinearMap.ker S.g.hom ⊓ I ^ k • (⊤ : Submodule A S.X₂) ≤
        I ^ (k - c₂) • LinearMap.ker S.g.hom)
    (hm₁ : c₁ ≤ m + 1) (hm₂ : c₂ ≤ m + 1 - c₁)
    (hn : n + 1 ≤ m + 1 - c₁ - c₂) :
    ∃ b : stageCycles S I m →ₗ[A] ambientStage S I n,
      ∀ (y : stageCycles S I m) (z : LinearMap.ker S.g.hom) (w : S.X₂),
        w ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂) →
        (y : S.X₂) = z + w → b y = ambientCycleClass S I n z := by
  classical
  choose z w hw hy using artinRees_cycle_decomposition S I hc₁ hm₁
  let b : stageCycles S I m → ambientStage S I n := fun y ↦ ambientCycleClass S I n (z y)
  have hb (y : stageCycles S I m) (z' : LinearMap.ker S.g.hom) (w' : S.X₂)
      (hw' : w' ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂))
      (hy' : (y : S.X₂) = z' + w') : b y = ambientCycleClass S I n z' :=
    artinRees_cycle_decomposition_independent S I hc₂ hm₂ hn y y (z y) z' (w y) w'
      (hw y) hw' (hy y) hy' rfl
  refine ⟨{ toFun := b, map_add' := ?_, map_smul' := ?_ }, hb⟩
  · intro x y
    rw [hb (x + y) (z x + z y) (w x + w y)
      ((I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂)).add_mem (hw x) (hw y)) (by
        change (x : S.X₂) + (y : S.X₂) = _
        rw [hy x, hy y]
        change ((z x : S.X₂) + w x) + ((z y : S.X₂) + w y) =
          ((z x : S.X₂) + (z y : S.X₂)) + (w x + w y)
        abel)]
    exact (ambientCycleClass S I n).map_add _ _
  · intro r x
    rw [hb (r • x) (r • z x) (r • w x)
      ((I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂)).smul_mem r (hw x)) (by
        change r • (x : S.X₂) = r • (z x : S.X₂) + r • w x
        rw [hy x, smul_add])]
    exact (ambientCycleClass S I n).map_smul _ _

/-- The representative formula determines the reverse map on approximate cycles uniquely. -/
theorem artinRees_reverse_on_cycles_unique
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) {c₁ m n : ℕ}
    (hc₁ : ∀ k, c₁ ≤ k →
      (I ^ k • (⊤ : Submodule A S.X₃)).comap S.g.hom ≤
        LinearMap.ker S.g.hom ⊔ I ^ (k - c₁) • (⊤ : Submodule A S.X₂))
    (hm : c₁ ≤ m + 1)
    (b b' : stageCycles S I m →ₗ[A] ambientStage S I n)
    (hb : ∀ (y : stageCycles S I m) (z : LinearMap.ker S.g.hom) (w : S.X₂),
      w ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂) →
      (y : S.X₂) = z + w → b y = ambientCycleClass S I n z)
    (hb' : ∀ (y : stageCycles S I m) (z : LinearMap.ker S.g.hom) (w : S.X₂),
      w ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂) →
      (y : S.X₂) = z + w → b' y = ambientCycleClass S I n z) : b = b' := by
  ext y
  obtain ⟨z, w, hw, hy⟩ := artinRees_cycle_decomposition S I hc₁ hm y
  exact (hb y z w hw hy).trans (hb' y z w hw hy).symm

/-- The representative formula descends to actual stage homology, with target the actual
ideal-power quotient of ambient homology.  All choices satisfy the displayed formula. -/
theorem exists_artinRees_reverse_on_cycle_quotient
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) {c₁ c₂ m n : ℕ}
    (hc₁ : ∀ k, c₁ ≤ k →
      (I ^ k • (⊤ : Submodule A S.X₃)).comap S.g.hom ≤
        LinearMap.ker S.g.hom ⊔ I ^ (k - c₁) • (⊤ : Submodule A S.X₂))
    (hc₂ : ∀ k, c₂ ≤ k →
      LinearMap.ker S.g.hom ⊓ I ^ k • (⊤ : Submodule A S.X₂) ≤
        I ^ (k - c₂) • LinearMap.ker S.g.hom)
    (hm₁ : c₁ ≤ m + 1) (hm₂ : c₂ ≤ m + 1 - c₁)
    (hn : n + 1 ≤ m + 1 - c₁ - c₂) :
    ∃ b : stageHomology S I m →ₗ[A] ambientStage S I n,
      ∀ (y : stageCycles S I m) (z : LinearMap.ker S.g.hom) (w : S.X₂),
        w ∈ I ^ (m + 1 - c₁) • (⊤ : Submodule A S.X₂) →
        (y : S.X₂) = z + w → b (stageClass S I m y) = ambientCycleClass S I n z := by
  obtain ⟨b, hb⟩ := exists_artinRees_reverse_on_cycles S I hc₁ hc₂ hm₁ hm₂ hn
  have hk : LinearMap.ker (stageClass S I m) ≤ LinearMap.ker b := by
    intro y hy
    obtain ⟨z, w, hw, hdecomp⟩ := artinRees_cycle_decomposition S I hc₁ hm₁ y
    have he := artinRees_cycle_decomposition_independent S I hc₂ hm₂ hn
      y 0 z 0 w 0 hw (Submodule.zero_mem _) hdecomp (by simp) (by simpa using hy)
    change b y = 0
    rw [hb y z w hw hdecomp, he, map_zero]
  let e := (stageClass S I m).quotKerEquivOfSurjective (stageClass_surjective S I m)
  let b' := ((LinearMap.ker (stageClass S I m)).liftQ b hk).comp e.symm.toLinearMap
  refine ⟨b', ?_⟩
  intro y z w hw hy
  change (LinearMap.ker (stageClass S I m)).liftQ b hk
    (e.symm (stageClass S I m y)) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact hb y z w hw hy

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 15.102.1 (0EGU), part (1): the canonical tower comparison has a reverse after one
positive fixed shift, and the two composites are the corresponding transition maps. -/
@[stacks 0EGU "shift inverse for ideal-power homology towers"]
theorem existsShift [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    ∃ c : ℕ, 0 < c ∧ ∃ β : Comparison.Shift S I c,
      Pro.SequentialHom.IsShiftInverse (comparison S I) c β := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂⟩ := existsArtinReesBounds S I h
  let c := c₁ + c₂ + 1
  have hex (n : ℕ) := exists_artinRees_reverse_on_cycle_quotient S I
    (c₁ := c₁) (c₂ := c₂) (m := c + n) (n := n) hc₁ hc₂
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by dsimp [c]; omega)
  choose b hb using hex
  have hnat (n : ℕ) :
      ((tower S I).shift c).stepMap n ≫ ModuleCat.ofHom (b n) =
        ModuleCat.ofHom (b (n + 1)) ≫ (ambientTower S I).stepMap n := by
    ext x
    obtain ⟨y, rfl⟩ := stageClass_surjective S I (c + (n + 1)) x
    obtain ⟨z, w, hw, hy⟩ := artinRees_cycle_decomposition S I hc₁
      (m := c + (n + 1)) (by dsimp [c]; omega) y
    change b n (((tower S I).stepMap (c + n)).hom
        (stageClass S I (c + (n + 1)) y)) =
      ((ambientTower S I).stepMap n).hom (b (n + 1) (stageClass S I (c + (n + 1)) y))
    erw [stageClass_step S I (c + n), hb (n + 1) y z w hw hy]
    have hw' : w ∈ I ^ (c + n + 1 - c₁) • (⊤ : Submodule A S.X₂) :=
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))) hw
    rw [hb n _ z w hw' hy, ambientCycleClass_step]
  let β : Comparison.Shift S I c := NatTrans.ofOpSequence
    (fun n ↦ ModuleCat.ofHom (b n)) hnat
  refine ⟨c, by dsimp [c]; omega, β, ?_, ?_⟩
  · intro n
    ext x
    obtain ⟨z, rfl⟩ := ambientCycleClass_surjective S I (c + n) x
    change b n ((comparisonApp S I (c + n)).hom
      (ambientCycleClass S I (c + n) z)) =
        ((ambientTower S I).transitionMap (Nat.le_add_left n c)).hom
          (ambientCycleClass S I (c + n) z)
    erw [comparisonApp_on_cycle S I (c + n),
      hb n _ z 0 (Submodule.zero_mem _) (by simp), ambientCycleClass_transition]
  · intro n
    ext x
    obtain ⟨y, rfl⟩ := stageClass_surjective S I (c + n) x
    obtain ⟨z, w, hw, hy⟩ := artinRees_cycle_decomposition S I hc₁
      (m := c + n) (by dsimp [c]; omega) y
    change (comparisonApp S I n).hom (b n (stageClass S I (c + n) y)) =
      ((tower S I).transitionMap (Nat.le_add_left n c)).hom (stageClass S I (c + n) y)
    rw [hb n y z w hw hy]
    erw [comparisonApp_on_cycle S I n, stageClass_transition]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (stageClass_eq_zero_iff S I n _).mpr
    apply Submodule.mem_sup.mpr
    refine ⟨0, Submodule.zero_mem _, (z : S.X₂) - (y : S.X₂), ?_, by simp⟩
    rw [hy]
    have hew : (z : S.X₂) - ((z : S.X₂) + w) = -w := by abel
    rw [hew]
    exact (I ^ (n + 1) • (⊤ : Submodule A S.X₂)).neg_mem
      ((Submodule.smul_mono_left (Ideal.pow_le_pow_right (by dsimp [c]; omega))) hw)

/-- The canonical pro-morphism attached to the stage comparison is invertible. -/
@[stacks 0EGU "pro-isomorphism for ideal-power homology towers"]
theorem proMap_isIso [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    IsIso (Comparison.proMap S I) := by
  obtain ⟨c, _, β, hβ⟩ := existsShift S I h
  exact hβ.isIso

/-- Lemma 15.102.1 (0EGU), part (3): the homology tower of the quotient short complexes is
Mittag-Leffler. -/
@[stacks 0EGU "Mittag-Leffler ideal-power homology tower"]
theorem towerIsMittagLeffler [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    (tower S I).IsMittagLeffler := sorry

/-- Lemma 15.102.1 (0EGU), part (4): the images in the quotient-complex homology tower stabilize
uniformly after one positive shift. -/
@[stacks 0EGU "uniform image stabilization for ideal-power homology"]
theorem existsImageStabilization [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, Comparison.ImageStabilizes S I c n := sorry

/-- Lemma 15.102.1 (0EGU), part (6): one positive ideal power uniformly annihilates every
stage-comparison kernel and cokernel. -/
@[stacks 0EGU "uniform annihilation for ideal-power homology comparison"]
theorem existsUniformBound [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    ∃ c : ℕ, 0 < c ∧ Comparison.HasUniformBound S I c := sorry

/-- Lemma 15.102.1 (0EGU), part (5): the shift inverse can be chosen to satisfy the ideal-power
compatibility formula at every stage. -/
@[stacks 0EGU "power-compatible shift inverse for ideal-power homology"]
theorem existsPowerCompatible [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    ∃ c : ℕ, 0 < c ∧ ∃ β : Comparison.Shift S I c,
      Pro.SequentialHom.IsShiftInverse (comparison S I) c β ∧
        ∀ n : ℕ, Comparison.PowerCompatible S I c β n := sorry

/-- Finite terms supplied as a proposition make the canonical limit comparison invertible.
This is the direct consumer API for `FiniteTerms`; callers do not need to rebuild temporary
finite-module instances. -/
@[stacks 0EGU "limit comparison from an explicit finite-terms hypothesis"]
theorem isIso [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    IsIso (limitComparison S I) := by
  obtain ⟨c, _, β, hβ⟩ := existsShift S I h
  exact hβ.limitMap_isIso

/-- The canonical limit isomorphism obtained from an explicit `FiniteTerms` hypothesis.

The `IsIso` certificate is exposed as an optional proof argument so the inverse is built from a
caller-supplied certificate when available; the default preserves the source-facing call. -/
@[stacks 0EGU "canonical limit isomorphism from an explicit finite-terms hypothesis"]
noncomputable def limitIso [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S)
    (hIso : optParam (IsIso (limitComparison S I)) (isIso S I h)) :
    limit (ambientTower S I) ≅ limit (tower S I) :=
  @asIso (ModuleCat.{v} A) _ _ _ (limitComparison S I) hIso

/-- The forward map of the finite-terms limit isomorphism is the canonical comparison. -/
@[stacks 0EGU "forward map of the finite-terms limit isomorphism"]
theorem limitIso_hom [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (h : FiniteTerms S) :
    (limitIso S I h).hom = limitComparison S I := rfl

end FiniteTerms

/-- Lemma 15.102.1 (0EGU), part (2): over a Noetherian ring, if the three terms of `S` are finite,
the canonical inverse-limit comparison is an isomorphism. -/
@[stacks 0EGU "limit comparison for homology modulo powers of an ideal"]
theorem limitComparison_isIso [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
    [Module.Finite A S.X₁] [Module.Finite A S.X₂] [Module.Finite A S.X₃] :
    IsIso (limitComparison S I) :=
  FiniteTerms.isIso S I (finiteTerms_of_instances S)


/-- The canonical inverse-limit isomorphism associated to `limitComparison`. -/
@[stacks 0EGU "canonical limit isomorphism for ideal-power homology"]
noncomputable def limitIso
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
    [IsIso (limitComparison S I)] :
    limit (ambientTower S I) ≅ limit (tower S I) :=
  asIso (limitComparison S I)

/-- The canonical limit isomorphism obtained directly from the finite-term comparison theorem.
This explicit bridge keeps callers from rebuilding a temporary `IsIso` instance. -/
@[stacks 0EGU "finite-term canonical limit isomorphism"]
noncomputable def finiteLimitIso [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
    [Module.Finite A S.X₁] [Module.Finite A S.X₂] [Module.Finite A S.X₃] :
    limit (ambientTower S I) ≅ limit (tower S I) :=
  FiniteTerms.limitIso S I (finiteTerms_of_instances S)

/-- The finite-module specialization has the canonical limit comparison as its forward map. -/
@[stacks 0EGU "forward map of the finite-module limit isomorphism"]
theorem finiteLimitIso_hom [IsNoetherianRing A]
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
    [Module.Finite A S.X₁] [Module.Finite A S.X₂] [Module.Finite A S.X₃] :
    (finiteLimitIso S I).hom = limitComparison S I := rfl

end CategoryTheory.ShortComplex.IdealPower
