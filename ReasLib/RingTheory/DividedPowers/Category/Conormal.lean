module

public import ReasLib.RingTheory.DividedPowers.SecondOrder
public import ReasLib.RingTheory.DividedPowers.Category
public import ReasLib.RingTheory.DividedPowers.FirstOrder
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DividedPowers
open scoped Module.CommOpposite

universe u

noncomputable section

namespace DividedPowerRing.Pushout

/-- The canonical fold map from a divided-power self-pushout to its common factor. -/
def fold {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) : B₁ ⟶ B :=
  hpush.desc (𝟙 B) (𝟙 B) (by simp)

/-- The fold restricts to the identity on the left coprojection. -/
theorem fold_fac_left {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) : s₀ ≫ fold f s₀ s₁ hpush = 𝟙 B :=
  hpush.inl_desc _ _ _

/-- The fold restricts to the identity on the right coprojection. -/
theorem fold_fac_right {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) : s₁ ≫ fold f s₀ s₁ hpush = 𝟙 B :=
  hpush.inr_desc _ _ _

/-- The kernel quotient by the ordinary square and the second-order divided-power ideal,
viewed as a module over the left copy of `B`. -/
abbrev kernelQuotient {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) : Type u :=
  -- Local instance justification (instance diamond): the left coprojection selects the `B`-algebra structure on `B₁`.
  letI : Algebra B B₁ := s₀.toRingHom.toAlgebra
  let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
  let L := K ^ 2 ⊔ B₁.dividedPowers.secondOrderIdeal K
  (K.restrictScalars B) ⧸ (L.restrictScalars B).comap (K.restrictScalars B).subtype

/-- The kernel quotient is the indicated restricted-scalar submodule quotient. -/
theorem kernelQuotient_def {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) :
    kernelQuotient f s₀ s₁ hpush =
      -- Local instance justification (instance diamond): the left coprojection selects the `B`-algebra structure on `B₁`.
      letI : Algebra B B₁ := s₀.toRingHom.toAlgebra
      let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
      let L := K ^ 2 ⊔ B₁.dividedPowers.secondOrderIdeal K
      (K.restrictScalars B) ⧸ (L.restrictScalars B).comap (K.restrictScalars B).subtype := rfl

/-- The fold kernel intersected with the distinguished ideal is stable under divided powers. -/
theorem isSubDPIdeal_kernel {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) :
    DividedPowers.IsSubDPIdeal B₁.dividedPowers
      (RingHom.ker (fold f s₀ s₁ hpush).toRingHom ⊓ B₁.ideal) :=
  isSubDPIdeal_ker B₁.dividedPowers B.dividedPowers (fold f s₀ s₁ hpush).isDPMorphism

/-- The relations used in the kernel quotient are contained in the fold kernel. -/
theorem kernelRelations_le {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) :
    (RingHom.ker (fold f s₀ s₁ hpush).toRingHom) ^ 2 ⊔
        B₁.dividedPowers.secondOrderIdeal (RingHom.ker (fold f s₀ s₁ hpush).toRingHom) ≤
      RingHom.ker (fold f s₀ s₁ hpush).toRingHom := by
  let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
  have hsquare : K ^ 2 ≤ K := Ideal.pow_le_self (by decide)
  refine sup_le hsquare (sup_le ?_ ?_)
  · exact (pow_le_pow_left' inf_le_left 2).trans hsquare
  · rw [Ideal.span_le]
    rintro y ⟨n, x, hn, hx, rfl⟩
    exact ((isSubDPIdeal_kernel f s₀ s₁ hpush).dpow_mem n (by omega) hx).1

/-- The difference of the two coprojections lies in the kernel of the fold. -/
theorem kernelDifference_mem {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (b : B) :
    s₁.toRingHom b - s₀.toRingHom b ∈ RingHom.ker (fold f s₀ s₁ hpush).toRingHom := by
  have h₀ := congrArg (fun g : B ⟶ B ↦ g.toRingHom b) (fold_fac_left f s₀ s₁ hpush)
  have h₁ := congrArg (fun g : B ⟶ B ↦ g.toRingHom b) (fold_fac_right f s₀ s₁ hpush)
  change (fold f s₀ s₁ hpush).toRingHom (s₀.toRingHom b) = b at h₀
  change (fold f s₀ s₁ hpush).toRingHom (s₁.toRingHom b) = b at h₁
  change (fold f s₀ s₁ hpush).toRingHom (s₁.toRingHom b - s₀.toRingHom b) = 0
  rw [map_sub, h₀, h₁, sub_self]

set_option backward.privateInPublic true in
/-- The quotient class of the difference between the two coprojections. -/
private def differenceClass {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (b : B) : kernelQuotient f s₀ s₁ hpush :=
  Submodule.Quotient.mk
    ⟨s₁.toRingHom b - s₀.toRingHom b, kernelDifference_mem f s₀ s₁ hpush b⟩

set_option backward.privateInPublic true in
/-- The difference class is additive. -/
private theorem differenceClass_add {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (b₀ b₁ : B) :
    differenceClass f s₀ s₁ hpush (b₀ + b₁) =
      differenceClass f s₀ s₁ hpush b₀ + differenceClass f s₀ s₁ hpush b₁ := sorry

set_option backward.privateInPublic true in
/-- The difference class respects the scalar action selected by the source morphism. -/
private theorem differenceClass_smul {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (a : A) (b : B) :
    -- Local instance justification (noncanonical choice): the morphism `f` selects one of the possible `A`-algebra structures on `B`.
    letI : Algebra A B := f.toRingHom.toAlgebra
    -- Local instance justification (defeq pin): the quotient's `A`-action must be restriction of its fixed left-copy `B`-action along `f`.
    letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
    differenceClass f s₀ s₁ hpush (a • b) = a • differenceClass f s₀ s₁ hpush b := sorry

set_option backward.privateInPublic true in
/-- The source-linear first-order difference map into the kernel quotient. -/
def kernelDifference {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) :
    -- Local instance justification (noncanonical choice): the morphism `f` selects one of the possible `A`-algebra structures on `B`.
    letI : Algebra A B := f.toRingHom.toAlgebra
    -- Local instance justification (defeq pin): the quotient's `A`-action must be restriction of its fixed left-copy `B`-action along `f`.
    letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
    B →ₗ[A] kernelQuotient f s₀ s₁ hpush :=
  -- Local instance justification (noncanonical choice): the morphism `f` selects one of the possible `A`-algebra structures on `B`.
  letI : Algebra A B := f.toRingHom.toAlgebra
  -- Local instance justification (defeq pin): the quotient's `A`-action must be restriction of its fixed left-copy `B`-action along `f`.
  letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
  { toFun := differenceClass f s₀ s₁ hpush
    map_add' := differenceClass_add f s₀ s₁ hpush
    map_smul' := differenceClass_smul f s₀ s₁ hpush }

/-- The first-order difference map is represented by the difference of the coprojections. -/
theorem kernelDifference_apply {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (b : B) :
    kernelDifference f s₀ s₁ hpush b =
      Submodule.Quotient.mk ⟨s₁.toRingHom b - s₀.toRingHom b,
        kernelDifference_mem f s₀ s₁ hpush b⟩ := rfl

set_option backward.privateInPublic true in
/-- The first-order difference map vanishes on the unit. -/
private theorem kernelDifference_one {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) : kernelDifference f s₀ s₁ hpush 1 = 0 := sorry

set_option backward.privateInPublic true in
/-- The first-order difference map satisfies the Leibniz rule for the left-copy action. -/
private theorem kernelDifference_leibniz {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (a b : B) :
    kernelDifference f s₀ s₁ hpush (a * b) =
      a • kernelDifference f s₀ s₁ hpush b + b • kernelDifference f s₀ s₁ hpush a := sorry

set_option backward.privateInPublic true in
/-- The derivation obtained from the difference of the two coprojections. -/
def kernelDerivation {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) :
    -- Local instance justification (noncanonical choice): the morphism `f` selects one of the possible `A`-algebra structures on `B`.
    letI : Algebra A B := f.toRingHom.toAlgebra
    -- Local instance justification (defeq pin): the quotient's `A`-action must be restriction of its fixed left-copy `B`-action along `f`.
    letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
    Derivation A B (kernelQuotient f s₀ s₁ hpush) :=
  -- Local instance justification (noncanonical choice): the morphism `f` selects one of the possible `A`-algebra structures on `B`.
  letI : Algebra A B := f.toRingHom.toAlgebra
  -- Local instance justification (defeq pin): the quotient's `A`-action must be restriction of its fixed left-copy `B`-action along `f`.
  letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
  { toLinearMap := kernelDifference f s₀ s₁ hpush
    map_one_eq_zero' := kernelDifference_one f s₀ s₁ hpush
    leibniz' := kernelDifference_leibniz f s₀ s₁ hpush }

/-- The kernel derivation has the same underlying function as the first-order difference map. -/
theorem kernelDerivation_apply {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (b : B) :
    kernelDerivation f s₀ s₁ hpush b = kernelDifference f s₀ s₁ hpush b := rfl

set_option backward.privateInPublic true in
/-- The lifted kernel derivation annihilates the divided-power differential relations. -/
private theorem kernelDerivation_relations_le {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) :
    -- Local instance justification (noncanonical choice): the morphism `f` selects the `A`-algebra structure required by Kähler differentials.
    letI : Algebra A B := f.toRingHom.toAlgebra
    -- Local instance justification (defeq pin): the restricted quotient action must coincide with the action in the kernel derivation.
    letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
    -- Local instance justification (defeq pin): `liftKaehlerDifferential` requires the scalar tower for this morphism-selected restricted action.
    letI : IsScalarTower A B (kernelQuotient f s₀ s₁ hpush) := IsScalarTower.of_compHom A B _
    KaehlerDifferential.DeRham.dividedPowerRelations f.toRingHom B.dividedPowers ≤
      LinearMap.ker (kernelDerivation f s₀ s₁ hpush).liftKaehlerDifferential := sorry

set_option backward.privateInPublic true in
/-- The canonical comparison map from divided-power differentials to the kernel quotient. -/
def kernelComparison {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) :
    KaehlerDifferential.DeRham.dividedPowerDifferential f.toRingHom B.dividedPowers →ₗ[B]
      kernelQuotient f s₀ s₁ hpush :=
  -- Local instance justification (noncanonical choice): the morphism `f` selects the `A`-algebra structure required by Kähler differentials.
  letI : Algebra A B := f.toRingHom.toAlgebra
  -- Local instance justification (defeq pin): the restricted quotient action must coincide with the action in the kernel derivation.
  letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
  -- Local instance justification (defeq pin): `liftKaehlerDifferential` requires the scalar tower for this morphism-selected restricted action.
  letI : IsScalarTower A B (kernelQuotient f s₀ s₁ hpush) := IsScalarTower.of_compHom A B _
  (KaehlerDifferential.DeRham.dividedPowerRelations f.toRingHom B.dividedPowers).liftQ
    (kernelDerivation f s₀ s₁ hpush).liftKaehlerDifferential
    (kernelDerivation_relations_le f s₀ s₁ hpush)

/-- The comparison sends the universal divided-power differential of `b` to its difference class. -/
theorem kernelComparison_apply {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) (b : B) :
    kernelComparison f s₀ s₁ hpush
        (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
          f.toRingHom B.dividedPowers b) = kernelDifference f s₀ s₁ hpush b := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  -- Use the restricted left-copy action, as in `kernelComparison`.
  letI : Module A (kernelQuotient f s₀ s₁ hpush) := Module.compHom _ f.toRingHom
  letI : IsScalarTower A B (kernelQuotient f s₀ s₁ hpush) := IsScalarTower.of_compHom A B _
  change (kernelDerivation f s₀ s₁ hpush).liftKaehlerDifferential
    (KaehlerDifferential.D A B b) = _
  exact Derivation.liftKaehlerDifferential_comp_D (kernelDerivation f s₀ s₁ hpush) b

/-- The constant and Taylor sections agree on the base of the self-pushout. -/
theorem kernelTaylor_compatible {A B : DividedPowerRing.{u}} (f : A ⟶ B) :
    DPMorphism.comp
      (DividedPowerDifferential.fullInclusionDPMorphism f.toRingHom B.dividedPowers) f =
    DPMorphism.comp
      (DividedPowerDifferential.fullTaylorDPMorphism f.toRingHom B.dividedPowers) f := by
  apply DFunLike.ext
  intro a
  exact congrArg (fun g => g a)
    (DividedPowerDifferential.taylorHom_comp_base f.toRingHom B.dividedPowers).symm

/-- The self-pushout maps to the square-zero differential extension by the
constant section on the left and the Taylor section on the right. -/
def kernelTaylor {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) :
    B₁ ⟶ DividedPowerDifferential.fullExtensionRing f.toRingHom B.dividedPowers :=
  hpush.desc (DividedPowerDifferential.fullInclusionDPMorphism f.toRingHom B.dividedPowers)
    (DividedPowerDifferential.fullTaylorDPMorphism f.toRingHom B.dividedPowers)
    (kernelTaylor_compatible f)

set_option backward.isDefEq.respectTransparency false in
/-- The first Taylor coordinate is the fold map of the self-pushout. -/
theorem kernelTaylor_fst {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) (x : B₁) :
    (kernelTaylor f s₀ s₁ hpush x).fst = fold f s₀ s₁ hpush x := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  let π : DividedPowerDifferential.fullExtensionRing f.toRingHom B.dividedPowers ⟶ B :=
    DividedPowerDifferential.fullProjectionDPMorphism f.toRingHom B.dividedPowers
  have h : kernelTaylor f s₀ s₁ hpush ≫ π = fold f s₀ s₁ hpush := by
    apply hpush.hom_ext
    · rw [← Category.assoc, kernelTaylor, hpush.inl_desc, fold_fac_left]
      rfl
    · rw [← Category.assoc, kernelTaylor, hpush.inr_desc, fold_fac_right]
      change DPMorphism.comp π
        (DividedPowerDifferential.fullTaylorDPMorphism f.toRingHom B.dividedPowers) =
          DPMorphism.id B.dividedPowers
      apply DFunLike.ext
      intro b
      change b + 0 = b
      exact add_zero b
  exact congrArg (fun g : B₁ ⟶ B ↦ g.toRingHom x) h

/-- On the fold kernel, the second coordinate of the Taylor cocone is linear
for the action selected by the left coprojection. -/
theorem kernelTaylor_snd_smul {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) (b : B)
    (x : RingHom.ker (fold f s₀ s₁ hpush).toRingHom) :
    (kernelTaylor f s₀ s₁ hpush (s₀.toRingHom b * x.val)).snd =
      b • (kernelTaylor f s₀ s₁ hpush x.val).snd := by
  have h := congrArg (fun g : B ⟶
      DividedPowerDifferential.fullExtensionRing f.toRingHom B.dividedPowers => g.toRingHom b)
    (hpush.inl_desc
      (DividedPowerDifferential.fullInclusionDPMorphism f.toRingHom B.dividedPowers)
      (DividedPowerDifferential.fullTaylorDPMorphism f.toRingHom B.dividedPowers)
      (kernelTaylor_compatible f))
  change (kernelTaylor f s₀ s₁ hpush).toRingHom (s₀.toRingHom b) = TrivSqZeroExt.inl b at h
  change ((kernelTaylor f s₀ s₁ hpush).toRingHom (s₀.toRingHom b * x.val)).snd = _
  rw [map_mul, h]
  change b • (kernelTaylor f s₀ s₁ hpush x.val).snd +
    MulOpposite.op (kernelTaylor f s₀ s₁ hpush x.val).fst •
      (0 : KaehlerDifferential.DeRham.dividedPowerDifferential f.toRingHom B.dividedPowers) = _
  rw [smul_zero, add_zero]

/-- Restrict the second coordinate of the Taylor cocone to the fold kernel. -/
def kernelTaylorLinear {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) :
    letI : Algebra B B₁ := s₀.toRingHom.toAlgebra
    ((RingHom.ker (fold f s₀ s₁ hpush).toRingHom).restrictScalars B) →ₗ[B]
      KaehlerDifferential.DeRham.dividedPowerDifferential f.toRingHom B.dividedPowers :=
  letI : Algebra B B₁ := s₀.toRingHom.toAlgebra
  { toFun := fun x => (kernelTaylor f s₀ s₁ hpush x.val).snd
    map_add' := fun x y => by
      change ((kernelTaylor f s₀ s₁ hpush).toRingHom (x.val + y.val)).snd = _
      rw [map_add]
      rfl
    map_smul' := kernelTaylor_snd_smul f s₀ s₁ hpush }

/-- The Taylor map annihilates the ordinary and divided-power second-order ideals
of the fold kernel. -/
theorem kernelTaylor_relations_le {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) :
    let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
    K ^ 2 ⊔ B₁.dividedPowers.secondOrderIdeal K ≤
      RingHom.ker (kernelTaylor f s₀ s₁ hpush).toRingHom := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  let Ω := KaehlerDifferential.DeRham.dividedPowerDifferential f.toRingHom B.dividedPowers
  letI : Module Bᵐᵒᵖ Ω := Module.CommOpposite.module B Ω
  letI : IsCentralScalar B Ω := Module.CommOpposite.isCentralScalar B Ω
  let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
  let τ : B₁ →+* TrivSqZeroExt B Ω := (kernelTaylor f s₀ s₁ hpush).toRingHom
  have hfst (x : B₁) (hx : x ∈ K) : (τ x).fst = 0 :=
    (kernelTaylor_fst f s₀ s₁ hpush x).trans hx
  have hkernel (x : B₁) (hx : x ∈ K) : τ x = TrivSqZeroExt.inr (τ x).snd := by
    apply TrivSqZeroExt.ext
    · exact hfst x hx
    · rfl
  have hsquare : K ^ 2 ≤ RingHom.ker τ := by
    rw [pow_two, Ideal.mul_le]
    intro x hx y hy
    change τ (x * y) = 0
    rw [map_mul, hkernel x hx, hkernel y hy, TrivSqZeroExt.inr_mul_inr]
  have hsecond : B₁.dividedPowers.secondOrderIdeal K ≤ RingHom.ker τ := by
    apply sup_le
    · exact (pow_le_pow_left' inf_le_left 2).trans hsquare
    · rw [Ideal.span_le]
      rintro y ⟨n, x, hn, hx, rfl⟩
      change (kernelTaylor f s₀ s₁ hpush).toRingHom (B₁.dividedPowers.dpow n x) = 0
      rw [(kernelTaylor f s₀ s₁ hpush).isDPMorphism.map_dpow hx.2]
      change (DividedPowers.TrivSqZeroExt.dividedPowers Ω B.dividedPowers).dpow n (τ x) = 0
      have heq : τ x = TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr (τ x).snd := by
        rw [TrivSqZeroExt.inl_zero, zero_add]
        exact hkernel x hx.1
      rw [heq, DividedPowers.TrivSqZeroExt.dividedPowers_apply _ _ 0 (Submodule.zero_mem _) _]
      have hn0 : n ≠ 0 := by omega
      have hn1 : n - 1 ≠ 0 := by omega
      simp [DividedPowers.TrivSqZeroExt.dpowPred, hn0,
        B.dividedPowers.dpow_eval_zero hn0, B.dividedPowers.dpow_eval_zero hn1]
  exact sup_le hsquare hsecond

/-- The Taylor cocone kills ordinary squares and divided powers of order at
least two in the fold kernel, because its kernel coordinate is square zero. -/
theorem kernelTaylorLinear_relations_le {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) :
    letI : Algebra B B₁ := s₀.toRingHom.toAlgebra
    let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
    let L := K ^ 2 ⊔ B₁.dividedPowers.secondOrderIdeal K
    (L.restrictScalars B).comap (K.restrictScalars B).subtype ≤
      LinearMap.ker (kernelTaylorLinear f s₀ s₁ hpush) := by
  letI : Algebra B B₁ := s₀.toRingHom.toAlgebra
  let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
  change ((K ^ 2 ⊔ B₁.dividedPowers.secondOrderIdeal K).restrictScalars B).comap
    (K.restrictScalars B).subtype ≤ LinearMap.ker (kernelTaylorLinear f s₀ s₁ hpush)
  intro x hx
  have hzero : (kernelTaylor f s₀ s₁ hpush).toRingHom x.val = 0 :=
    kernelTaylor_relations_le f s₀ s₁ hpush hx
  change ((kernelTaylor f s₀ s₁ hpush).toRingHom x.val).snd = 0
  exact congrArg TrivSqZeroExt.snd hzero

/-- The explicit reverse comparison: take the second Taylor coordinate and
pass to the quotient by the ordinary and divided-power square relations. -/
def kernelComparisonInverse {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) :
    kernelQuotient f s₀ s₁ hpush →ₗ[B]
      KaehlerDifferential.DeRham.dividedPowerDifferential f.toRingHom B.dividedPowers :=
  letI : Algebra B B₁ := s₀.toRingHom.toAlgebra
  let K := RingHom.ker (fold f s₀ s₁ hpush).toRingHom
  let L := K ^ 2 ⊔ B₁.dividedPowers.secondOrderIdeal K
  ((L.restrictScalars B).comap (K.restrictScalars B).subtype).liftQ
    (kernelTaylorLinear f s₀ s₁ hpush) (kernelTaylorLinear_relations_le f s₀ s₁ hpush)

/-- The reverse comparison evaluates a kernel representative by its second Taylor coordinate. -/
@[simp]
theorem kernelComparisonInverse_mk {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁)
    (x : RingHom.ker (fold f s₀ s₁ hpush).toRingHom) :
    kernelComparisonInverse f s₀ s₁ hpush (Submodule.Quotient.mk x) =
      (kernelTaylor f s₀ s₁ hpush x.val).snd := rfl

/-- The explicit inverse sends the difference of the two coprojections to the
universal divided-power differential. -/
@[simp]
theorem kernelComparisonInverse_difference {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) (b : B) :
    kernelComparisonInverse f s₀ s₁ hpush (kernelDifference f s₀ s₁ hpush b) =
      KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
        f.toRingHom B.dividedPowers b := by
  have h₀ := congrArg (fun g : B ⟶
      DividedPowerDifferential.fullExtensionRing f.toRingHom B.dividedPowers => g.toRingHom b)
    (hpush.inl_desc
      (DividedPowerDifferential.fullInclusionDPMorphism f.toRingHom B.dividedPowers)
      (DividedPowerDifferential.fullTaylorDPMorphism f.toRingHom B.dividedPowers)
      (kernelTaylor_compatible f))
  have h₁ := congrArg (fun g : B ⟶
      DividedPowerDifferential.fullExtensionRing f.toRingHom B.dividedPowers => g.toRingHom b)
    (hpush.inr_desc
      (DividedPowerDifferential.fullInclusionDPMorphism f.toRingHom B.dividedPowers)
      (DividedPowerDifferential.fullTaylorDPMorphism f.toRingHom B.dividedPowers)
      (kernelTaylor_compatible f))
  change (kernelTaylor f s₀ s₁ hpush).toRingHom (s₀.toRingHom b) = TrivSqZeroExt.inl b at h₀
  change (kernelTaylor f s₀ s₁ hpush).toRingHom (s₁.toRingHom b) =
    TrivSqZeroExt.inl b + TrivSqZeroExt.inr
      (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
        f.toRingHom B.dividedPowers b) at h₁
  change ((kernelTaylor f s₀ s₁ hpush).toRingHom
    (s₁.toRingHom b - s₀.toRingHom b)).snd = _
  rw [map_sub, h₀, h₁]
  change (0 + KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
    f.toRingHom B.dividedPowers b) - 0 = _
  simp

/-- The second Taylor coordinate recovers a divided-power differential. -/
theorem kernelComparisonInverse_comparison {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁)
    (ω : KaehlerDifferential.DeRham.dividedPowerDifferential f.toRingHom B.dividedPowers) :
    kernelComparisonInverse f s₀ s₁ hpush (kernelComparison f s₀ s₁ hpush ω) = ω := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  have h : (kernelComparisonInverse f s₀ s₁ hpush).comp
      (kernelComparison f s₀ s₁ hpush) = LinearMap.id := by
    apply (KaehlerDifferential.DeRham.dividedPowerRelations f.toRingHom B.dividedPowers).linearMap_qext
    apply Derivation.liftKaehlerDifferential_unique
    ext b
    change kernelComparisonInverse f s₀ s₁ hpush
      (kernelComparison f s₀ s₁ hpush
        (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
          f.toRingHom B.dividedPowers b)) = _
    rw [kernelComparison_apply, kernelComparisonInverse_difference]
    rfl
  exact LinearMap.congr_fun h ω

/-- The comparison recovers a kernel class from its second Taylor coordinate. -/
theorem kernelComparison_comparisonInverse {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁)
    (x : kernelQuotient f s₀ s₁ hpush) :
    kernelComparison f s₀ s₁ hpush (kernelComparisonInverse f s₀ s₁ hpush x) = x := sorry

/-- The canonical comparison from divided-power differentials to the fold-kernel quotient is bijective. -/
theorem kernelComparison_bijective {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B) (s₀ s₁ : B ⟶ B₁)
    (hpush : IsPushout f f s₀ s₁) : Function.Bijective (kernelComparison f s₀ s₁ hpush) :=
  ⟨Function.LeftInverse.injective (kernelComparisonInverse_comparison f s₀ s₁ hpush),
    Function.RightInverse.surjective (kernelComparison_comparisonInverse f s₀ s₁ hpush)⟩

/-- The canonical linear equivalence from divided-power differentials to the conormal
quotient of a divided-power self-pushout. -/
noncomputable def kernelComparisonEquiv {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) :
    KaehlerDifferential.DeRham.dividedPowerDifferential f.toRingHom B.dividedPowers ≃ₗ[B]
      kernelQuotient f s₀ s₁ hpush :=
  { kernelComparison f s₀ s₁ hpush with
    invFun := kernelComparisonInverse f s₀ s₁ hpush
    left_inv := kernelComparisonInverse_comparison f s₀ s₁ hpush
    right_inv := kernelComparison_comparisonInverse f s₀ s₁ hpush }

/-- The canonical equivalence sends the universal divided-power differential of `b` to its
first-order difference class in the conormal quotient. -/
theorem kernelComparisonEquiv_apply {A B B₁ : DividedPowerRing.{u}} (f : A ⟶ B)
    (s₀ s₁ : B ⟶ B₁) (hpush : IsPushout f f s₀ s₁) (b : B) :
    kernelComparisonEquiv f s₀ s₁ hpush
        (KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
          f.toRingHom B.dividedPowers b) =
      kernelDifference f s₀ s₁ hpush b :=
  kernelComparison_apply f s₀ s₁ hpush b

end DividedPowerRing.Pushout

end
