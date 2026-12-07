module

public import ReasLib.Algebra.Module.IdealPower.ModuleCat
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Comparison
public import ReasLib.LinearAlgebra.Quotient.Representative

/-!
# Quotient Hom-to-sections comparison over an affine ideal complement

This is the quotient counterpart of the Hom comparison API.  It uses the
canonical ideal-power torsion quotients and keeps an explicit finite generating
family available for applications that already carry cover data.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry PrimeSpectrum
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A] {I : Ideal A}

set_option backward.isDefEq.respectTransparency false in
/-- A function invertible on an open acts injectively on sections of a tilde module. -/
theorem tildePresheaf_isSMulRegular_of_le_basicOpen (M : ModuleCat A)
    {U : (Spec (.of A)).Opens} {f : A} (hU : U ≤ PrimeSpectrum.basicOpen f) :
    IsSMulRegular ((tildePresheaf M).obj (op U) : Type u) f := by
  letI : Module A Γ(AlgebraicGeometry.tilde (R := CommRingCat.of A) M, U) :=
    inferInstanceAs (Module A ((tildePresheaf M).obj (op U) : Type u))
  exact isSMulRegular_of_le_basicOpen (R := CommRingCat.of A)
    (M := AlgebraicGeometry.tilde (R := CommRingCat.of A) M) hU

set_option backward.isDefEq.respectTransparency false in
/-- Powers of a function invertible on an open can be cancelled on tilde sections. -/
theorem tildePresheaf_smul_pow_cancel (M : ModuleCat A)
    {U : (Spec (.of A)).Opens} {f : A} (hU : U ≤ PrimeSpectrum.basicOpen f)
    (n : ℕ) {x y : ((tildePresheaf M).obj (op U) : Type u)}
    (h : f ^ n • x = f ^ n • y) : x = y :=
  (tildePresheaf_isSMulRegular_of_le_basicOpen M hU).pow n h

set_option backward.isDefEq.respectTransparency false in
/-- The basic-open localization equivalence sends a fraction with denominator one to the
restriction of its numerator. -/
theorem tildeBasicOpenIsoOfCommRingCat_mk_one {R : CommRingCat.{u}}
    (M : ModuleCat R) (f : R) (x : M) :
    tildeBasicOpenIsoOfCommRingCat (R := R) M f (LocalizedModule.mk x 1) =
      (AlgebraicGeometry.tilde.toOpen (R := R) M (PrimeSpectrum.basicOpen f)).hom x := by
  exact IsLocalizedModule.iso_mk_one (Submonoid.powers f)
    (AlgebraicGeometry.tilde.toOpen (R := R) M (PrimeSpectrum.basicOpen f)).hom x

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying a basic-open power fraction by its denominator recovers the numerator section. -/
theorem tildeBasicOpenPowerSection_smul_denominator (M : ModuleCat A) (f : A) (n : ℕ) (x : M) :
    f ^ n • tildeBasicOpenPowerSection M f n x =
      (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M (PrimeSpectrum.basicOpen f)).hom x := by
  unfold tildeBasicOpenPowerSection
  rw [← _root_.map_smul]
  change tildeBasicOpenIso M f
    ((⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) •
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap (Submonoid.powers f) M) x
        (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)) = _
  rw [IsLocalizedModule.mk'_cancel']
  exact tildeBasicOpenIsoOfCommRingCat_mk_one (R := CommRingCat.of A) M f x

set_option backward.isDefEq.respectTransparency false in
/-- The denominator identity for a power fraction persists after restriction to a smaller open. -/
theorem tildeBasicOpenPowerSection_restrict_smul_denominator
    (M : ModuleCat A) (f : A) (n : ℕ) (x : M)
    {U : (Spec (.of A)).Opens} (hU : U ≤ PrimeSpectrum.basicOpen f) :
    f ^ n • (tildePresheaf M).map (homOfLE hU).op
        (tildeBasicOpenPowerSection M f n x) =
      (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M U).hom x := by
  rw [← ((tildePresheaf M).map (homOfLE hU).op).hom.map_smul,
    tildeBasicOpenPowerSection_smul_denominator]
  exact ConcreteCategory.congr_hom
    (AlgebraicGeometry.tilde.toOpen_res (R := CommRingCat.of A) M _ U (homOfLE hU)) x

set_option backward.isDefEq.respectTransparency false in
/-- Elements equal modulo ideal-power torsion have equal images on an open contained in
`D(f)` for an element `f` of the ideal. -/
theorem tildeToOpen_eq_of_powerAnnihilatedQuotient_eq (M : ModuleCat A) (n : ℕ)
    {U : (Spec (.of A)).Opens} {f : A} (hf : f ∈ I)
    (hU : U ≤ PrimeSpectrum.basicOpen f) {x y : M}
    (hxy : (I.powerAnnihilatedSubmodule M n).mkQ x =
      (I.powerAnnihilatedSubmodule M n).mkQ y) :
    (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M U).hom x =
      (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M U).hom y := by
  have hmem : x - y ∈ I.powerAnnihilatedSubmodule M n :=
    (Submodule.Quotient.eq _).mp hxy
  have h : f ^ n • (x - y) = 0 :=
    (Submodule.mem_torsionBySet_iff _ _).mp hmem
      ⟨f ^ n, Ideal.pow_mem_pow hf n⟩
  apply tildePresheaf_smul_pow_cancel M (U := U) (f := f) hU n
  have heq : f ^ n • x = f ^ n • y := sub_eq_zero.mp (by rwa [← smul_sub])
  simpa only [_root_.map_smul] using congrArg
    (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M U).hom heq

set_option backward.isDefEq.respectTransparency false in
/-- Power fractions agree on an intersection when their cross products agree modulo
ideal-power torsion. -/
theorem tildeBasicOpenPowerSection_inf_eq_of_powerAnnihilatedQuotient_eq
    (M : ModuleCat A) (n : ℕ) {f g : A}
    (hf : f ∈ I) {x y : M}
    (hxy : (I.powerAnnihilatedSubmodule M n).mkQ (g ^ n • x) =
      (I.powerAnnihilatedSubmodule M n).mkQ (f ^ n • y)) :
    (tildePresheaf M).map (TopologicalSpace.Opens.infLELeft
        (PrimeSpectrum.basicOpen f) (PrimeSpectrum.basicOpen g)).op
        (tildeBasicOpenPowerSection M f n x) =
      (tildePresheaf M).map (TopologicalSpace.Opens.infLERight
        (PrimeSpectrum.basicOpen f) (PrimeSpectrum.basicOpen g)).op
        (tildeBasicOpenPowerSection M g n y) := by
  apply tildePresheaf_smul_pow_cancel M
    (U := PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g) (f := f) inf_le_left n
  apply tildePresheaf_smul_pow_cancel M
    (U := PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g) (f := g) inf_le_right n
  let U := PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g
  let ρ := (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M U).hom
  calc
    _ = g ^ n • ρ x := congrArg (fun z ↦ g ^ n • z)
      (tildeBasicOpenPowerSection_restrict_smul_denominator M f n x inf_le_left)
    _ = ρ (g ^ n • x) := (ρ.map_smul _ _).symm
    _ = ρ (f ^ n • y) := tildeToOpen_eq_of_powerAnnihilatedQuotient_eq M n hf inf_le_left hxy
    _ = f ^ n • ρ y := ρ.map_smul _ _
    _ = f ^ n • (g ^ n • (tildePresheaf M).map
        (TopologicalSpace.Opens.infLERight (PrimeSpectrum.basicOpen f)
          (PrimeSpectrum.basicOpen g)).op (tildeBasicOpenPowerSection M g n y)) :=
      congrArg (fun z ↦ f ^ n • z)
        (tildeBasicOpenPowerSection_restrict_smul_denominator M g n y inf_le_right).symm
    _ = _ := smul_comm _ _ _

/-- The quotient class evaluated by a stage Hom map at the powered generator `fᵢ^n`. -/
noncomputable def idealPowerQuotientHomLocalClassUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) (i : G.Index) :
    M ⧸ I.powerAnnihilatedSubmodule M n :=
  φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩

/-- The chosen numerator used by the quotient-Hom local section represents the prescribed quotient
class.  Downstream proofs should use this specification rather than unfold the choice. -/
noncomputable def idealPowerQuotientHomLocalRepresentativeUsing
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ)
    (φ : I.powerQuotientHom M n) (i : G.Index) : M :=
  Submodule.quotientRepresentative
    (I.powerAnnihilatedSubmodule M n)
    (idealPowerQuotientHomLocalClassUsing G M n φ i)

/-- The chosen local representative maps to the prescribed quotient class.  Downstream proofs
should use this specification rather than unfold the representative choice. -/
@[simp]
theorem idealPowerQuotientHomLocalRepresentativeUsing_mkQ (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) (i : G.Index) :
    (I.powerAnnihilatedSubmodule M n).mkQ
        (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i) =
      idealPowerQuotientHomLocalClassUsing G M n φ i := by
  exact Classical.choose_spec (Submodule.mkQ_surjective
    (I.powerAnnihilatedSubmodule M n) (idealPowerQuotientHomLocalClassUsing G M n φ i))

set_option backward.isDefEq.respectTransparency false in
/-- The local representatives of a quotient Hom stage satisfy the cross multiplication
identity modulo ideal-power torsion. -/
theorem idealPowerQuotientHomLocalRepresentativeUsing_cross_mkQ
    (G H : I.FiniteGeneratingFamily) (M : ModuleCat A)
    (n : ℕ) (φ : I.powerQuotientHom M n) (i : G.Index) (j : H.Index) :
    (I.powerAnnihilatedSubmodule M n).mkQ
        ((H.generator j) ^ n • idealPowerQuotientHomLocalRepresentativeUsing G M n φ i) =
      (I.powerAnnihilatedSubmodule M n).mkQ
        ((G.generator i) ^ n • idealPowerQuotientHomLocalRepresentativeUsing H M n φ j) := by
  rw [_root_.map_smul, _root_.map_smul, idealPowerQuotientHomLocalRepresentativeUsing_mkQ,
    idealPowerQuotientHomLocalRepresentativeUsing_mkQ]
  unfold idealPowerQuotientHomLocalClassUsing
  rw [← _root_.map_smul, ← _root_.map_smul]
  congr 1
  apply Subtype.ext
  exact mul_comm _ _

/-- The local section on the `i`-th basic open associated to a map
`I^n →ₗ[A] M / M_n`, using an explicit finite generating family of `I`. -/
noncomputable def idealPowerQuotientHomLocalSectionUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) (i : G.Index) :
    ((tildePresheaf M).obj (Opposite.op (G.basicOpen i)) : Type u) :=
  tildeBasicOpenPowerSection M (G.generator i) n
    (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i)

set_option backward.isDefEq.respectTransparency false in
/-- Equality in an ideal-power annihilated quotient gives equal local sections on the
corresponding basic open. -/
theorem tildeBasicOpenPowerSection_eq_of_powerAnnihilatedQuotient_eq
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ)
    (i : G.Index) {x y : M}
    (hxy : (I.powerAnnihilatedSubmodule M n).mkQ x =
      (I.powerAnnihilatedSubmodule M n).mkQ y) :
    tildeBasicOpenPowerSection M (G.generator i) n x =
      tildeBasicOpenPowerSection M (G.generator i) n y := by
  apply tildePresheaf_smul_pow_cancel M (f := G.generator i) le_rfl n
  rw [tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n,
    tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n]
  exact tildeToOpen_eq_of_powerAnnihilatedQuotient_eq M n (G.generator_mem i) le_rfl hxy

set_option backward.isDefEq.respectTransparency false in
/-- The quotient local fractions associated to an ideal-power Hom map are compatible on the
chosen basic-open cover. -/
theorem idealPowerQuotientHomLocalSectionUsing_compatible (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) :
    TopCat.Presheaf.IsCompatible
      (tildePresheaf M)
      G.basicOpen
      (idealPowerQuotientHomLocalSectionUsing G M n φ) := by
  intro i j
  exact tildeBasicOpenPowerSection_inf_eq_of_powerAnnihilatedQuotient_eq M n (G.generator_mem i)
    (idealPowerQuotientHomLocalRepresentativeUsing_cross_mkQ G G M n φ i j)

/-- The finite-cover stage data for the quotient ideal-power Hom comparison.  It records only
the quotient-valued local-fraction formula and its compatibility. -/
noncomputable def idealPowerQuotientHomStageUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) : IdealComplementStage G M where
  stage := I.powerQuotientHomModuleStage M
  transition := fun n ↦ I.powerQuotientHomModuleTransition M n
  localSection := fun n φ i ↦ idealPowerQuotientHomLocalSectionUsing G M n φ i
  compatible := fun n φ ↦ idealPowerQuotientHomLocalSectionUsing_compatible G M n φ

set_option backward.isDefEq.respectTransparency false in
/-- The canonical glued sections of the quotient ideal-power Hom stage are linear and commute
with its transition maps. -/
theorem idealPowerQuotientHomStageUsing_isLinear (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) : (idealPowerQuotientHomStageUsing G M).IsLinear := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerQuotientHomStageUsing G M).gluedSection n 0) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op 0
    rw [IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M),
      _root_.map_zero]
    change tildeBasicOpenPowerSection M (G.generator i) n
      (idealPowerQuotientHomLocalRepresentativeUsing G M n 0 i) = 0
    apply tildePresheaf_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl n
    rw [tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n, smul_zero]
    have hq : (I.powerAnnihilatedSubmodule M n).mkQ
        (idealPowerQuotientHomLocalRepresentativeUsing G M n 0 i) =
        (I.powerAnnihilatedSubmodule M n).mkQ 0 := by
      rw [idealPowerQuotientHomLocalRepresentativeUsing_mkQ]
      rfl
    exact (tildeToOpen_eq_of_powerAnnihilatedQuotient_eq M n
      (G.generator_mem i) le_rfl hq).trans (_root_.map_zero _)
  · intro n φ ψ
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerQuotientHomStageUsing G M).gluedSection n (φ + ψ)) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerQuotientHomStageUsing G M).gluedSection n φ +
          (idealPowerQuotientHomStageUsing G M).gluedSection n ψ)
    rw [_root_.map_add,
      IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M)]
    change tildeBasicOpenPowerSection M (G.generator i) n
        (idealPowerQuotientHomLocalRepresentativeUsing G M n (φ + ψ) i) =
      tildeBasicOpenPowerSection M (G.generator i) n
          (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i) +
        tildeBasicOpenPowerSection M (G.generator i) n
          (idealPowerQuotientHomLocalRepresentativeUsing G M n ψ i)
    apply tildePresheaf_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl n
    rw [tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n, smul_add,
      tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n,
      tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n,
      ← (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M
        (PrimeSpectrum.basicOpen (G.generator i))).hom.map_add]
    apply tildeToOpen_eq_of_powerAnnihilatedQuotient_eq M n (G.generator_mem i) le_rfl
    rw [_root_.map_add, idealPowerQuotientHomLocalRepresentativeUsing_mkQ,
      idealPowerQuotientHomLocalRepresentativeUsing_mkQ,
      idealPowerQuotientHomLocalRepresentativeUsing_mkQ]
    rfl
  · intro n a φ
    change (idealPowerQuotientHomStageUsing G M).gluedSection n (a • φ) =
      a • (idealPowerQuotientHomStageUsing G M).gluedSection n φ
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerQuotientHomStageUsing G M).gluedSection n (a • φ)) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        (a • (idealPowerQuotientHomStageUsing G M).gluedSection n φ)
    rw [_root_.map_smul, IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M)]
    change tildeBasicOpenPowerSection M (G.generator i) n
        (idealPowerQuotientHomLocalRepresentativeUsing G M n (a • φ) i) =
      a • tildeBasicOpenPowerSection M (G.generator i) n
        (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i)
    apply tildePresheaf_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl n
    rw [tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n,
      smul_comm ((G.generator i) ^ n) a,
      tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n,
      ← (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M
        (PrimeSpectrum.basicOpen (G.generator i))).hom.map_smul]
    apply tildeToOpen_eq_of_powerAnnihilatedQuotient_eq M n (G.generator_mem i) le_rfl
    rw [_root_.map_smul, idealPowerQuotientHomLocalRepresentativeUsing_mkQ,
      idealPowerQuotientHomLocalRepresentativeUsing_mkQ]
    rfl
  · intro n φ
    change I.powerQuotientHom M n at φ
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerQuotientHomStageUsing G M).gluedSection (n + 1)
          ((I.powerQuotientHomModuleTransition M n).hom φ)) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerQuotientHomStageUsing G M).gluedSection n φ)
    rw [IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M)]
    change tildeBasicOpenPowerSection M (G.generator i) (n + 1)
        (idealPowerQuotientHomLocalRepresentativeUsing G M (n + 1)
          ((I.powerQuotientHomModuleTransition M n).hom φ) i) =
      tildeBasicOpenPowerSection M (G.generator i) n
        (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i)
    apply tildePresheaf_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl (n + 1)
    rw [tildeBasicOpenPowerSection_smul_denominator M (G.generator i) (n + 1),
      pow_succ', mul_smul,
      tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n,
      ← (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M
        (PrimeSpectrum.basicOpen (G.generator i))).hom.map_smul]
    apply tildeToOpen_eq_of_powerAnnihilatedQuotient_eq M (n + 1) (G.generator_mem i) le_rfl
    rw [_root_.map_smul, idealPowerQuotientHomLocalRepresentativeUsing_mkQ]
    have hrep : (I.powerAnnihilatedSubmodule M (n + 1)).mkQ
        (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i) =
        I.powerQuotientHomQuotientMap M n
          (idealPowerQuotientHomLocalClassUsing G M n φ i) :=
      congrArg (I.powerQuotientHomQuotientMap M n)
        (idealPowerQuotientHomLocalRepresentativeUsing_mkQ G M n φ i)
    rw [hrep, ← _root_.map_smul]
    change I.powerQuotientHomQuotientMap M n
        (φ ⟨(G.generator i) ^ (n + 1),
          (Ideal.pow_le_pow_right n.le_succ)
            (Ideal.pow_mem_pow (G.generator_mem i) (n + 1))⟩) =
      I.powerQuotientHomQuotientMap M n
        ((G.generator i) • φ ⟨(G.generator i) ^ n,
          Ideal.pow_mem_pow (G.generator_mem i) n⟩)
    rw [← _root_.map_smul]
    congr 2
    apply Subtype.ext
    exact pow_succ' _ _

/-- The section of `tilde M` on `Spec A ∖ V(I)` induced by one quotient Hom stage, using an
explicit finite generating family. -/
noncomputable def idealPowerQuotientHomSectionAtStageUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) :
    idealComplementTildeSections I M :=
  (idealPowerQuotientHomStageUsing G M).gluedSection n φ

/-- Restricting a stagewise quotient Hom section to a chosen basic open gives its prescribed
local fraction. -/
theorem idealPowerQuotientHomSectionAtStageUsing_spec (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) (i : G.Index) :
    (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        (idealPowerQuotientHomSectionAtStageUsing G M n φ) =
      idealPowerQuotientHomLocalSectionUsing G M n φ i := by
  exact IdealComplementStage.gluedSection_spec (idealPowerQuotientHomStageUsing G M) n φ i

set_option backward.isDefEq.respectTransparency false in
/-- Adjoining an ideal element to a generating family leaves the glued stage section unchanged. -/
theorem idealPowerQuotientHomSectionAtStageUsing_prepend
    (G : I.FiniteGeneratingFamily) (a : I) (M : ModuleCat A)
    (n : ℕ) (φ : I.powerQuotientHom M n) :
    idealPowerQuotientHomSectionAtStageUsing (G.prepend a) M n φ =
      idealPowerQuotientHomSectionAtStageUsing G M n φ := by
  apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
    (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
    G.idealComplementOpens_le_iSup_basicOpen
  intro i
  exact (idealPowerQuotientHomSectionAtStageUsing_spec (G.prepend a) M n φ i.succ).trans
    (idealPowerQuotientHomSectionAtStageUsing_spec G M n φ i).symm

/-- The stagewise quotient comparison map from `Hom_A(I^n, M / M_n)` to sections on
`Spec A ∖ V(I)`, built from an explicit finite generating family. -/
noncomputable def idealPowerQuotientHomToComplementSectionsStageMapUsing
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    I.powerQuotientHomModuleStage M n ⟶ idealComplementTildeSections I M :=
  IdealComplementStage.IsLinear.stageMap
    (idealPowerQuotientHomStageUsing G M)
    (idealPowerQuotientHomStageUsing_isLinear G M)
    n

/-- Applying the linear quotient stage comparison map gives the section defined by the local
fraction formula. -/
@[simp]
theorem idealPowerQuotientHomToComplementSectionsStageMapUsing_apply
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ)
    (φ : I.powerQuotientHom M n) :
    (idealPowerQuotientHomToComplementSectionsStageMapUsing G M n).hom φ =
      idealPowerQuotientHomSectionAtStageUsing G M n φ := by
  rfl

/-- The stagewise quotient comparison maps commute with their direct-system transition maps. -/
theorem idealPowerQuotientHomToComplementSectionsStageMapUsing_naturality
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    I.powerQuotientHomModuleTransition M n ≫
        idealPowerQuotientHomToComplementSectionsStageMapUsing G M (n + 1) =
      idealPowerQuotientHomToComplementSectionsStageMapUsing G M n := by
  exact IdealComplementStage.IsLinear.stageMap_naturality
    (idealPowerQuotientHomStageUsing G M) (idealPowerQuotientHomStageUsing_isLinear G M) n

set_option backward.isDefEq.respectTransparency false in
/-- The local quotient-Hom fraction formula commutes with morphisms of modules. -/
theorem idealPowerQuotientHomLocalSectionUsing_module_naturality (G : I.FiniteGeneratingFamily)
    {M N : ModuleCat A} (f : M ⟶ N) (n : ℕ) (φ : I.powerQuotientHom M n)
    (i : G.Index) :
    idealPowerQuotientHomLocalSectionUsing G N n
        ((I.powerQuotientHomModuleStageMap f.hom n).hom φ) i =
      (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
          (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom.app
        (op (G.basicOpen i))).hom (idealPowerQuotientHomLocalSectionUsing G M n φ i) := by
  let θ := ((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
    (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom
  apply (tildePresheaf_isSMulRegular_of_le_basicOpen N
    (U := G.basicOpen i) (f := G.generator i) le_rfl).pow n
  change (G.generator i) ^ n • tildeBasicOpenPowerSection N (G.generator i) n
      (idealPowerQuotientHomLocalRepresentativeUsing G N n
        ((I.powerQuotientHomModuleStageMap f.hom n).hom φ) i) =
    (G.generator i) ^ n • (θ.app (op (G.basicOpen i))).hom
      (tildeBasicOpenPowerSection M (G.generator i) n
        (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i))
  rw [← (θ.app (op (G.basicOpen i))).hom.map_smul,
    tildeBasicOpenPowerSection_smul_denominator N (G.generator i) n,
    tildeBasicOpenPowerSection_smul_denominator M (G.generator i) n]
  have hq : (I.powerAnnihilatedSubmodule N n).mkQ
      (idealPowerQuotientHomLocalRepresentativeUsing G N n
        ((I.powerQuotientHomModuleStageMap f.hom n).hom φ) i) =
      (I.powerAnnihilatedSubmodule N n).mkQ
        (f.hom (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i)) := by
    rw [idealPowerQuotientHomLocalRepresentativeUsing_mkQ]
    change I.powerAnnihilatedQuotientMap f.hom n
        (idealPowerQuotientHomLocalClassUsing G M n φ i) = _
    rw [← idealPowerQuotientHomLocalRepresentativeUsing_mkQ G M n φ i]
    rfl
  calc
    _ = (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) N (G.basicOpen i)).hom
        (f.hom (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i)) :=
      tildeToOpen_eq_of_powerAnnihilatedQuotient_eq N n (G.generator_mem i) le_rfl hq
    _ = _ := (ConcreteCategory.congr_hom
      (AlgebraicGeometry.tilde.toOpen_map_app (R := CommRingCat.of A) f (G.basicOpen i))
      (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The stagewise quotient Hom comparison maps are natural in a morphism of `A`-modules. -/
theorem idealPowerQuotientHomToComplementSectionsStageMapUsing_module_naturality
    (G : I.FiniteGeneratingFamily) {M N : ModuleCat A} (f : M ⟶ N) (n : ℕ) :
    I.powerQuotientHomModuleStageMap f.hom n ≫
        idealPowerQuotientHomToComplementSectionsStageMapUsing G N n =
      idealPowerQuotientHomToComplementSectionsStageMapUsing G M n ≫
        idealComplementTildeSectionsMap I f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change idealPowerQuotientHomSectionAtStageUsing G N n
      ((I.powerQuotientHomModuleStageMap f.hom n).hom φ) =
    (idealComplementTildeSectionsMap I f).hom
      (idealPowerQuotientHomSectionAtStageUsing G M n φ)
  apply (tildeSheaf N).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
    (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
    G.idealComplementOpens_le_iSup_basicOpen
  intro i
  rw [idealPowerQuotientHomSectionAtStageUsing_spec]
  have heq :
      (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
          (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom.app
        (op (G.basicOpen i))).hom
        ((tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
          (idealPowerQuotientHomSectionAtStageUsing G M n φ)) =
      (tildePresheaf N).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealComplementTildeSectionsMap I f).hom
          (idealPowerQuotientHomSectionAtStageUsing G M n φ)) :=
    ConcreteCategory.congr_hom
      (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
          (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom.naturality
        (homOfLE (G.basicOpen_le_idealComplementOpens i)).op)
      (idealPowerQuotientHomSectionAtStageUsing G M n φ)
  rw [idealPowerQuotientHomSectionAtStageUsing_spec] at heq
  exact (idealPowerQuotientHomLocalSectionUsing_module_naturality G f n φ i).trans heq

/-- The comparison map from the sequential colimit of `Hom_A(I^n, M / M_n)` to sections on
`Spec A ∖ V(I)`, built from an explicit finite generating family. -/
noncomputable def idealPowerQuotientHomColimitToComplementSectionsUsing
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) :
    colimit (I.powerQuotientHomModuleDiagram M) ⟶ idealComplementTildeSections I M :=
  IdealComplementStage.IsLinear.colimitMap
    (idealPowerQuotientHomStageUsing G M)
    (idealPowerQuotientHomStageUsing_isLinear G M)

/-- The quotient colimit comparison map induced by `G` computes to its stagewise comparison map
on every colimit inclusion. -/
@[reassoc]
theorem idealPowerQuotientHomColimitToComplementSectionsUsing_ι
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    colimit.ι (I.powerQuotientHomModuleDiagram M) n ≫
        idealPowerQuotientHomColimitToComplementSectionsUsing G M =
      idealPowerQuotientHomToComplementSectionsStageMapUsing G M n := by
  exact IdealComplementStage.IsLinear.colimitMap_ι
    (idealPowerQuotientHomStageUsing G M) (idealPowerQuotientHomStageUsing_isLinear G M) n

set_option backward.isDefEq.respectTransparency false in
/-- The quotient Hom colimit comparison maps are natural in a morphism of `A`-modules. -/
theorem idealPowerQuotientHomColimitToComplementSectionsUsing_module_naturality
    (G : I.FiniteGeneratingFamily) {M N : ModuleCat A} (f : M ⟶ N) :
    colim.map (I.powerQuotientHomModuleDiagramMap f.hom) ≫
        idealPowerQuotientHomColimitToComplementSectionsUsing G N =
      idealPowerQuotientHomColimitToComplementSectionsUsing G M ≫
        idealComplementTildeSectionsMap I f := by
  apply colimit.hom_ext
  intro n
  simp only [colimit.ι_map_assoc,
    idealPowerQuotientHomColimitToComplementSectionsUsing_ι,
    idealPowerQuotientHomColimitToComplementSectionsUsing_ι_assoc]
  change I.powerQuotientHomModuleStageMap f.hom n ≫
      idealPowerQuotientHomToComplementSectionsStageMapUsing G N n =
    idealPowerQuotientHomToComplementSectionsStageMapUsing G M n ≫
      idealComplementTildeSectionsMap I f
  exact idealPowerQuotientHomToComplementSectionsStageMapUsing_module_naturality G f n

set_option backward.isDefEq.respectTransparency false in
/-- The stagewise quotient Hom comparison map is independent of the finite generating family
used to construct it. -/
theorem idealPowerQuotientHomToComplementSectionsStageMapUsing_eq
    (G H : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    idealPowerQuotientHomToComplementSectionsStageMapUsing G M n =
      idealPowerQuotientHomToComplementSectionsStageMapUsing H M n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change idealPowerQuotientHomSectionAtStageUsing G M n φ =
    idealPowerQuotientHomSectionAtStageUsing H M n φ
  apply (tildeSheaf M).eq_of_locally_eq' H.basicOpen (idealComplementOpens I)
    (fun i ↦ homOfLE (H.basicOpen_le_idealComplementOpens i))
    H.idealComplementOpens_le_iSup_basicOpen
  intro i
  rw [idealPowerQuotientHomSectionAtStageUsing_spec H M n φ i]
  rw [← idealPowerQuotientHomSectionAtStageUsing_prepend G ⟨H.generator i, H.generator_mem i⟩ M n φ]
  exact idealPowerQuotientHomSectionAtStageUsing_spec
    (G.prepend ⟨H.generator i, H.generator_mem i⟩) M n φ
      ⟨0, Nat.succ_pos G.count⟩

/-- The quotient Hom colimit comparison map is independent of the finite generating family used
to construct it. -/
theorem idealPowerQuotientHomColimitToComplementSectionsUsing_eq
    (G H : I.FiniteGeneratingFamily) (M : ModuleCat A) :
    idealPowerQuotientHomColimitToComplementSectionsUsing G M =
      idealPowerQuotientHomColimitToComplementSectionsUsing H M := by
  apply colimit.hom_ext
  intro n
  rw [idealPowerQuotientHomColimitToComplementSectionsUsing_ι,
    idealPowerQuotientHomColimitToComplementSectionsUsing_ι]
  exact idealPowerQuotientHomToComplementSectionsStageMapUsing_eq G H M n

/-- The stagewise quotient Hom comparison map obtained from a finite-generation witness for `I`. -/
noncomputable def idealPowerQuotientHomToComplementSectionsStageMap (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) (n : ℕ) :
    I.powerQuotientHomModuleStage M n ⟶ idealComplementTildeSections I M :=
  idealPowerQuotientHomToComplementSectionsStageMapUsing
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M n

/-- The convenience stagewise quotient Hom comparison map agrees with the construction using any
explicit finite generating family of `I`. -/
theorem idealPowerQuotientHomToComplementSectionsStageMap_eq_using
    (I : Ideal A) (hI : I.FG) (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    idealPowerQuotientHomToComplementSectionsStageMap I hI M n =
      idealPowerQuotientHomToComplementSectionsStageMapUsing G M n := by
  exact idealPowerQuotientHomToComplementSectionsStageMapUsing_eq
    (Ideal.FiniteGeneratingFamily.ofFG I hI) G M n

/-- The convenience stagewise quotient Hom comparison maps commute with the direct-system
transitions. -/
theorem idealPowerQuotientHomToComplementSectionsStageMap_naturality
    (I : Ideal A) (hI : I.FG) (M : ModuleCat A) (n : ℕ) :
    I.powerQuotientHomModuleTransition M n ≫
        idealPowerQuotientHomToComplementSectionsStageMap I hI M (n + 1) =
      idealPowerQuotientHomToComplementSectionsStageMap I hI M n := by
  exact idealPowerQuotientHomToComplementSectionsStageMapUsing_naturality
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M n

/-- The convenience stagewise quotient Hom comparison maps are natural in a morphism of
`A`-modules. -/
theorem idealPowerQuotientHomToComplementSectionsStageMap_module_naturality
    (I : Ideal A) (hI : I.FG) {M N : ModuleCat A} (f : M ⟶ N) (n : ℕ) :
    I.powerQuotientHomModuleStageMap f.hom n ≫
        idealPowerQuotientHomToComplementSectionsStageMap I hI N n =
      idealPowerQuotientHomToComplementSectionsStageMap I hI M n ≫
        idealComplementTildeSectionsMap I f := by
  exact idealPowerQuotientHomToComplementSectionsStageMapUsing_module_naturality
    (Ideal.FiniteGeneratingFamily.ofFG I hI) f n

/-- The canonical comparison map
`colim_n Hom_A(I^n, M / M_n) → Γ(Spec A ∖ V(I), tilde M)`. -/
noncomputable def idealPowerQuotientHomColimitToComplementSections (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) :
    colimit (I.powerQuotientHomModuleDiagram M) ⟶ idealComplementTildeSections I M :=
  idealPowerQuotientHomColimitToComplementSectionsUsing
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M

/-- The convenience quotient Hom comparison map agrees with the construction using any explicit
finite generating family of `I`. -/
theorem idealPowerQuotientHomColimitToComplementSections_eq_using (I : Ideal A) (hI : I.FG)
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) :
    idealPowerQuotientHomColimitToComplementSections I hI M =
      idealPowerQuotientHomColimitToComplementSectionsUsing G M := by
  exact idealPowerQuotientHomColimitToComplementSectionsUsing_eq
    (Ideal.FiniteGeneratingFamily.ofFG I hI) G M

/-- The canonical quotient-Hom comparison map does not depend on the chosen finite-generation
proof for `I`. -/
theorem idealPowerQuotientHomColimitToComplementSections_eq_of_fg (I : Ideal A)
    {hI hI' : I.FG} (M : ModuleCat A) :
    idealPowerQuotientHomColimitToComplementSections I hI M =
      idealPowerQuotientHomColimitToComplementSections I hI' M := by
  rfl

/-- The stagewise canonical quotient-Hom comparison map does not depend on the finite-generation
proof for `I`. -/
theorem idealPowerQuotientHomToComplementSectionsStageMap_eq_of_fg (I : Ideal A)
    {hI hI' : I.FG} (M : ModuleCat A) (n : ℕ) :
    idealPowerQuotientHomToComplementSectionsStageMap I hI M n =
      idealPowerQuotientHomToComplementSectionsStageMap I hI' M n := by
  rfl

/-- The canonical quotient Hom colimit comparison map is natural in a morphism of `A`-modules. -/
theorem idealPowerQuotientHomColimitToComplementSections_module_naturality
    (I : Ideal A) (hI : I.FG) {M N : ModuleCat A} (f : M ⟶ N) :
    colim.map (I.powerQuotientHomModuleDiagramMap f.hom) ≫
        idealPowerQuotientHomColimitToComplementSections I hI N =
      idealPowerQuotientHomColimitToComplementSections I hI M ≫
        idealComplementTildeSectionsMap I f := by
  exact idealPowerQuotientHomColimitToComplementSectionsUsing_module_naturality
    (Ideal.FiniteGeneratingFamily.ofFG I hI) f

/-- The canonical quotient Hom comparison map restricts to the stage map on every colimit
inclusion. -/
@[reassoc]
theorem idealPowerQuotientHomColimitToComplementSections_ι (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) (n : ℕ) :
    colimit.ι (I.powerQuotientHomModuleDiagram M) n ≫
        idealPowerQuotientHomColimitToComplementSections I hI M =
      idealPowerQuotientHomToComplementSectionsStageMap I hI M n := by
  exact idealPowerQuotientHomColimitToComplementSectionsUsing_ι
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M n

end AlgebraicGeometry.Scheme.Modules

