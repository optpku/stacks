module

public import ReasLib.Algebra.Module.IdealPower.ModuleCat
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Comparison

/-!
# Hom-to-sections comparison over an affine ideal complement

The core API is parameterized by an explicit finite generating family of the
ideal.  The `I.FG` convenience maps select such a family only at the outermost
boundary, so downstream arguments can retain their own cover data when needed.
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
private theorem idealPowerHom_smul_pow_cancel (M : ModuleCat A)
    {U : (Spec (.of A)).Opens} {f : A} (hU : U ≤ PrimeSpectrum.basicOpen f)
    (n : ℕ) {x y : ((tildePresheaf M).obj (op U) : Type u)}
    (h : f ^ n • x = f ^ n • y) : x = y := by
  letI : Module A Γ(AlgebraicGeometry.tilde (R := CommRingCat.of A) M, U) :=
    inferInstanceAs (Module A ((tildePresheaf M).obj (op U) : Type u))
  exact (isSMulRegular_of_le_basicOpen (R := CommRingCat.of A)
    (M := AlgebraicGeometry.tilde (R := CommRingCat.of A) M) hU).pow n h

set_option backward.isDefEq.respectTransparency false in
private theorem idealPowerHom_iso_mk_one {R : CommRingCat.{u}}
    (M : ModuleCat R) (f : R) (x : M) :
    tildeBasicOpenIsoOfCommRingCat (R := R) M f (LocalizedModule.mk x 1) =
      (AlgebraicGeometry.tilde.toOpen (R := R) M (PrimeSpectrum.basicOpen f)).hom x := by
  exact IsLocalizedModule.iso_mk_one (Submonoid.powers f)
    (AlgebraicGeometry.tilde.toOpen (R := R) M (PrimeSpectrum.basicOpen f)).hom x

set_option backward.isDefEq.respectTransparency false in
private theorem idealPowerHom_fraction_smul_denominator
    (M : ModuleCat A) (f : A) (n : ℕ) (x : M) :
    f ^ n • tildeBasicOpenPowerSection M f n x =
      (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M
        (PrimeSpectrum.basicOpen f)).hom x := by
  unfold tildeBasicOpenPowerSection
  rw [← _root_.map_smul]
  change tildeBasicOpenIso M f
    ((⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) •
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap (Submonoid.powers f) M) x
        (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)) = _
  rw [IsLocalizedModule.mk'_cancel']
  exact idealPowerHom_iso_mk_one (R := CommRingCat.of A) M f x

set_option backward.isDefEq.respectTransparency false in
private theorem idealPowerHom_fraction_restrict_smul_denominator
    (M : ModuleCat A) (f : A) (n : ℕ) (x : M)
    {U : (Spec (.of A)).Opens} (hU : U ≤ PrimeSpectrum.basicOpen f) :
    f ^ n • (tildePresheaf M).map (homOfLE hU).op
        (tildeBasicOpenPowerSection M f n x) =
      (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M U).hom x := by
  rw [← ((tildePresheaf M).map (homOfLE hU).op).hom.map_smul,
    idealPowerHom_fraction_smul_denominator]
  exact ConcreteCategory.congr_hom
    (AlgebraicGeometry.tilde.toOpen_res (R := CommRingCat.of A) M _ U (homOfLE hU)) x

/-- The local section on the `i`-th basic open associated to a map `I^n →ₗ[A] M`, using an
explicit finite generating family of `I`. -/
noncomputable def idealPowerHomLocalSectionUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerHom M n) (i : G.Index) :
    ((tildePresheaf M).obj (Opposite.op (G.basicOpen i)) : Type u) :=
  tildeBasicOpenPowerSection M (G.generator i) n
    (φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The local fractions associated to an ideal-power Hom map are compatible on the chosen basic
open cover. -/
theorem idealPowerHomLocalSectionUsing_compatible (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerHom M n) :
    TopCat.Presheaf.IsCompatible
      (tildePresheaf M)
      G.basicOpen
      (idealPowerHomLocalSectionUsing G M n φ) := by
  intro i j
  have hcross : (G.generator j) ^ n •
      φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩ =
      (G.generator i) ^ n •
        φ ⟨(G.generator j) ^ n, Ideal.pow_mem_pow (G.generator_mem j) n⟩ := by
    rw [← φ.map_smul, ← φ.map_smul]
    congr 1
    apply Subtype.ext
    exact mul_comm _ _
  apply idealPowerHom_smul_pow_cancel M
    (U := G.basicOpen i ⊓ G.basicOpen j) (f := G.generator i) inf_le_left n
  apply idealPowerHom_smul_pow_cancel M
    (U := G.basicOpen i ⊓ G.basicOpen j) (f := G.generator j) inf_le_right n
  let ρ := (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M
    (G.basicOpen i ⊓ G.basicOpen j)).hom
  calc
    _ = (G.generator j) ^ n • ρ
        (φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩) :=
      congrArg (fun z ↦ (G.generator j) ^ n • z)
        (idealPowerHom_fraction_restrict_smul_denominator M (G.generator i) n _ inf_le_left)
    _ = ρ ((G.generator j) ^ n •
        φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩) :=
      (ρ.map_smul _ _).symm
    _ = ρ ((G.generator i) ^ n •
        φ ⟨(G.generator j) ^ n, Ideal.pow_mem_pow (G.generator_mem j) n⟩) :=
      congrArg ρ hcross
    _ = (G.generator i) ^ n • ρ
        (φ ⟨(G.generator j) ^ n, Ideal.pow_mem_pow (G.generator_mem j) n⟩) :=
      ρ.map_smul _ _
    _ = (G.generator i) ^ n • ((G.generator j) ^ n •
        (tildePresheaf M).map
          (TopologicalSpace.Opens.infLERight (G.basicOpen i) (G.basicOpen j)).op
          (idealPowerHomLocalSectionUsing G M n φ j)) :=
      congrArg (fun z ↦ (G.generator i) ^ n • z)
        (idealPowerHom_fraction_restrict_smul_denominator M (G.generator j) n _
          inf_le_right).symm
    _ = _ := smul_comm _ _ _

/-- The finite-cover stage data for the ideal-power Hom comparison.  This records only the
concrete local-fraction formula and its compatibility; gluing and colimit descent are supplied
by `IdealComplementStage`. -/
noncomputable def idealPowerHomStageUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) : IdealComplementStage G M where
  stage := I.powerHomModuleStage M
  transition := fun n ↦ I.powerHomModuleTransition M n
  localSection := fun n φ i ↦ idealPowerHomLocalSectionUsing G M n φ i
  compatible := fun n φ ↦ idealPowerHomLocalSectionUsing_compatible G M n φ

set_option backward.isDefEq.respectTransparency false in
/-- The canonical glued sections of the ideal-power Hom stage are linear and commute with
the stage transitions. -/
theorem idealPowerHomStageUsing_isLinear (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) : (idealPowerHomStageUsing G M).IsLinear := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerHomStageUsing G M).gluedSection n 0) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op 0
    rw [IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M),
      _root_.map_zero]
    change tildeBasicOpenPowerSection M (G.generator i) n 0 = 0
    apply idealPowerHom_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl n
    rw [idealPowerHom_fraction_smul_denominator, smul_zero, _root_.map_zero]
  · intro n φ ψ
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerHomStageUsing G M).gluedSection n (φ + ψ)) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerHomStageUsing G M).gluedSection n φ +
          (idealPowerHomStageUsing G M).gluedSection n ψ)
    rw [_root_.map_add,
      IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M)]
    dsimp only [idealPowerHomStageUsing, idealPowerHomLocalSectionUsing]
    apply idealPowerHom_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl n
    rw [idealPowerHom_fraction_smul_denominator, smul_add,
      idealPowerHom_fraction_smul_denominator,
      idealPowerHom_fraction_smul_denominator]
    exact map_add _ _ _
  · intro n a φ
    change (idealPowerHomStageUsing G M).gluedSection n (a • φ) =
      a • (idealPowerHomStageUsing G M).gluedSection n φ
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerHomStageUsing G M).gluedSection n (a • φ)) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        (a • (idealPowerHomStageUsing G M).gluedSection n φ)
    rw [_root_.map_smul,
      IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M)]
    dsimp only [idealPowerHomStageUsing, idealPowerHomLocalSectionUsing]
    apply idealPowerHom_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl n
    rw [idealPowerHom_fraction_smul_denominator, smul_comm ((G.generator i) ^ n) a,
      idealPowerHom_fraction_smul_denominator]
    exact _root_.map_smul _ _ _
  · intro n φ
    change I.powerHom M n at φ
    apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
      (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
      G.idealComplementOpens_le_iSup_basicOpen
    intro i
    change (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerHomStageUsing G M).gluedSection (n + 1)
          ((I.powerHomModuleTransition M n).hom φ)) =
      (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealPowerHomStageUsing G M).gluedSection n φ)
    rw [IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M),
      IdealComplementStage.gluedSection_spec (idealPowerHomStageUsing G M)]
    dsimp only [idealPowerHomStageUsing, idealPowerHomLocalSectionUsing]
    apply idealPowerHom_smul_pow_cancel M (U := G.basicOpen i) (f := G.generator i) le_rfl (n + 1)
    rw [idealPowerHom_fraction_smul_denominator]
    conv_rhs => rw [pow_succ', mul_smul, idealPowerHom_fraction_smul_denominator]
    rw [← (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M
      (PrimeSpectrum.basicOpen (G.generator i))).hom.map_smul]
    congr 1
    change φ ⟨(G.generator i) ^ (n + 1), _⟩ =
      (G.generator i) • φ ⟨(G.generator i) ^ n, _⟩
    rw [← φ.map_smul]
    congr 1
    apply Subtype.ext
    exact pow_succ' _ _

/-- The section of `tilde M` on `Spec A ∖ V(I)` induced at one Hom stage, using an explicit
finite generating family. -/
noncomputable def idealPowerHomSectionAtStageUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerHom M n) :
    idealComplementTildeSections I M :=
  (idealPowerHomStageUsing G M).gluedSection n φ

/-- Restricting the stagewise Hom section to a chosen basic open gives its prescribed fraction. -/
theorem idealPowerHomSectionAtStageUsing_spec (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerHom M n) (i : G.Index) :
    (tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        (idealPowerHomSectionAtStageUsing G M n φ) =
      idealPowerHomLocalSectionUsing G M n φ i := by
  exact IdealComplementStage.gluedSection_spec
    (idealPowerHomStageUsing G M) n φ i

set_option backward.isDefEq.respectTransparency false in
/-- Adjoining an ideal element to a generating family leaves the glued Hom section unchanged. -/
theorem idealPowerHomSectionAtStageUsing_prepend
    (G : I.FiniteGeneratingFamily) (a : I) (M : ModuleCat A)
    (n : ℕ) (φ : I.powerHom M n) :
    idealPowerHomSectionAtStageUsing (G.prepend a) M n φ =
      idealPowerHomSectionAtStageUsing G M n φ := by
  apply (tildeSheaf M).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
    (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
    G.idealComplementOpens_le_iSup_basicOpen
  intro i
  exact (idealPowerHomSectionAtStageUsing_spec (G.prepend a) M n φ i.succ).trans
    (idealPowerHomSectionAtStageUsing_spec G M n φ i).symm

/-- The stagewise comparison map from `Hom_A(I^n, M)` to sections on `Spec A ∖ V(I)`, built
from an explicit finite generating family. -/
noncomputable def idealPowerHomToComplementSectionsStageMapUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) :
    I.powerHomModuleStage M n ⟶ idealComplementTildeSections I M :=
  IdealComplementStage.IsLinear.stageMap
    (idealPowerHomStageUsing G M)
    (idealPowerHomStageUsing_isLinear G M)
    n

/-- Applying the linear stage comparison map gives the section defined by the local-fraction
formula. -/
@[simp]
theorem idealPowerHomToComplementSectionsStageMapUsing_apply
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) (φ : I.powerHom M n) :
    (idealPowerHomToComplementSectionsStageMapUsing G M n).hom φ =
      idealPowerHomSectionAtStageUsing G M n φ := by
  rfl

/-- The stagewise Hom comparison maps commute with the direct-system transition maps. -/
theorem idealPowerHomToComplementSectionsStageMapUsing_naturality
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    I.powerHomModuleTransition M n ≫
        idealPowerHomToComplementSectionsStageMapUsing G M (n + 1) =
      idealPowerHomToComplementSectionsStageMapUsing G M n := by
  exact IdealComplementStage.IsLinear.stageMap_naturality
    (idealPowerHomStageUsing G M) (idealPowerHomStageUsing_isLinear G M) n

set_option backward.isDefEq.respectTransparency false in
/-- The local Hom fraction formula commutes with morphisms of modules. -/
theorem idealPowerHomLocalSectionUsing_module_naturality (G : I.FiniteGeneratingFamily)
    {M N : ModuleCat A} (f : M ⟶ N) (n : ℕ) (φ : I.powerHom M n)
    (i : G.Index) :
    idealPowerHomLocalSectionUsing G N n ((I.powerHomModuleStageMap f.hom n).hom φ) i =
      (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
          (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom.app
        (op (G.basicOpen i))).hom (idealPowerHomLocalSectionUsing G M n φ i) := by
  let θ := ((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
    (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom
  apply idealPowerHom_smul_pow_cancel N (U := G.basicOpen i) (f := G.generator i) le_rfl n
  change (G.generator i) ^ n • tildeBasicOpenPowerSection N (G.generator i) n
      (f.hom (φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩)) =
    (G.generator i) ^ n • (θ.app (op (G.basicOpen i))).hom
      (tildeBasicOpenPowerSection M (G.generator i) n
        (φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩))
  rw [← (θ.app (op (G.basicOpen i))).hom.map_smul,
    idealPowerHom_fraction_smul_denominator,
    idealPowerHom_fraction_smul_denominator]
  exact (ConcreteCategory.congr_hom
    (AlgebraicGeometry.tilde.toOpen_map_app (R := CommRingCat.of A) f (G.basicOpen i))
    (φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The stagewise Hom comparison maps are natural in a morphism of `A`-modules. -/
theorem idealPowerHomToComplementSectionsStageMapUsing_module_naturality
    (G : I.FiniteGeneratingFamily) {M N : ModuleCat A} (f : M ⟶ N) (n : ℕ) :
    I.powerHomModuleStageMap f.hom n ≫
        idealPowerHomToComplementSectionsStageMapUsing G N n =
      idealPowerHomToComplementSectionsStageMapUsing G M n ≫
        idealComplementTildeSectionsMap I f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change idealPowerHomSectionAtStageUsing G N n
      ((I.powerHomModuleStageMap f.hom n).hom φ) =
    (idealComplementTildeSectionsMap I f).hom (idealPowerHomSectionAtStageUsing G M n φ)
  apply (tildeSheaf N).eq_of_locally_eq' G.basicOpen (idealComplementOpens I)
    (fun i ↦ homOfLE (G.basicOpen_le_idealComplementOpens i))
    G.idealComplementOpens_le_iSup_basicOpen
  intro i
  rw [idealPowerHomSectionAtStageUsing_spec]
  have heq :
      (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
          (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom.app
        (op (G.basicOpen i))).hom
        ((tildePresheaf M).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
          (idealPowerHomSectionAtStageUsing G M n φ)) =
      (tildePresheaf N).map (homOfLE (G.basicOpen_le_idealComplementOpens i)).op
        ((idealComplementTildeSectionsMap I f).hom (idealPowerHomSectionAtStageUsing G M n φ)) :=
    ConcreteCategory.congr_hom
      (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).map
          (AlgebraicGeometry.tilde.map (R := CommRingCat.of A) f)).hom.naturality
        (homOfLE (G.basicOpen_le_idealComplementOpens i)).op)
      (idealPowerHomSectionAtStageUsing G M n φ)
  rw [idealPowerHomSectionAtStageUsing_spec] at heq
  exact (idealPowerHomLocalSectionUsing_module_naturality G f n φ i).trans heq

/-- The comparison map from the sequential colimit of `Hom_A(I^n, M)` to sections on
`Spec A ∖ V(I)`, built from an explicit finite generating family. -/
noncomputable def idealPowerHomColimitToComplementSectionsUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) :
    colimit (I.powerHomModuleDiagram M) ⟶ idealComplementTildeSections I M :=
  IdealComplementStage.IsLinear.colimitMap
    (idealPowerHomStageUsing G M)
    (idealPowerHomStageUsing_isLinear G M)

/-- The colimit comparison map induced by `G` computes to its stagewise comparison map on every
colimit inclusion. -/
@[reassoc]
theorem idealPowerHomColimitToComplementSectionsUsing_ι (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) :
    colimit.ι (I.powerHomModuleDiagram M) n ≫
        idealPowerHomColimitToComplementSectionsUsing G M =
      idealPowerHomToComplementSectionsStageMapUsing G M n := by
  exact IdealComplementStage.IsLinear.colimitMap_ι
    (idealPowerHomStageUsing G M) (idealPowerHomStageUsing_isLinear G M) n

/-- The Hom colimit comparison maps are natural in a morphism of `A`-modules. -/
theorem idealPowerHomColimitToComplementSectionsUsing_module_naturality
    (G : I.FiniteGeneratingFamily) {M N : ModuleCat A} (f : M ⟶ N) :
    colim.map (I.powerHomModuleDiagramMap f.hom) ≫
        idealPowerHomColimitToComplementSectionsUsing G N =
      idealPowerHomColimitToComplementSectionsUsing G M ≫
        idealComplementTildeSectionsMap I f := by
  exact Functor.ofSequence.colimitDesc.naturality
    (I.powerHomModuleTransition M) (I.powerHomModuleTransition N)
    (fun n ↦ idealPowerHomToComplementSectionsStageMapUsing G M n)
    (fun n ↦ idealPowerHomToComplementSectionsStageMapUsing G N n)
    (by
      intro n
      exact IdealComplementStage.IsLinear.stageMap_naturality
        (idealPowerHomStageUsing G M) (idealPowerHomStageUsing_isLinear G M) n)
    (by
      intro n
      exact IdealComplementStage.IsLinear.stageMap_naturality
        (idealPowerHomStageUsing G N) (idealPowerHomStageUsing_isLinear G N) n)
    (I.powerHomModuleDiagramMap f.hom)
    (idealComplementTildeSectionsMap I f)
    (by
      intro n
      rw [I.powerHomModuleDiagramMap_app]
      exact idealPowerHomToComplementSectionsStageMapUsing_module_naturality G f n)

set_option backward.isDefEq.respectTransparency false in
/-- The stagewise Hom comparison map is independent of the finite generating family used to
construct it. -/
theorem idealPowerHomToComplementSectionsStageMapUsing_eq
    (G H : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    idealPowerHomToComplementSectionsStageMapUsing G M n =
      idealPowerHomToComplementSectionsStageMapUsing H M n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change idealPowerHomSectionAtStageUsing G M n φ =
    idealPowerHomSectionAtStageUsing H M n φ
  apply (tildeSheaf M).eq_of_locally_eq' H.basicOpen (idealComplementOpens I)
    (fun i ↦ homOfLE (H.basicOpen_le_idealComplementOpens i))
    H.idealComplementOpens_le_iSup_basicOpen
  intro i
  rw [idealPowerHomSectionAtStageUsing_spec H M n φ i]
  rw [← idealPowerHomSectionAtStageUsing_prepend G ⟨H.generator i, H.generator_mem i⟩ M n φ]
  exact idealPowerHomSectionAtStageUsing_spec
    (G.prepend ⟨H.generator i, H.generator_mem i⟩) M n φ
      ⟨0, Nat.succ_pos G.count⟩

/-- The Hom colimit comparison map is independent of the finite generating family used to
construct it. -/
theorem idealPowerHomColimitToComplementSectionsUsing_eq
    (G H : I.FiniteGeneratingFamily) (M : ModuleCat A) :
    idealPowerHomColimitToComplementSectionsUsing G M =
      idealPowerHomColimitToComplementSectionsUsing H M := by
  apply colimit.hom_ext
  intro n
  rw [idealPowerHomColimitToComplementSectionsUsing_ι,
    idealPowerHomColimitToComplementSectionsUsing_ι,
    idealPowerHomToComplementSectionsStageMapUsing_eq]

/-- The stagewise Hom comparison map obtained from a finite-generation witness for `I`. -/
noncomputable def idealPowerHomToComplementSectionsStageMap (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) (n : ℕ) :
    I.powerHomModuleStage M n ⟶ idealComplementTildeSections I M :=
  idealPowerHomToComplementSectionsStageMapUsing
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M n

/-- The convenience stagewise Hom comparison map agrees with the construction using any explicit
finite generating family of `I`. -/
theorem idealPowerHomToComplementSectionsStageMap_eq_using (I : Ideal A) (hI : I.FG)
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ) :
    idealPowerHomToComplementSectionsStageMap I hI M n =
      idealPowerHomToComplementSectionsStageMapUsing G M n := by
  exact idealPowerHomToComplementSectionsStageMapUsing_eq
    (Ideal.FiniteGeneratingFamily.ofFG I hI) G M n

/-- The convenience stagewise Hom comparison maps commute with the direct-system transitions. -/
theorem idealPowerHomToComplementSectionsStageMap_naturality (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) (n : ℕ) :
    I.powerHomModuleTransition M n ≫ idealPowerHomToComplementSectionsStageMap I hI M (n + 1) =
    idealPowerHomToComplementSectionsStageMap I hI M n := by
  exact idealPowerHomToComplementSectionsStageMapUsing_naturality
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M n

/-- The convenience stagewise Hom comparison maps are natural in a morphism of `A`-modules. -/
theorem idealPowerHomToComplementSectionsStageMap_module_naturality
    (I : Ideal A) (hI : I.FG) {M N : ModuleCat A} (f : M ⟶ N) (n : ℕ) :
    I.powerHomModuleStageMap f.hom n ≫ idealPowerHomToComplementSectionsStageMap I hI N n =
      idealPowerHomToComplementSectionsStageMap I hI M n ≫
        idealComplementTildeSectionsMap I f := by
  exact idealPowerHomToComplementSectionsStageMapUsing_module_naturality
    (Ideal.FiniteGeneratingFamily.ofFG I hI) f n

/-- The canonical comparison map
`colim_n Hom_A(I^n, M) → Γ(Spec A ∖ V(I), tilde M)`. -/
noncomputable def idealPowerHomColimitToComplementSections (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) :
    colimit (I.powerHomModuleDiagram M) ⟶ idealComplementTildeSections I M :=
  idealPowerHomColimitToComplementSectionsUsing
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M

/-- The convenience Hom comparison map agrees with the construction using any explicit finite
generating family of `I`. -/
theorem idealPowerHomColimitToComplementSections_eq_using (I : Ideal A) (hI : I.FG)
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) :
    idealPowerHomColimitToComplementSections I hI M =
      idealPowerHomColimitToComplementSectionsUsing G M := by
  exact idealPowerHomColimitToComplementSectionsUsing_eq
    (Ideal.FiniteGeneratingFamily.ofFG I hI) G M

/-- The canonical Hom comparison map does not depend on which proof of finite generation is used.
The explicit proof remains an input at construction sites so no arbitrary global witness is chosen. -/
theorem idealPowerHomColimitToComplementSections_eq_of_fg (I : Ideal A)
    {hI hI' : I.FG} (M : ModuleCat A) :
    idealPowerHomColimitToComplementSections I hI M =
      idealPowerHomColimitToComplementSections I hI' M := by
  exact idealPowerHomColimitToComplementSectionsUsing_eq
    (Ideal.FiniteGeneratingFamily.ofFG I hI)
    (Ideal.FiniteGeneratingFamily.ofFG I hI') M

/-- The stagewise canonical Hom comparison map does not depend on the finite-generation proof. -/
theorem idealPowerHomToComplementSectionsStageMap_eq_of_fg (I : Ideal A)
    {hI hI' : I.FG} (M : ModuleCat A) (n : ℕ) :
    idealPowerHomToComplementSectionsStageMap I hI M n =
      idealPowerHomToComplementSectionsStageMap I hI' M n := by
  exact idealPowerHomToComplementSectionsStageMapUsing_eq
    (Ideal.FiniteGeneratingFamily.ofFG I hI)
    (Ideal.FiniteGeneratingFamily.ofFG I hI') M n

/-- The canonical Hom colimit comparison map is natural in a morphism of `A`-modules. -/
theorem idealPowerHomColimitToComplementSections_module_naturality
    (I : Ideal A) (hI : I.FG) {M N : ModuleCat A} (f : M ⟶ N) :
    colim.map (I.powerHomModuleDiagramMap f.hom) ≫
        idealPowerHomColimitToComplementSections I hI N =
      idealPowerHomColimitToComplementSections I hI M ≫
        idealComplementTildeSectionsMap I f := by
  exact idealPowerHomColimitToComplementSectionsUsing_module_naturality
    (Ideal.FiniteGeneratingFamily.ofFG I hI) f

/-- The canonical Hom comparison map restricts to the stage map on every colimit inclusion. -/
@[reassoc]
theorem idealPowerHomColimitToComplementSections_ι (I : Ideal A) (hI : I.FG)
    (M : ModuleCat A) (n : ℕ) :
    colimit.ι (I.powerHomModuleDiagram M) n ≫
        idealPowerHomColimitToComplementSections I hI M =
      idealPowerHomToComplementSectionsStageMap I hI M n := by
  exact idealPowerHomColimitToComplementSectionsUsing_ι
    (Ideal.FiniteGeneratingFamily.ofFG I hI) M n

end AlgebraicGeometry.Scheme.Modules

