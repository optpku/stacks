module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Torsion
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Sections
public import ReasLib.CategoryTheory.Functor.OfSequence.Colimit

/-!
# Ideal-power Hom colimits and sections on an open complement

This file constructs the global directed systems of morphisms out of powers of an ideal sheaf,
their canonical evaluation maps on the complement of the ideal support, and the corresponding
systems after quotienting by power torsion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The ideal subobject associated to the `n`th power of ideal-sheaf data. -/
noncomputable abbrev idealSheafPowerSubobject
    (I : X.IdealSheafData) (n : ℕ) :
    Subobject (SheafOfModules.unit X.ringCatSheaf) :=
  RingedSpace.Hom.kernelIdealSubobject (I ^ n).subschemeι.toShHom

/-- Ideal-power subobjects decrease as the exponent increases. -/
theorem idealSheafPowerSubobject_antitone (I : X.IdealSheafData)
    {m n : ℕ} (h : m ≤ n) :
    idealSheafPowerSubobject I n ≤ idealSheafPowerSubobject I m := sorry

/-- The module sheaf underlying the `n`th ideal-power subobject. -/
noncomputable abbrev idealSheafPowerModule
    (I : X.IdealSheafData) (n : ℕ) : X.Modules :=
  Subobject.underlying.obj (idealSheafPowerSubobject I n)

/-- Restriction along the inclusion `I^(n+1) ⊆ I^n`. -/
noncomputable def idealSheafPowerTransition (I : X.IdealSheafData) (n : ℕ) :
    idealSheafPowerModule I (n + 1) ⟶ idealSheafPowerModule I n :=
  Subobject.ofLE _ _ (idealSheafPowerSubobject_antitone I n.le_succ)

/-- The additive group of module-sheaf morphisms `I^n ⟶ ℱ`. -/
noncomputable abbrev idealSheafPowerHomStage
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (idealSheafPowerModule I n ⟶ ℱ)

/-- Precomposition with `I^(n+1) ⟶ I^n` gives the transition between Hom stages. -/
noncomputable def idealSheafPowerHomTransition
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealSheafPowerHomStage I ℱ n ⟶ idealSheafPowerHomStage I ℱ (n + 1) :=
  AddCommGrpCat.ofHom (Preadditive.leftComp ℱ (idealSheafPowerTransition I n))

/-- The sequential additive-group diagram `n ↦ Hom(I^n, ℱ)`. -/
noncomputable def idealSheafPowerHomDiagram
    (I : X.IdealSheafData) (ℱ : X.Modules) : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (idealSheafPowerHomTransition I ℱ)

/-- The closed subscheme defined by an ideal power misses the complement of the ideal. -/
theorem idealSheafPowerSubscheme_preimage_openComplement
    (I : X.IdealSheafData) (n : ℕ) :
    (TopologicalSpace.Opens.map (I ^ n).subschemeι.base).obj I.openComplement = ⊥ := by
  let i := (I ^ n).subschemeι
  ext x
  change (i x ∉ I.support) ↔ False
  have hx : i x ∈ (I ^ n).support := by
    exact ((Set.ext_iff.mp (I ^ n).range_subschemeι) (i x)).mp ⟨x, rfl⟩
  have hs : (I ^ n).support ≤ I.support := by
    cases n <;> simp
  have hx' : i x ∈ I.support := hs hx
  simp [hx']

set_option maxHeartbeats 800000 in
/-- On the complement of the support, the inclusion of every ideal power into the structure
sheaf is an isomorphism on sections. -/
noncomputable instance idealSheafPowerSubobject_arrow_app_isIso
    (I : X.IdealSheafData) (n : ℕ) :
    IsIso ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement)) := by
  let i := (I ^ n).subschemeι
  let π := RingedSpace.Hom.commRingSheafPushforwardMap i.toShHom
  let f := SheafOfModules.RingedSite.KernelIdeal.map π
  let E := SheafOfModules.evaluation X.ringCatSheaf (op I.openComplement)
  have hU := idealSheafPowerSubscheme_preimage_openComplement I n
  have hf : E.map f = 0 := by
    change f.val.app (op I.openComplement) = 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (π.hom.app (op I.openComplement)) x = 0
    haveI : Subsingleton ((I ^ n).subscheme.presheaf.obj
        (op ((TopologicalSpace.Opens.map i.base).obj I.openComplement))) := by
      rw [hU]
      infer_instance
    exact @Subsingleton.elim ((I ^ n).subscheme.presheaf.obj
      (op ((TopologicalSpace.Opens.map i.base).obj I.openComplement))) inferInstance _ _
  haveI : IsIso (E.map (kernel.ι f)) :=
    KernelFork.IsLimit.isIso_ι _ (isLimitOfHasKernelOfPreservesLimit E f) hf
  change IsIso (E.map (kernelSubobject f).arrow)
  rw [← kernelSubobject_arrow, E.map_comp]
  infer_instance

/-- The unit section of an ideal power on its support complement, lifted through its
kernel description rather than selected using an invertibility assertion. -/
noncomputable def idealSheafPowerComplementUnit
    (I : X.IdealSheafData) (n : ℕ) :
    (idealSheafPowerModule I n).val.obj (op I.openComplement) := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap (I ^ n).subschemeι.toShHom
  refine (SheafOfModules.RingedSite.KernelIdeal.sectionsIso π
    (op I.openComplement)).inv ⟨1, ?_⟩
  change (π.hom.app (op I.openComplement)) 1 = 0
  haveI : Subsingleton ((I ^ n).subscheme.presheaf.obj
      (op ((TopologicalSpace.Opens.map (I ^ n).subschemeι.base).obj
        I.openComplement))) := by
    rw [idealSheafPowerSubscheme_preimage_openComplement I n]
    infer_instance
  exact @Subsingleton.elim ((I ^ n).subscheme.presheaf.obj
    (op ((TopologicalSpace.Opens.map (I ^ n).subschemeι.base).obj
      I.openComplement))) inferInstance _ _

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit kernel lift of one has image one under the ideal-power inclusion.
This uses the kernel comparison maps themselves, without an admitted section formula. -/
theorem idealSheafPowerComplementUnit_arrow
    (I : X.IdealSheafData) (n : ℕ) :
    (idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement)
      (idealSheafPowerComplementUnit I n) = (1 : Γ(X, I.openComplement)) := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap (I ^ n).subschemeι.toShHom
  let f := SheafOfModules.RingedSite.KernelIdeal.map π
  let E := SheafOfModules.evaluation X.ringCatSheaf (op I.openComplement)
  have h : (SheafOfModules.RingedSite.KernelIdeal.sectionsIso π
      (op I.openComplement)).inv ≫ E.map (kernelSubobject f).arrow =
      ModuleCat.ofHom (E.map f).hom.ker.subtype := by
    change (ModuleCat.kernelIsoKer (E.map f)).inv ≫
      (PreservesKernel.iso E f).inv ≫ E.map (kernelSubobjectIso f).inv ≫
        E.map (kernelSubobject f).arrow = _
    rw [← E.map_comp, kernelSubobject_arrow', PreservesKernel.iso_inv_ι,
      ModuleCat.kernelIsoKer_inv_kernel_ι]
  change ((SheafOfModules.RingedSite.KernelIdeal.sectionsIso π
    (op I.openComplement)).inv ≫ E.map (kernelSubobject f).arrow) _ =
      (1 : Γ(X, I.openComplement))
  rw [h]
  rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit unit lift agrees with the unique inverse image used by the stage map. -/
theorem idealSheafPowerComplementUnit_eq_inv
    (I : X.IdealSheafData) (n : ℕ) :
    idealSheafPowerComplementUnit I n =
      inv ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement))
        (1 : Γ(X, I.openComplement)) := by
  apply (ModuleCat.mono_iff_injective
    ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement))).mp
      (inferInstance : Mono
        ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement)))
  rw [idealSheafPowerComplementUnit_arrow]
  exact (ModuleCat.hom_inv_apply
    (asIso ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement)))
    (1 : Γ(X, I.openComplement))).symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical unit sections are compatible with the inclusions of successive powers. -/
theorem idealSheafPowerTransition_complementUnit
    (I : X.IdealSheafData) (n : ℕ) :
    (idealSheafPowerTransition I n).val.app (op I.openComplement)
      (idealSheafPowerComplementUnit I (n + 1)) = idealSheafPowerComplementUnit I n := by
  apply (ModuleCat.mono_iff_injective
    ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement))).mp
      (inferInstance : Mono
        ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement)))
  change ((idealSheafPowerTransition I n ≫ (idealSheafPowerSubobject I n).arrow).val.app
      (op I.openComplement)) (idealSheafPowerComplementUnit I (n + 1)) = _
  erw [idealSheafPowerTransition, Subobject.ofLE_arrow]
  rw [idealSheafPowerComplementUnit_arrow, idealSheafPowerComplementUnit_arrow]

/-- Evaluation of a morphism `I^n ⟶ ℱ` at the canonical unit section on the complement. -/
noncomputable def idealSheafPowerHomToComplementSectionsStageMap
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealSheafPowerHomStage I ℱ n ⟶ Γ(ℱ, I.openComplement) :=
  AddCommGrpCat.ofHom
    { toFun := fun φ ↦
        φ.val.app (op I.openComplement)
          (inv ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement))
            (1 : Γ(X, I.openComplement)))
      map_zero' := by rfl
      map_add' := by intro φ ψ; rfl }

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The stage evaluations commute with restriction along successive ideal powers. -/
theorem idealSheafPowerHomToComplementSectionsStageMap_naturality
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealSheafPowerHomTransition I ℱ n ≫
        idealSheafPowerHomToComplementSectionsStageMap I ℱ (n + 1) =
      idealSheafPowerHomToComplementSectionsStageMap I ℱ n := by
  ext φ
  change φ.val.app (op I.openComplement)
      ((idealSheafPowerTransition I n).val.app (op I.openComplement)
        (inv ((idealSheafPowerSubobject I (n + 1)).arrow.val.app (op I.openComplement))
          (1 : Γ(X, I.openComplement)))) =
    φ.val.app (op I.openComplement)
      (inv ((idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement))
        (1 : Γ(X, I.openComplement)))
  rw [← idealSheafPowerComplementUnit_eq_inv, ← idealSheafPowerComplementUnit_eq_inv,
    idealSheafPowerTransition_complementUnit]


/-- The canonical additive map from `colim_n Hom(I^n, ℱ)` to sections of `ℱ` on the
complement of the ideal support. -/
noncomputable def idealSheafPowerHomColimitToComplementSections
    (I : X.IdealSheafData) (ℱ : X.Modules) :
    colimit (idealSheafPowerHomDiagram I ℱ) ⟶ Γ(ℱ, I.openComplement) :=
  Functor.ofSequence.colimitDesc
    (idealSheafPowerHomTransition I ℱ)
    (idealSheafPowerHomToComplementSectionsStageMap I ℱ)
    (idealSheafPowerHomToComplementSectionsStageMap_naturality I ℱ)

/-- The global comparison restricts to its defining evaluation on every Hom stage. -/
@[reassoc]
theorem idealSheafPowerHomColimitToComplementSections_ι
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    colimit.ι (idealSheafPowerHomDiagram I ℱ) n ≫
        idealSheafPowerHomColimitToComplementSections I ℱ =
      idealSheafPowerHomToComplementSectionsStageMap I ℱ n := sorry

/-- Restricting the global comparison to the intersection with an affine open agrees with
restricting its defining stage evaluation. -/
theorem idealSheafPowerHomColimitToComplementSections_restrict_affine
    (I : X.IdealSheafData) (ℱ : X.Modules) (V : X.affineOpens) (n : ℕ) :
    colimit.ι (idealSheafPowerHomDiagram I ℱ) n ≫
        idealSheafPowerHomColimitToComplementSections I ℱ ≫
          ℱ.presheaf.map (homOfLE (inf_le_left :
            I.openComplement ⊓ (V : X.Opens) ≤ I.openComplement)).op =
      idealSheafPowerHomToComplementSectionsStageMap I ℱ n ≫
        ℱ.presheaf.map (homOfLE (inf_le_left :
          I.openComplement ⊓ (V : X.Opens) ≤ I.openComplement)).op := sorry

/-- For a quasi-compact scheme, a finite-type ideal sheaf, and a quasi-coherent module sheaf,
the canonical ideal-power Hom comparison to sections on the support complement is injective. -/
theorem idealSheafPowerHomColimitToComplementSections_injective
    [CompactSpace X.carrier] (I : X.IdealSheafData) (hI : I.IsFiniteType)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    Function.Injective
      (idealSheafPowerHomColimitToComplementSections I ℱ).hom := sorry

/-- The subsheaf of sections of `ℱ` annihilated by the `n`th tensor power of `I`. -/
noncomputable abbrev idealPowerTorsion
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) : X.Modules :=
  SheafOfModules.RingedSite.IdealSheaf.powerTorsion.{u, u}
    (idealSheafPowerSubobject I 1) ℱ n

/-- The canonical inclusion of the subsheaf annihilated by `I^n` into `ℱ`. -/
noncomputable abbrev idealPowerTorsionι
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealPowerTorsion I ℱ n ⟶ ℱ :=
  SheafOfModules.RingedSite.IdealSheaf.powerTorsionι.{u, u}
    (idealSheafPowerSubobject I 1) ℱ n

/-- Sections annihilated by `I^n` are also annihilated by `I^(n+1)`. -/
theorem idealPowerTorsionι_comp_powerActionAdjoint_succ
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealPowerTorsionι I ℱ n ≫
        SheafOfModules.RingedSite.IdealSheaf.powerActionAdjoint.{u, u}
          (idealSheafPowerSubobject I 1) ℱ (n + 1) = 0 := sorry

/-- The canonical inclusion from `I^n`-torsion into `I^(n+1)`-torsion. -/
noncomputable def idealPowerTorsionTransition
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealPowerTorsion I ℱ n ⟶ idealPowerTorsion I ℱ (n + 1) :=
  kernel.lift
      (SheafOfModules.RingedSite.IdealSheaf.powerActionAdjoint.{u, u}
        (idealSheafPowerSubobject I 1) ℱ (n + 1))
      (idealPowerTorsionι I ℱ n)
      (idealPowerTorsionι_comp_powerActionAdjoint_succ I ℱ n) ≫
    (kernelSubobjectIso
      (SheafOfModules.RingedSite.IdealSheaf.powerActionAdjoint.{u, u}
        (idealSheafPowerSubobject I 1) ℱ (n + 1))).inv ≫
    (SheafOfModules.RingedSite.IdealSheaf.powerTorsionSubobjectIso.{u, u}
      (idealSheafPowerSubobject I 1) ℱ (n + 1)).hom

/-- The torsion transition is compatible with the two inclusions into `ℱ`. -/
@[reassoc]
theorem idealPowerTorsionTransition_ι
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealPowerTorsionTransition I ℱ n ≫ idealPowerTorsionι I ℱ (n + 1) =
      idealPowerTorsionι I ℱ n := sorry

/-- The quotient of `ℱ` by its subsheaf of sections annihilated by `I^n`. -/
noncomputable abbrev idealPowerTorsionQuotient
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) : X.Modules :=
  cokernel (idealPowerTorsionι I ℱ n)

/-- The canonical quotient map from `ℱ` to `ℱ / ℱ[I^n]`. -/
noncomputable abbrev idealPowerTorsionQuotientπ
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    ℱ ⟶ idealPowerTorsionQuotient I ℱ n :=
  cokernel.π (idealPowerTorsionι I ℱ n)

/-- The quotient transition `ℱ / ℱ[I^n] ⟶ ℱ / ℱ[I^(n+1)]`. -/
noncomputable def idealPowerTorsionQuotientTransition
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealPowerTorsionQuotient I ℱ n ⟶ idealPowerTorsionQuotient I ℱ (n + 1) :=
  cokernel.desc (idealPowerTorsionι I ℱ n)
    (idealPowerTorsionQuotientπ I ℱ (n + 1)) (by
      rw [← idealPowerTorsionTransition_ι I ℱ n, Category.assoc,
        cokernel.condition]
      simp)

/-- The quotient transition carries the `n`th quotient map to the successor quotient map. -/
@[reassoc]
theorem idealPowerTorsionQuotientTransition_π
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealPowerTorsionQuotientπ I ℱ n ≫
        idealPowerTorsionQuotientTransition I ℱ n =
      idealPowerTorsionQuotientπ I ℱ (n + 1) := sorry

/-- Power torsion vanishes after restriction to the complement, where the ideal is the
unit ideal. This is a vanishing statement, not an assertion from which an inverse is selected. -/
theorem idealPowerTorsionι_restrict_eq_zero
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    (restrictFunctor I.openComplement.ι).map (idealPowerTorsionι I ℱ n) = 0 := sorry

/-- The restricted torsion quotient is identified with the original restricted module by
preservation of cokernels and the cokernel of a zero morphism. -/
noncomputable def idealPowerTorsionQuotientRestrictIso
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    (restrictFunctor I.openComplement.ι).obj (idealPowerTorsionQuotient I ℱ n) ≅
      (restrictFunctor I.openComplement.ι).obj ℱ :=
  PreservesCokernel.iso (restrictFunctor I.openComplement.ι) (idealPowerTorsionι I ℱ n) ≪≫
    cokernelIsoOfEq (idealPowerTorsionι_restrict_eq_zero I ℱ n) ≪≫
    cokernelZeroIsoTarget

/-- The explicit restricted comparison reverses the quotient projection. -/
@[reassoc (attr := simp)]
theorem idealPowerTorsionQuotientRestrictIso_π_hom
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    (restrictFunctor I.openComplement.ι).map (idealPowerTorsionQuotientπ I ℱ n) ≫
      (idealPowerTorsionQuotientRestrictIso I ℱ n).hom = 𝟙 _ := by
  simp [idealPowerTorsionQuotientRestrictIso, ← Category.assoc]

/-- Sections of a restriction on its whole space are sections on the original open. -/
noncomputable def idealPowerComplementRestrictSectionsIso
    (I : X.IdealSheafData) (ℱ : X.Modules) :
    Γ(ℱ.restrict I.openComplement.ι, ⊤) ≅ Γ(ℱ, I.openComplement) :=
  ℱ.restrictAppIso I.openComplement.ι ⊤ ≪≫
    ℱ.presheaf.mapIso (eqToIso I.openComplement.ι_image_top.symm).op

/-- The explicit comparison on complement sections, directed from the quotient to the
original module. -/
noncomputable def idealPowerTorsionQuotientComplementIso
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    Γ(idealPowerTorsionQuotient I ℱ n, I.openComplement) ≅ Γ(ℱ, I.openComplement) :=
  (idealPowerComplementRestrictSectionsIso I (idealPowerTorsionQuotient I ℱ n)).symm ≪≫
    ((toPresheaf I.openComplement).mapIso
      (idealPowerTorsionQuotientRestrictIso I ℱ n)).app (op ⊤) ≪≫
    idealPowerComplementRestrictSectionsIso I ℱ

/-- On the complement of the ideal support, quotienting by power torsion does not change
sections. -/
noncomputable instance idealPowerTorsionQuotientπ_app_isIso
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    IsIso ((idealPowerTorsionQuotientπ I ℱ n).val.app (op I.openComplement)) := by
  let R := restrictFunctor I.openComplement.ι
  haveI : IsIso (R.map (idealPowerTorsionQuotientπ I ℱ n)) := by
    have hπ : R.map (idealPowerTorsionQuotientπ I ℱ n) =
        (idealPowerTorsionQuotientRestrictIso I ℱ n).inv := by
      simp only [idealPowerTorsionQuotientRestrictIso, Iso.trans_inv,
        cokernelZeroIsoTarget_inv, π_comp_cokernelIsoOfEq_inv]
      rw [← PreservesCokernel.π_iso_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [hπ]
    infer_instance
  have h : IsIso (((toPresheaf I.openComplement).map
      (R.map (idealPowerTorsionQuotientπ I ℱ n))).app (op ⊤)) := inferInstance
  change IsIso ((idealPowerTorsionQuotientπ I ℱ n).app
    (I.openComplement.ι ''ᵁ ⊤)) at h
  rw [I.openComplement.ι_image_top] at h
  haveI : IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map
      ((idealPowerTorsionQuotientπ I ℱ n).val.app (op I.openComplement))) := h
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat _) AddCommGrpCat)

/-- The additive group `Hom(I^n, ℱ / ℱ[I^n])`. -/
noncomputable abbrev idealSheafPowerQuotientHomStage
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of
    (idealSheafPowerModule I n ⟶ idealPowerTorsionQuotient I ℱ n)

/-- The transition on quotient Hom stages, obtained by restricting the source and enlarging the
power-torsion quotient. -/
noncomputable def idealSheafPowerQuotientHomTransition
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealSheafPowerQuotientHomStage I ℱ n ⟶
      idealSheafPowerQuotientHomStage I ℱ (n + 1) :=
  AddCommGrpCat.ofHom
    ((Preadditive.rightComp (idealSheafPowerModule I (n + 1))
      (idealPowerTorsionQuotientTransition I ℱ n)).comp
        (Preadditive.leftComp (idealPowerTorsionQuotient I ℱ n)
          (idealSheafPowerTransition I n)))

/-- The sequential diagram `n ↦ Hom(I^n, ℱ / ℱ[I^n])`. -/
noncomputable def idealSheafPowerQuotientHomDiagram
    (I : X.IdealSheafData) (ℱ : X.Modules) : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (idealSheafPowerQuotientHomTransition I ℱ)

/-- Evaluation of a quotient-valued ideal-power morphism on the support complement. -/
noncomputable def idealSheafPowerQuotientHomToComplementSectionsStageMap
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealSheafPowerQuotientHomStage I ℱ n ⟶ Γ(ℱ, I.openComplement) :=
  AddCommGrpCat.ofHom
    { toFun := fun φ ↦
        (idealPowerTorsionQuotientComplementIso I ℱ n).hom
          (φ.val.app (op I.openComplement) (idealSheafPowerComplementUnit I n))
      map_zero' := by exact map_zero _
      map_add' := by intro φ ψ; exact map_add _ _ _ }

/-- The quotient-valued stage evaluations commute with their transition morphisms. -/
theorem idealSheafPowerQuotientHomToComplementSectionsStageMap_naturality
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealSheafPowerQuotientHomTransition I ℱ n ≫
        idealSheafPowerQuotientHomToComplementSectionsStageMap I ℱ (n + 1) =
      idealSheafPowerQuotientHomToComplementSectionsStageMap I ℱ n := sorry

/-- The canonical additive map from `colim_n Hom(I^n, ℱ / ℱ[I^n])` to sections of `ℱ` on the
complement of the ideal support. -/
noncomputable def idealSheafPowerQuotientHomColimitToComplementSections
    (I : X.IdealSheafData) (ℱ : X.Modules) :
    colimit (idealSheafPowerQuotientHomDiagram I ℱ) ⟶ Γ(ℱ, I.openComplement) :=
  Functor.ofSequence.colimitDesc
    (idealSheafPowerQuotientHomTransition I ℱ)
    (idealSheafPowerQuotientHomToComplementSectionsStageMap I ℱ)
    (idealSheafPowerQuotientHomToComplementSectionsStageMap_naturality I ℱ)

/-- The quotient comparison restricts to its defining evaluation on every stage. -/
@[reassoc]
theorem idealSheafPowerQuotientHomColimitToComplementSections_ι
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    colimit.ι (idealSheafPowerQuotientHomDiagram I ℱ) n ≫
        idealSheafPowerQuotientHomColimitToComplementSections I ℱ =
      idealSheafPowerQuotientHomToComplementSectionsStageMap I ℱ n := sorry

/-- Restricting the quotient comparison to an affine open agrees with restricting its stage
evaluation. -/
theorem idealSheafPowerQuotientHomColimitToComplementSections_restrict_affine
    (I : X.IdealSheafData) (ℱ : X.Modules) (V : X.affineOpens) (n : ℕ) :
    colimit.ι (idealSheafPowerQuotientHomDiagram I ℱ) n ≫
        idealSheafPowerQuotientHomColimitToComplementSections I ℱ ≫
          ℱ.presheaf.map (homOfLE (inf_le_left :
            I.openComplement ⊓ (V : X.Opens) ≤ I.openComplement)).op =
      idealSheafPowerQuotientHomToComplementSectionsStageMap I ℱ n ≫
        ℱ.presheaf.map (homOfLE (inf_le_left :
          I.openComplement ⊓ (V : X.Opens) ≤ I.openComplement)).op := sorry

/-- For a quasi-compact quasi-separated scheme, a finite-type ideal sheaf, and a
quasi-coherent module sheaf, the canonical quotient ideal-power comparison is an isomorphism. -/
theorem isIso_idealSheafPowerQuotientHomColimitToComplementSections
    [CompactSpace X.carrier] [QuasiSeparatedSpace X.carrier]
    (I : X.IdealSheafData) (hI : I.IsFiniteType)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso (idealSheafPowerQuotientHomColimitToComplementSections I ℱ) := sorry

end AlgebraicGeometry.Scheme.Modules
