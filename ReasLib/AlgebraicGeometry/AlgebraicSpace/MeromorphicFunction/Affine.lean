module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.RingTheory.Localization.TotalQuotient.Etale
public import Mathlib.RingTheory.Flat.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine

/-!
# Regular sections on affine étale charts

On an affine scheme étale over an algebraic space, regular structure sections
are precisely the nonzerodivisors of its ring of sections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For an affine étale chart of an algebraic space, the regular-section submonoid
equals the nonzerodivisors of its ring of structure sections. -/
theorem regularStructureSections_eq_nonZeroDivisors
    {S : Scheme.{u}} {X : AlgebraicSpace S} (U : affineEtaleSite X) :
    (regularStructureSections X).obj (op U.obj) =
      nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)) :=
  by
    ext s
    rw [mem_regularStructureSections_iff]
    let Y := U.obj.left.left
    let t : Γ(Y, ⊤) := s.down
    have hdown :
        s ∈ nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)) ↔
          IsSMulRegular Γ(Y, ⊤) t := by
      rw [mem_nonZeroDivisors_iff_left, isSMulRegular_iff_right_eq_zero_of_smul]
      constructor
      · intro h a ha
        exact congrArg ULift.down (h (ULift.up a) (ULift.ext _ _ ha))
      · intro h a ha
        exact ULift.ext _ _ (h a.down (congrArg ULift.down ha))
    rw [hdown]
    simp only [IsRegularEtaleSection, Scheme.IsRegularStructureSection,
      RingedSpace.IsRegularSection, SheafOfModules.IsRegularSection,
      SheafOfModules.regularSectionHom, Equiv.symm_apply_apply]
    let M := SheafOfModules.unit Y.toRingedSpace.ringCatSheaf
    let m := RingedSpace.globalSectionMul t M
    change Mono m ↔ IsSMulRegular Γ(Y, ⊤) t
    constructor
    · intro h
      letI := h
      have hi := (ModuleCat.mono_iff_injective
        ((SheafOfModules.evaluation Y.toRingedSpace.ringCatSheaf (op ⊤)).map m)).mp
          (inferInstance : Mono
            ((SheafOfModules.evaluation Y.toRingedSpace.ringCatSheaf (op ⊤)).map m))
      change Function.Injective (fun a : Γ(Y, ⊤) ↦ t * a)
      change Function.Injective (fun a : Γ(Y, ⊤) ↦
        (Y.presheaf.map (TopologicalSpace.Opens.leTop (⊤ : Y.Opens)).op t) * a) at hi
      have he : (TopologicalSpace.Opens.leTop (⊤ : Y.Opens)).op =
          𝟙 (op (⊤ : Y.Opens)) := Subsingleton.elim _ _
      rw [he, Y.presheaf.map_id] at hi
      exact hi
    · intro h
      apply (SheafOfModules.forget Y.toRingedSpace.ringCatSheaf).mono_of_mono_map
      apply PresheafOfModules.mono_of_injective
      intro W a b hab
      change Γ(Y, W.unop) at a b
      change (Y.presheaf.map (TopologicalSpace.Opens.leTop W.unop).op t) * a =
        (Y.presheaf.map (TopologicalSpace.Opens.leTop W.unop).op t) * b at hab
      apply TopCat.Presheaf.section_ext Y.sheaf W.unop a b
      intro x hx
      letI := Y.presheaf.algebra_section_stalk ⟨x, (show x ∈ (⊤ : Y.Opens) from trivial)⟩
      letI := (isAffineOpen_top Y).isLocalization_stalk
        ⟨x, (show x ∈ (⊤ : Y.Opens) from trivial)⟩
      have hr := h.of_isLocalization (Y.presheaf.stalk x)
        ((isAffineOpen_top Y).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl
      apply hr
      change (Y.presheaf.germ ⊤ x trivial t) * (Y.presheaf.germ W.unop x hx a) =
        (Y.presheaf.germ ⊤ x trivial t) * (Y.presheaf.germ W.unop x hx b)
      have hh := congrArg (Y.presheaf.germ W.unop x hx) hab
      simpa only [map_mul, Y.presheaf.germ_res_apply] using hh

/-- Membership in the regular-section submonoid of an affine étale object is membership
in the nonzerodivisors of the same ring of sections. -/
theorem mem_regularStructureSections_iff_mem_nonZeroDivisors
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : affineEtaleSite X}
    (s : (commStructureSheafLift X).obj.obj (op U.obj)) :
    s ∈ (regularStructureSections X).obj (op U.obj) ↔
      s ∈ nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)) :=
  by
    rw [regularStructureSections_eq_nonZeroDivisors]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Membership in the regular-section submonoid of an affine étale object is equivalent
to the underlying unlifted section being a nonzerodivisor of `Γ(U, 𝒪_U)`. -/
theorem mem_regularStructureSections_iff_down_mem_nonZeroDivisors
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : affineEtaleSite X}
    (s : (commStructureSheafLift X).obj.obj (op U.obj)) :
    s ∈ (regularStructureSections X).obj (op U.obj) ↔
      s.down ∈ nonZeroDivisors Γ((smallEtaleToScheme X).obj U.obj, ⊤) :=
  by
    rw [mem_regularStructureSections_iff_mem_nonZeroDivisors]
    change (s : ULift.{u + 1} Γ(U.obj.left.left, ⊤)) ∈
        nonZeroDivisors (ULift.{u + 1} Γ(U.obj.left.left, ⊤)) ↔
      (s.down : Γ(U.obj.left.left, ⊤)) ∈ nonZeroDivisors Γ(U.obj.left.left, ⊤)
    let e : ULift.{u + 1} Γ(U.obj.left.left, ⊤) ≃+* Γ(U.obj.left.left, ⊤) :=
      ULift.ringEquiv
    constructor
    · intro h
      exact mem_nonZeroDivisors_of_injective (f := e.symm) e.symm.injective h
    · intro h
      exact mem_nonZeroDivisors_of_injective (f := e) e.injective h

/-- An étale section of `𝒪_X` over an affine étale object is regular if and only if it
is a nonzerodivisor of the corresponding ring of sections. -/
theorem isRegularEtaleSection_iff_mem_nonZeroDivisors
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : affineEtaleSite X}
    (s : (commStructureSheafLift X).obj.obj (op U.obj)) :
    IsRegularEtaleSection s ↔
      s ∈ nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)) :=
  by
    rw [← mem_regularStructureSections_iff, mem_regularStructureSections_iff_mem_nonZeroDivisors]

open scoped TensorProduct

section Restriction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The actual morphism between affine étale charts is étale. -/
theorem affineEtale_chartMap_etale {V U : affineEtaleSite X} (f : V ⟶ U) :
    AlgebraicGeometry.Etale f.hom.left.left := by
  apply etale_of_comp V.obj.hom U.obj.hom f.hom.left
  · simpa using V.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.obj.left)
  · simpa using U.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.obj.left)
  · exact (smallEtaleSite.w f.hom).symm

/-- Étaleness of the actual (unlifted) global-sections restriction. -/
theorem affineEtale_appTop_etale {V U : affineEtaleSite X} (f : V ⟶ U) :
    f.hom.left.left.appTop.hom.Etale := by
  letI := affineEtale_chartMap_etale f
  exact HasRingHomProperty.appTop @AlgebraicGeometry.Etale f.hom.left.left inferInstance

/-- Étaleness of the actual universe-lifted structure-sheaf restriction. -/
theorem affineEtale_structureRestriction_etale {V U : affineEtaleSite X} (f : V ⟶ U) :
    ((commStructureSheafLift X).obj.map f.hom.op).hom.Etale := by
  let A := Γ(U.obj.left.left, ⊤)
  let B := Γ(V.obj.left.left, ⊤)
  letI : Algebra A B := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale A B := affineEtale_appTop_etale f
  letI : Algebra (ULift.{u + 1} A) (ULift.{u + 1} B) := ULift.algebra' A (ULift.{u + 1} B)
  letI : Algebra.Etale A (ULift.{u + 1} A) :=
    Algebra.Etale.of_equiv (ULift.algEquiv (R := A) (A := A)).symm
  letI : Algebra.Etale A (ULift.{u + 1} B) :=
    Algebra.Etale.of_equiv (ULift.algEquiv (R := A) (A := B)).symm
  change Algebra.Etale (ULift.{u + 1} A) (ULift.{u + 1} B)
  exact Algebra.Etale.of_restrictScalars A (ULift.{u + 1} A) (ULift.{u + 1} B)

/-- Affine values of the localization presheaf are localizations at all nonzerodivisors. -/
theorem affineEtale_localizationPresheaf_isLocalization (U : affineEtaleSite X) :
    IsLocalization (nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)))
      ((regularStructureSections X).localizationPresheaf.obj (op U.obj)) := by
  rw [← regularStructureSections_eq_nonZeroDivisors U]
  infer_instance

/-- The canonical comparison, characterized by the identity on structure sections.
Both rings are explicit quotient localizations; transport the identity along the
proved equality of denominator submonoids, without choosing fraction representatives. -/
noncomputable def affineEtale_localizationEquiv (U : affineEtaleSite X) :
    (regularStructureSections X).localizationPresheaf.obj (op U.obj) ≃ₐ[
      (commStructureSheafLift X).obj.obj (op U.obj)]
      Localization.totalQuotientRing ((commStructureSheafLift X).obj.obj (op U.obj)) := by
  change Localization ((regularStructureSections X).obj (op U.obj)) ≃ₐ[
    (commStructureSheafLift X).obj.obj (op U.obj)]
      Localization (nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)))
  rw [regularStructureSections_eq_nonZeroDivisors U]

/-- Restriction preserves nonzerodivisors on the actual affine chart rings. -/
theorem affineEtale_structureRestriction_nonZeroDivisors {V U : affineEtaleSite X}
    (f : V ⟶ U) :
    nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)) ≤
      (nonZeroDivisors ((commStructureSheafLift X).obj.obj (op V.obj))).comap
        ((commStructureSheafLift X).obj.map f.hom.op).hom := by
  rw [← regularStructureSections_eq_nonZeroDivisors U,
    ← regularStructureSections_eq_nonZeroDivisors V]
  exact (regularStructureSections X).map f.hom.op

/-- The actual localization restriction agrees with the map of total quotient rings. -/
theorem affineEtale_localizationEquiv_naturality {V U : affineEtaleSite X}
    (f : V ⟶ U) :
    (affineEtale_localizationEquiv V).toRingHom.comp
        ((regularStructureSections X).localizationPresheaf.map f.hom.op).hom =
      (Localization.totalQuotientMap
        ((commStructureSheafLift X).obj.map f.hom.op).hom
        (affineEtale_structureRestriction_nonZeroDivisors f)).comp
          (affineEtale_localizationEquiv U).toRingHom := by
  apply IsLocalization.ringHom_ext ((regularStructureSections X).obj (op U.obj))
  ext a
  change affineEtale_localizationEquiv V
      (IsLocalization.map
        ((regularStructureSections X).localizationPresheaf.obj (op V.obj))
        ((commStructureSheafLift X).obj.map f.hom.op).hom
        ((regularStructureSections X).map f.hom.op) (algebraMap _ _ a)) =
    Localization.totalQuotientMap _ (affineEtale_structureRestriction_nonZeroDivisors f)
      (affineEtale_localizationEquiv U (algebraMap _ _ a))
  rw [IsLocalization.map_eq, AlgEquiv.commutes, AlgEquiv.commutes,
    Localization.totalQuotientMap_apply]

/-- On pure tensors the algebraic base-change comparison is the actual restriction,
followed by multiplication by the target structure section. No étaleness assumption
is requested from the caller: it follows from the chart morphism. -/
theorem affineEtale_totalQuotientBaseChange_tmul {V U : affineEtaleSite X}
    (f : V ⟶ U)
    (q : Localization.totalQuotientRing ((commStructureSheafLift X).obj.obj (op U.obj)))
    (b : (commStructureSheafLift X).obj.obj (op V.obj)) :
    letI := ((commStructureSheafLift X).obj.map f.hom.op).hom.toAlgebra
    letI := (affineEtale_structureRestriction_etale f).toAlgebra
    Localization.totalQuotientBaseChange
        (q ⊗ₜ[(commStructureSheafLift X).obj.obj (op U.obj)] b) =
      affineEtale_localizationEquiv V
        (((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
          ((affineEtale_localizationEquiv U).symm q)) *
        algebraMap _ (Localization.totalQuotientRing
          ((commStructureSheafLift X).obj.obj (op V.obj))) b := by
  letI := ((commStructureSheafLift X).obj.map f.hom.op).hom.toAlgebra
  letI := (affineEtale_structureRestriction_etale f).toAlgebra
  rw [Localization.totalQuotientBaseChange_tmul]
  congr 1
  change Localization.totalQuotientMap
    ((commStructureSheafLift X).obj.map f.hom.op).hom
    (affineEtale_structureRestriction_nonZeroDivisors f) q = _
  have h := DFunLike.congr_fun (affineEtale_localizationEquiv_naturality f)
    ((affineEtale_localizationEquiv U).symm q)
  change affineEtale_localizationEquiv V
      (((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
        ((affineEtale_localizationEquiv U).symm q)) =
    Localization.totalQuotientMap _ (affineEtale_structureRestriction_nonZeroDivisors f)
      (affineEtale_localizationEquiv U ((affineEtale_localizationEquiv U).symm q)) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

/-- On fractions the comparison sends the numerator and denominator to their restrictions. -/
theorem affineEtale_localizationRestriction_mk' {V U : affineEtaleSite X}
    (f : V ⟶ U) (a : (commStructureSheafLift X).obj.obj (op U.obj))
    (b : (regularStructureSections X).obj (op U.obj)) :
    ((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
        (IsLocalization.mk' (M := (regularStructureSections X).obj (op U.obj)) ((regularStructureSections X).localizationPresheaf.obj (op U.obj)) a b) =
      IsLocalization.mk' (M := (regularStructureSections X).obj (op V.obj)) ((regularStructureSections X).localizationPresheaf.obj (op V.obj)) (((commStructureSheafLift X).obj.map f.hom.op).hom a)
        ⟨((commStructureSheafLift X).obj.map f.hom.op).hom b,
          (regularStructureSections X).map f.hom.op b.property⟩ :=
  IsLocalization.map_mk' ((regularStructureSections X).map f.hom.op) a b

/-- Identity compatibility uses the actual presheaf restriction. -/
theorem affineEtale_localizationRestriction_id (U : affineEtaleSite X) :
    (regularStructureSections X).localizationPresheaf.map (𝟙 (op U.obj)) = 𝟙 _ :=
  (regularStructureSections X).localizationPresheaf.map_id _

/-- Composition compatibility uses the actual presheaf restriction (contravariantly). -/
theorem affineEtale_localizationRestriction_comp {W V U : affineEtaleSite X}
    (f : W ⟶ V) (g : V ⟶ U) :
    (regularStructureSections X).localizationPresheaf.map (f ≫ g).hom.op =
      (regularStructureSections X).localizationPresheaf.map g.hom.op ≫
        (regularStructureSections X).localizationPresheaf.map f.hom.op :=
  (regularStructureSections X).localizationPresheaf.map_comp g.hom.op f.hom.op

end Restriction

end AlgebraicGeometry.AlgebraicSpace
