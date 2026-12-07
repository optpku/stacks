module
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

@[expose] public section
open CategoryTheory
open scoped ChangeOfRings TensorProduct
noncomputable section
universe c v u

set_option backward.isDefEq.respectTransparency false

namespace SheafOfModules.TensorScalarExtension
variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}

/-- A commutative view of the same ring operations; only the commutativity law is added. -/
def commView (R : Cᵒᵖ ⥤ RingCat.{u})
    (hR : ∀ U (x y : R.obj U), x * y = y * x) : Cᵒᵖ ⥤ CommRingCat.{u} where
  obj U := @CommRingCat.of (R.obj U) { (inferInstance : Ring (R.obj U)) with mul_comm := hR U }
  map {U V} f := @CommRingCat.ofHom
    (R.obj U) (R.obj V)
    { (inferInstance : Ring (R.obj U)) with mul_comm := hR U }
    { (inferInstance : Ring (R.obj V)) with mul_comm := hR V } (R.map f).hom
  map_id U := by apply CommRingCat.hom_ext; exact congrArg RingCat.Hom.hom (R.map_id U)
  map_comp f g := by apply CommRingCat.hom_ext; exact congrArg RingCat.Hom.hom (R.map_comp f g)

/-- Forgetting the commutative view recovers precisely the original ring presheaf. -/
theorem commView_forget (R : Cᵒᵖ ⥤ RingCat.{u})
    (hR : ∀ U (x y : R.obj U), x * y = y * x) :
    commView R hR ⋙ forget₂ CommRingCat RingCat = R := rfl

/-- The original ring map between the commutative views. -/
def commMap {R R' : Cᵒᵖ ⥤ RingCat.{u}} (α : R ⟶ R')
    (hR : ∀ U (x y : R.obj U), x * y = y * x)
    (hR' : ∀ U (x y : R'.obj U), x * y = y * x) :
    commView R hR ⟶ commView R' hR' where
  app U := @CommRingCat.ofHom (R.obj U) (R'.obj U)
    { (inferInstance : Ring (R.obj U)) with mul_comm := hR U }
    { (inferInstance : Ring (R'.obj U)) with mul_comm := hR' U } (α.app U).hom
  naturality _ _ f := by
    apply CommRingCat.hom_ext
    exact congrArg RingCat.Hom.hom (α.naturality f)

variable {R R' : Sheaf J RingCat.{u}} (α : R ⟶ R')
variable (hR : ∀ U (x y : R.obj.obj U), x * y = y * x)
variable (hR' : ∀ U (x y : R'.obj.obj U), x * y = y * x)
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Extension uses sectionwise tensors followed by module sheafification. -/
def functor : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R' :=
  SheafOfModules.forget R ⋙
    PresheafOfModules.SameSiteTensorExtension.functor (commMap α.hom hR hR') ⋙
    PresheafOfModules.sheafification (R₀ := R'.obj) (R := R') (𝟙 R'.obj)

/-- The Hom equivalence consists of the actual sheafification and tensor Hom maps. -/
def homEquiv (M : SheafOfModules.{u} R) (N : SheafOfModules.{u} R') :
    ((functor α hR hR').obj M ⟶ N) ≃
      (M ⟶ (SheafOfModules.restrictScalars α).obj N) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R'.obj)).homEquiv _ _).trans
    (((PresheafOfModules.SameSiteTensorExtension.adjunction
        (commMap α.hom hR hR')).homEquiv M.val N.val).trans
      ((SheafOfModules.fullyFaithfulForget R).homEquiv
        (X := M) (Y := (SheafOfModules.restrictScalars α).obj N)).symm)

/-- The scalar adjunction has concrete tensor/sheafification Hom maps. -/
def adjunction : functor α hR hR' ⊣ SheafOfModules.restrictScalars α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv α hR hR'
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        have h := ((PresheafOfModules.SameSiteTensorExtension.adjunction
          (commMap α.hom hR hR')).comp
            (PresheafOfModules.sheafificationAdjunction (𝟙 R'.obj))).homEquiv_naturality_left_symm
              f.val g.val
        rw [Adjunction.comp_homEquiv] at h
        exact h
      homEquiv_naturality_right := by
        intro M N N' f g
        apply (SheafOfModules.forget R).map_injective
        have h := ((PresheafOfModules.SameSiteTensorExtension.adjunction
          (commMap α.hom hR hR')).comp
            (PresheafOfModules.sheafificationAdjunction (𝟙 R'.obj))).homEquiv_naturality_right
              f g
        rw [Adjunction.comp_homEquiv] at h
        exact h }

/-- The actual map from sectionwise scalar extension to its associated module sheaf. -/
def sectionComparison (M : SheafOfModules.{u} R) :
    PresheafOfModules.SameSiteTensorExtension.obj (commMap α.hom hR hR') M.val ⟶
      ((functor α hR hR').obj M).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R'.obj)).unit.app _

/-- Sheafification makes the sectionwise scalar-extension comparison locally surjective. -/
theorem sectionComparison_locallySurjective (M : SheafOfModules.{u} R) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R'.obj).map (sectionComparison α hR hR' M)) := by
  change Presheaf.IsLocallySurjective J (toSheafify J _)
  infer_instance

/-- A pure scalar-extension tensor, mapped by the actual sheafification unit. -/
def scalarTensorSection (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (s : R'.obj.obj U) (m : M.val.obj U) :
    ((functor α hR hR').obj M).val.obj U :=
  (sectionComparison α hR hR' M).app U
    (s ⊗ₜ[(commView R.obj hR).obj U, ((commMap α.hom hR hR').app U).hom] m)

/-- The tensor/sheafification adjunction unit is precisely `m ↦ 1 ⊗ m`. -/
@[simp]
theorem unit_app (M : SheafOfModules.{u} R) (U : Cᵒᵖ) (m : M.val.obj U) :
    ((adjunction α hR hR').unit.app M).val.app U m =
      scalarTensorSection α hR hR' M U 1 m := rfl

/-- The extended coefficient ring acts on the first tensor factor. -/
theorem scalarTensorSection_smul (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (a s : R'.obj.obj U) (m : M.val.obj U) :
    scalarTensorSection α hR hR' M U (a * s) m =
      a • scalarTensorSection α hR hR' M U s m := by
  let f : (PresheafOfModules.SameSiteTensorExtension.obj
      (commMap α.hom hR hR') M.val).obj U →ₗ[R'.obj.obj U]
      ((functor α hR hR').obj M).val.obj U :=
    ((sectionComparison α hR hR' M).app U).hom
  change f ((a * s) ⊗ₜ[(commView R.obj hR).obj U,
      ((commMap α.hom hR hR').app U).hom] m) =
    a • f (s ⊗ₜ[(commView R.obj hR).obj U, ((commMap α.hom hR hR').app U).hom] m)
  have ht := ModuleCat.ExtendScalars.smul_tmul
    (R := (commView R.obj hR).obj U) (S := (commView R'.obj hR').obj U)
    (f := ((commMap α.hom hR hR').app U).hom) (M := M.val.obj U) a s m
  exact (congrArg f ht).symm.trans (f.map_smul a _)

/-- Every pure tensor is an extended scalar times the actual adjunction unit. -/
theorem scalarTensorSection_eq_smul_unit (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (s : R'.obj.obj U) (m : M.val.obj U) :
    scalarTensorSection α hR hR' M U s m =
      s • (show ((functor α hR hR').obj M).val.obj U from
        ((adjunction α hR hR').unit.app M).val.app U m) := by
  rw [unit_app, ← scalarTensorSection_smul, mul_one]

/-- Pure scalar-extension tensors commute with restriction. -/
theorem scalarTensorSection_map (M : SheafOfModules.{u} R) {U V : Cᵒᵖ} (i : U ⟶ V)
    (s : R'.obj.obj U) (m : M.val.obj U) :
    ((functor α hR hR').obj M).val.map i (scalarTensorSection α hR hR' M U s m) =
      scalarTensorSection α hR hR' M V (R'.obj.map i s) (M.val.map i m) := by
  let q := sectionComparison α hR hR' M
  exact (PresheafOfModules.naturality_apply q i _).symm.trans
    (congrArg (fun t ↦ q.app V t)
      (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.restriction_tmul
        (commMap α.hom hR hR') M.val i s m))

/-- On a covering sieve, every section of the tensor/sheafification scalar extension
is a finite sum of extended coefficients times images under the actual adjunction unit.
The empty sum is allowed, in particular for the zero section. -/
theorem locally_sum_unit (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (t : ((functor α hR hR').obj M).val.obj U) :
    ∃ S : Sieve U.unop, S ∈ J U.unop ∧
      ∀ ⦃V : C⦄ (i : V ⟶ U.unop), S i →
        ∃ l : Finset (R'.obj.obj (Opposite.op V) × M.val.obj (Opposite.op V)),
          ((functor α hR hR').obj M).val.map i.op t =
            ∑ p ∈ l, p.1 •
              (show ((functor α hR hR').obj M).val.obj (Opposite.op V) from
                ((adjunction α hR hR').unit.app M).val.app (Opposite.op V) p.2) := by
  classical
  let q := sectionComparison α hR hR' M
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R'.obj).map q) :=
    sectionComparison_locallySurjective α hR hR' M
  refine ⟨Presheaf.imageSieve ((PresheafOfModules.toPresheaf R'.obj).map q) t,
    Presheaf.imageSieve_mem (U := U) J ((PresheafOfModules.toPresheaf R'.obj).map q) t, ?_⟩
  rintro V i ⟨x, hx⟩
  change q.app (Opposite.op V) x = ((functor α hR hR').obj M).val.map i.op t at hx
  letI := ((commMap α.hom hR hR').app (Opposite.op V)).hom.toAlgebra
  obtain ⟨l, hl⟩ := TensorProduct.exists_finset x
  refine ⟨l, ?_⟩
  rw [← hx, hl]
  rw [show ∀ z, q.app (Opposite.op V) z = (q.app (Opposite.op V)).hom z from fun _ ↦ rfl,
    map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact scalarTensorSection_eq_smul_unit α hR hR' M (Opposite.op V) p.1 p.2

section Canonical
variable [(SheafOfModules.restrictScalars.{u} α).IsRightAdjoint]

/-- The specified comparison with the original selected scalar extension. -/
def canonicalIso : functor α hR hR' ≅ ChangeOfRings.extendScalars α :=
  ChangeOfRings.extendScalarsIso α (adjunction α hR hR')

/-- A pure tensor as a section of the original scalar-extension functor. -/
def canonicalTensorSection (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (s : R'.obj.obj U) (m : M.val.obj U) :
    ((ChangeOfRings.extendScalars α).obj M).val.obj U :=
  ((canonicalIso α hR hR').hom.app M).val.app U (scalarTensorSection α hR hR' M U s m)

/-- The transported pure tensor uses the original extension/restriction unit. -/
theorem canonicalTensorSection_eq_smul_unit (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (s : R'.obj.obj U) (m : M.val.obj U) :
    canonicalTensorSection α hR hR' M U s m =
      s • (show ((ChangeOfRings.extendScalars α).obj M).val.obj U from
        ((ChangeOfRings.extendRestrictAdjunction α).unit.app M).val.app U m) := by
  have hu := congrArg (fun f ↦ f.val.app U m)
    (ChangeOfRings.extendScalarsIso_unit_hom_app α (adjunction α hR hR') M)
  change ((canonicalIso α hR hR').hom.app M).val.app U
    (((adjunction α hR hR').unit.app M).val.app U m) = _ at hu
  let f : ((functor α hR hR').obj M).val.obj U →ₗ[R'.obj.obj U]
      ((ChangeOfRings.extendScalars α).obj M).val.obj U :=
    (((canonicalIso α hR hR').hom.app M).val.app U).hom
  change f (scalarTensorSection α hR hR' M U s m) = _
  rw [scalarTensorSection_eq_smul_unit]
  exact (f.map_smul s _).trans
    (congrArg (fun x : ((ChangeOfRings.extendScalars α).obj M).val.obj U ↦ s • x) hu)

/-- The original unit is the image of `1 ⊗ m` under the specified comparison. -/
theorem canonical_unit_app (M : SheafOfModules.{u} R) (U : Cᵒᵖ) (m : M.val.obj U) :
    ((ChangeOfRings.extendRestrictAdjunction α).unit.app M).val.app U m =
      canonicalTensorSection α hR hR' M U 1 m := by
  rw [canonicalTensorSection_eq_smul_unit, one_smul]

/-- The extended coefficient ring acts by multiplication on transported pure tensors. -/
theorem canonicalTensorSection_smul (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (a s : R'.obj.obj U) (m : M.val.obj U) :
    canonicalTensorSection α hR hR' M U (a * s) m =
      a • canonicalTensorSection α hR hR' M U s m := by
  simp only [canonicalTensorSection_eq_smul_unit, mul_smul]

/-- Transported pure tensors commute with restriction in the original scalar extension. -/
theorem canonicalTensorSection_map (M : SheafOfModules.{u} R) {U V : Cᵒᵖ}
    (i : U ⟶ V) (s : R'.obj.obj U) (m : M.val.obj U) :
    ((ChangeOfRings.extendScalars α).obj M).val.map i
      (canonicalTensorSection α hR hR' M U s m) =
      canonicalTensorSection α hR hR' M V (R'.obj.map i s) (M.val.map i m) := by
  unfold canonicalTensorSection
  rw [← PresheafOfModules.naturality_apply, scalarTensorSection_map]

/-- Every section of the original scalar extension is locally a finite sum
`∑ s_j • η(m_j)`, with `η` the original extension/restriction adjunction unit. -/
theorem extendScalars_locally_sum_unit
    (hR : ∀ U (x y : R.obj.obj U), x * y = y * x)
    (hR' : ∀ U (x y : R'.obj.obj U), x * y = y * x)
    (M : SheafOfModules.{u} R) (U : Cᵒᵖ)
    (t : ((ChangeOfRings.extendScalars α).obj M).val.obj U) :
    ∃ S : Sieve U.unop, S ∈ J U.unop ∧
      ∀ ⦃V : C⦄ (i : V ⟶ U.unop), S i →
        ∃ l : Finset (R'.obj.obj (Opposite.op V) × M.val.obj (Opposite.op V)),
          ((ChangeOfRings.extendScalars α).obj M).val.map i.op t =
            ∑ p ∈ l, p.1 •
              (show ((ChangeOfRings.extendScalars α).obj M).val.obj (Opposite.op V) from
                ((ChangeOfRings.extendRestrictAdjunction α).unit.app M).val.app
                  (Opposite.op V) p.2) := by
  classical
  let e := (canonicalIso α hR hR').app M
  obtain ⟨S, hS, h⟩ := locally_sum_unit α hR hR' M U (e.inv.val.app U t)
  refine ⟨S, hS, ?_⟩
  intro V i hi
  obtain ⟨l, hl⟩ := h i hi
  refine ⟨l, ?_⟩
  have he : e.hom.val.app U (e.inv.val.app U t) = t :=
    congrArg (fun f ↦ f.val.app U t) e.inv_hom_id
  simp_rw [← scalarTensorSection_eq_smul_unit α hR hR'] at hl
  have hh := congrArg (fun x ↦ e.hom.val.app (Opposite.op V) x) hl
  rw [map_sum] at hh
  rw [PresheafOfModules.naturality_apply] at hh
  change ((ChangeOfRings.extendScalars α).obj M).val.map i.op
    (e.hom.val.app U (e.inv.val.app U t)) = _ at hh
  rw [he] at hh
  exact hh.trans (Finset.sum_congr rfl (fun p hp ↦
    (canonicalTensorSection_eq_smul_unit α hR hR' M (Opposite.op V) p.1 p.2)))

end Canonical

end SheafOfModules.TensorScalarExtension
