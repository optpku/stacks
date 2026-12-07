module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower

/-!
# Tensor powers on a nonvanishing open

An invertible-module section trivializes the module on its nonvanishing open. This file extends
that trivialization to nonnegative tensor powers and uses it to contract a corresponding twist.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Invertible

variable {X : Scheme.{u}}

/-- On the nonvanishing open of a section of an invertible module, every nonnegative tensor
power is canonically trivial. -/
noncomputable def nonvanishingPowerTrivialization
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (n : ℕ) :
    (L ^⊗ (n : ℤ)).over
        (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)) ≅
      𝟙_ (SheafOfModules
        (X.ringCatSheaf.over
          (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
            (RingedSpace.sectionFromTop L s)))) :=
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R := SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  let e : L.over U ≅ 𝟙_ (SheafOfModules (X.ringCatSheaf.over U)) :=
    (RingedSpace.SectionNonvanishing.trivialization X.toRingedSpace L
      (RingedSpace.sectionFromTop L s)).symm ≪≫
      R.mapIso (RingedSpace.unitIsoTensorUnit X.toRingedSpace) ≪≫
        (@Functor.Monoidal.εIso _ _ _ _ _ _ R
          (SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U)).symm
  R.mapIso (RingedSpace.InvertiblePower.natIso L n).symm ≪≫
    R.mapIso (RingedSpace.TensorPower.monoidalComparison.iso L n).symm ≪≫
    (@Functor.Monoidal.tensorPowerIso
      (RingedSpace.Modules X.toRingedSpace)
      (SheafOfModules (X.ringCatSheaf.over U))
      SheafOfModules.instCategory SheafOfModules.instCategory
      (RingedSpace.modulesMonoidalCategory X.toRingedSpace) _ R
      (SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U)
      L n).symm ≪≫
    tensorPowerMapIso e n ≪≫
      tensorPowerWithDegreeZeroSelfIso
        (Iso.refl (𝟙_ (SheafOfModules (X.ringCatSheaf.over U)))) n

/-- Restriction to the nonvanishing open followed by its power trivialization contracts a
nonnegative invertible-module twist. -/
noncomputable def nonvanishingTwistContraction
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ) :
    (F ⊗ (L ^⊗ (n : ℤ))).over
        (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)) ⟶
      F.over (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s)) :=
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R := SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  (@Functor.Monoidal.μIso _ _ _ _ _ _ R
      (SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U)
      F (L ^⊗ (n : ℤ))).inv ≫
    (𝟙 (F.over U) ⊗ₘ (nonvanishingPowerTrivialization L s n).hom) ≫
      (ρ_ (F.over U)).hom

section Computations

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The actual tensor power of the restricted section, as a morphism from the local
tensor unit. We tensor the forward section morphism and transport it through the
specified restriction and natural/integral power comparisons. -/
noncomputable def nonvanishingPowerSectionHom
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (n : ℕ) :
    𝟙_ (SheafOfModules (X.ringCatSheaf.over
      (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s)))) ⟶
      (L ^⊗ (n : ℤ)).over
        (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)) :=
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R : X.Modules ⥤ SheafOfModules (X.ringCatSheaf.over U) :=
    SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  let hR := SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U
  let q := (@Functor.Monoidal.εIso _ _ _ _ _ _ R hR).hom ≫
    R.map (RingedSpace.unitIsoTensorUnit X.toRingedSpace).inv ≫
    RingedSpace.sectionOverHom X.toRingedSpace L (RingedSpace.sectionFromTop L s) U
  (tensorPowerWithDegreeZeroSelfIso
      (Iso.refl (𝟙_ (SheafOfModules (X.ringCatSheaf.over U)))) n).inv ≫
    tensorPowerMap q n ≫
    (@Functor.Monoidal.tensorPowerIso _ _ _ _ _ _ R hR L n).hom ≫
    R.map (RingedSpace.TensorPower.monoidalComparison.iso L n).hom ≫
    R.map (RingedSpace.InvertiblePower.natIso L n).hom

/-- The inverse of the power trivialization is the tensor power of the original
section morphism, not an unspecified choice of a local basis. -/
theorem nonvanishingPowerSectionHom_eq_inv
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (n : ℕ) :
    nonvanishingPowerSectionHom L s n = (nonvanishingPowerTrivialization L s n).inv := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R : X.Modules ⥤ SheafOfModules (X.ringCatSheaf.over U) :=
    SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  let hR := SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U
  let e := (RingedSpace.SectionNonvanishing.trivialization X.toRingedSpace L
      (RingedSpace.sectionFromTop L s)).symm ≪≫
    R.mapIso (RingedSpace.unitIsoTensorUnit X.toRingedSpace) ≪≫
    (@Functor.Monoidal.εIso _ _ _ _ _ _ R hR).symm
  have hp : ∀ k, tensorPowerMap e.inv k = (tensorPowerMapIso e k).inv := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change e.inv ⊗ₘ tensorPowerMap e.inv k = e.inv ⊗ₘ (tensorPowerMapIso e k).inv
        rw [ih]
  change (tensorPowerWithDegreeZeroSelfIso
      (Iso.refl (𝟙_ (SheafOfModules (X.ringCatSheaf.over U)))) n).inv ≫
    tensorPowerMap e.inv n ≫ _ = _
  rw [hp]
  simp only [nonvanishingPowerTrivialization, Iso.trans_inv, Category.assoc]
  rfl

/-- Normalization sends the actual tensor power of the nonvanishing section to the unit.
The equality holds as morphisms, and hence on every denominator subopen. -/
@[simp]
theorem nonvanishingPowerTrivialization_powerSection
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) (n : ℕ) :
    nonvanishingPowerSectionHom L s n ≫ (nonvanishingPowerTrivialization L s n).hom =
      𝟙 _ := by
  rw [nonvanishingPowerSectionHom_eq_inv]
  exact (nonvanishingPowerTrivialization L s n).inv_hom_id

/-- Insert the specified nonvanishing denominator power. The inverse is assembled from
its actual trivialization, the tensor comparison for restriction, and the right unitor;
no inverse is selected from a separate invertibility certificate. -/
noncomputable def nonvanishingTwistInsertion
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ) :
    F.over (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s)) ⟶
      (F ⊗ (L ^⊗ (n : ℤ))).over
        (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)) :=
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R : X.Modules ⥤ SheafOfModules (X.ringCatSheaf.over U) :=
    SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  (ρ_ (F.over U)).inv ≫
    (𝟙 (F.over U) ⊗ₘ (nonvanishingPowerTrivialization L s n).inv) ≫
      (@Functor.Monoidal.μIso _ _ _ _ _ _ R
        (SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U)
        F (L ^⊗ (n : ℤ))).hom

/-- Inserting the specified denominator power and then contracting recovers the section. -/
@[simp]
theorem nonvanishingTwistInsertion_comp_contraction
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ) :
    nonvanishingTwistInsertion L F s n ≫ nonvanishingTwistContraction L F s n = 𝟙 _ := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R : X.Modules ⥤ SheafOfModules (X.ringCatSheaf.over U) :=
    SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  let e : (F ⊗ (L ^⊗ (n : ℤ))).over U ≅ F.over U :=
    (@Functor.Monoidal.μIso _ _ _ _ _ _ R
      (SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U)
      F (L ^⊗ (n : ℤ))).symm ≪≫
    (Iso.refl (F.over U) ⊗ᵢ nonvanishingPowerTrivialization L s n) ≪≫ ρ_ (F.over U)
  simpa only [e, nonvanishingTwistInsertion, nonvanishingTwistContraction,
    U, R, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    tensorIso_hom, tensorIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc] using e.inv_hom_id

/-- Contracting and then inserting the specified denominator power recovers the numerator. -/
@[simp]
theorem nonvanishingTwistContraction_comp_insertion
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ) :
    nonvanishingTwistContraction L F s n ≫ nonvanishingTwistInsertion L F s n = 𝟙 _ := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R : X.Modules ⥤ SheafOfModules (X.ringCatSheaf.over U) :=
    SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  let e : (F ⊗ (L ^⊗ (n : ℤ))).over U ≅ F.over U :=
    (@Functor.Monoidal.μIso _ _ _ _ _ _ R
      (SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U)
      F (L ^⊗ (n : ℤ))).symm ≪≫
    (Iso.refl (F.over U) ⊗ᵢ nonvanishingPowerTrivialization L s n) ≪≫ ρ_ (F.over U)
  simpa only [e, nonvanishingTwistInsertion, nonvanishingTwistContraction,
    U, R, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    tensorIso_hom, tensorIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc] using e.hom_inv_id

/-- Insertion is multiplication by the actual tensor power of the original section. -/
theorem nonvanishingTwistInsertion_eq_sectionPower
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ) :
    nonvanishingTwistInsertion L F s n =
      let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s)
      let R : X.Modules ⥤ SheafOfModules (X.ringCatSheaf.over U) :=
    SheafOfModules.RingedSite.Localization.restriction X.sheaf U
      (ρ_ (F.over U)).inv ≫
        (𝟙 (F.over U) ⊗ₘ nonvanishingPowerSectionHom L s n) ≫
        (@Functor.Monoidal.μIso _ _ _ _ _ _ R
          (SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U)
          F (L ^⊗ (n : ℤ))).hom := by
  rw [nonvanishingPowerSectionHom_eq_inv]
  rfl

/-- The contraction bundled with its specified, structurally constructed inverse. -/
noncomputable def nonvanishingTwistContractionIso
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ) :
    (F ⊗ (L ^⊗ (n : ℤ))).over
        (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)) ≅
      F.over (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s)) where
  hom := nonvanishingTwistContraction L F s n
  inv := nonvanishingTwistInsertion L F s n
  hom_inv_id := nonvanishingTwistContraction_comp_insertion L F s n
  inv_hom_id := nonvanishingTwistInsertion_comp_contraction L F s n

/-- On every denominator subopen, contraction is characterized by reconstruction using
its explicitly inserted denominator. No choice of a local coordinate is needed. -/
theorem nonvanishingTwistContraction_apply_eq_iff
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ)
    (W : Over (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
      (RingedSpace.sectionFromTop L s)))
    (m : (F ⊗ (L ^⊗ (n : ℤ))).val.obj (op W.left))
    (t : F.val.obj (op W.left)) :
    (nonvanishingTwistContraction L F s n).val.app (op W) m = t ↔
      m = (nonvanishingTwistInsertion L F s n).val.app (op W) t := by
  have hm := congrArg (fun f ↦ f.val.app (op W) m)
    (nonvanishingTwistContraction_comp_insertion L F s n)
  have ht := congrArg (fun f ↦ f.val.app (op W) t)
    (nonvanishingTwistInsertion_comp_contraction L F s n)
  constructor
  · intro h
    change (nonvanishingTwistInsertion L F s n).val.app (op W)
      ((nonvanishingTwistContraction L F s n).val.app (op W) m) = m at hm
    rw [h] at hm
    exact hm.symm
  · intro h
    rw [h]
    exact ht

/-- Explicit denominator insertion commutes with every restriction inside the denominator
open. This includes empty subopens and exponent zero. -/
theorem nonvanishingTwistInsertion_restrict
    (L : X.Modules) [Invertible L] (F : X.Modules) (s : Γ(L, ⊤)) (n : ℕ)
    {V W : Over (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
      (RingedSpace.sectionFromTop L s))} (i : V ⟶ W)
    (t : F.val.obj (op W.left)) :
    ((F ⊗ (L ^⊗ (n : ℤ))).val.map i.left.op)
        ((nonvanishingTwistInsertion L F s n).val.app (op W) t) =
      (nonvanishingTwistInsertion L F s n).val.app (op V)
        (F.val.map i.left.op t) :=
  (PresheafOfModules.naturality_apply
    (nonvanishingTwistInsertion L F s n).val i.op t).symm

private theorem contraction_naturality_aux
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (K : C ⥤ D) [K.Monoidal] {A B P : C} (f : A ⟶ B) (q : K.obj P ⟶ 𝟙_ D) :
    K.map (f ⊗ₘ 𝟙 P) ≫ Functor.OplaxMonoidal.δ K B P ≫
        (𝟙 (K.obj B) ⊗ₘ q) ≫ (ρ_ (K.obj B)).hom =
      (Functor.OplaxMonoidal.δ K A P ≫
        (𝟙 (K.obj A) ⊗ₘ q) ≫ (ρ_ (K.obj A)).hom) ≫ K.map f := by
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, K.map_id]
  have hc : (K.map f ⊗ₘ 𝟙 (K.obj P)) ≫ (𝟙 (K.obj B) ⊗ₘ q) =
      (𝟙 (K.obj A) ⊗ₘ q) ≫ (K.map f ⊗ₘ 𝟙 (𝟙_ D)) := by
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  calc
    _ = Functor.OplaxMonoidal.δ K A P ≫
        ((K.map f ⊗ₘ 𝟙 (K.obj P)) ≫ (𝟙 (K.obj B) ⊗ₘ q)) ≫
          (ρ_ (K.obj B)).hom := by simp only [Category.assoc]
    _ = Functor.OplaxMonoidal.δ K A P ≫
        ((𝟙 (K.obj A) ⊗ₘ q) ≫ (K.map f ⊗ₘ 𝟙 (𝟙_ D))) ≫
          (ρ_ (K.obj B)).hom := by rw [hc]
    _ = _ := by simp only [Category.assoc, tensorHom_id, rightUnitor_naturality]

/-- Denominator contraction is natural in the coefficient module. In particular the
same construction applies to every integral power used as the coefficient module. -/
theorem nonvanishingTwistContraction_naturality
    (L : X.Modules) [Invertible L] {F G : X.Modules} (f : F ⟶ G)
    (s : Γ(L, ⊤)) (n : ℕ) :
    (f ⊗ₘ 𝟙 (L ^⊗ (n : ℤ))).over
        (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)) ≫ nonvanishingTwistContraction L G s n =
      nonvanishingTwistContraction L F s n ≫
        f.over (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
          (RingedSpace.sectionFromTop L s)) := by
  let U := RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
    (RingedSpace.sectionFromTop L s)
  let R : X.Modules ⥤ SheafOfModules (X.ringCatSheaf.over U) :=
    SheafOfModules.RingedSite.Localization.restriction X.sheaf U
  letI := SheafOfModules.RingedSite.Localization.restrictionMonoidal X.sheaf U
  let P : X.Modules := L ^⊗ (n : ℤ)
  let e : R.obj P ≅ 𝟙_ (SheafOfModules (X.ringCatSheaf.over U)) :=
    nonvanishingPowerTrivialization L s n
  change R.map (f ⊗ₘ 𝟙 P) ≫ Functor.OplaxMonoidal.δ R G P ≫
      (𝟙 (R.obj G) ⊗ₘ e.hom) ≫ (ρ_ (R.obj G)).hom =
    (Functor.OplaxMonoidal.δ R F P ≫
      (𝟙 (R.obj F) ⊗ₘ e.hom) ≫ (ρ_ (R.obj F)).hom) ≫ R.map f
  exact contraction_naturality_aux R f e.hom

end Computations

end AlgebraicGeometry.Scheme.Modules.Invertible
