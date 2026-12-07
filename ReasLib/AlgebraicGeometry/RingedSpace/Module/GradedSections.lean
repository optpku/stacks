module

public import ReasLib.Algebra.Module.GradedNatInt
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections

/-!
# Graded section rings and twisted section modules

For a module sheaf `L`, this file constructs the nonnegative graded section ring of its tensor
powers.  If `L` is invertible, it also constructs the integer-graded section module obtained by
twisting an arbitrary module sheaf by the integral powers of `L`.

The multiplication and action maps are explicit.  Their algebraic laws are separate theorem
statements, so downstream code can reuse the computational data without unfolding structure
instances.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.GradedSections

variable {X : RingedSpace.{u}}

/-- The degree-`n` homogeneous piece of the section ring associated to `L`. -/
@[stacks 01CV "graded ring, homogeneous piece"]
abbrev degree (L : X.Modules) (n : ℕ) : Type _ :=
  (TensorPower.sheaf L n).val.presheaf.obj (op ⊤)

/-- The degree-`n` homogeneous piece of the section module obtained by twisting `F` by an
invertible module sheaf `L`. -/
@[stacks 01CV "twisted graded module, homogeneous piece"]
abbrev twistedDegree
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) (n : ℤ) : Type _ :=
  (F ⊗ (L ^⊗ n)).val.presheaf.obj (op ⊤)

/-- Multiplication of global sections of two tensor powers, before evaluating at the top open. -/
@[stacks 01CV "graded ring, multiplication on compatible sections"]
noncomputable def mulSection
    (L : X.Modules) {m n : ℕ} :
    (TensorPower.sheaf L m).sections → (TensorPower.sheaf L n).sections →
      (TensorPower.sheaf L (m + n)).sections :=
  fun x y ↦ SheafOfModules.sectionsMap (TensorPower.addIso L m n).hom
    (tensorSection (X := X) (ℱ := TensorPower.sheaf L m)
      (𝒢 := TensorPower.sheaf L n) x y)

/-- Homogeneous multiplication of sections of nonnegative tensor powers. -/
@[stacks 01CV "graded ring, homogeneous multiplication"]
noncomputable def mul
    (L : X.Modules) {m n : ℕ} :
    degree L m → degree L n → degree L (m + n) :=
  fun x y ↦ sectionsEquivTop (TensorPower.sheaf L (m + n))
    (mulSection L (sectionFromTop (TensorPower.sheaf L m) x)
      (sectionFromTop (TensorPower.sheaf L n) y))

/-- Homogeneous multiplication is the pointwise pure tensor followed by the power comparison. -/
theorem mul_eq_tensorSection
    (L : X.Modules) {m n : ℕ} (x : degree L m) (y : degree L n) :
    mul L x y = (TensorPower.addIso L m n).hom.val.app (op ⊤)
      (SheafOfModules.RingedSite.tensorSection X.sheaf (op ⊤) x y) := by
  change (TensorPower.addIso L m n).hom.val.app (op ⊤)
    (SheafOfModules.RingedSite.tensorSection X.sheaf (op ⊤)
      ((sectionFromTop (TensorPower.sheaf L m) x).1 (op ⊤))
      ((sectionFromTop (TensorPower.sheaf L n) y).1 (op ⊤))) = _
  rw [sectionFromTop_eval_top, sectionFromTop_eval_top]

/-- The degree-zero unit in the graded section ring. -/
@[stacks 01CV "graded ring, homogeneous unit"]
noncomputable def one (L : X.Modules) : degree L 0 :=
  (eqToHom (TensorPower.zero L).symm).val.app (op ⊤) (unitTopValue X)

/-- A global function, viewed as a degree-zero section of the tensor-power section ring. -/
@[stacks 01CV "global functions in degree zero"]
noncomputable def scalar (L : X.Modules) (r : globalSectionsRing X) : degree L 0 :=
  r • one L

/-- The degree-zero scalar map sends zero to zero. -/
theorem scalar_zero (L : X.Modules) :
    scalar L 0 = 0 := by
  exact zero_smul _ _

/-- The degree-zero scalar map preserves addition. -/
theorem scalar_add (L : X.Modules) (r s : globalSectionsRing X) :
    scalar L (r + s) = scalar L r + scalar L s := by
  exact add_smul _ _ _

/-- Global functions map additively to the degree-zero piece of the section ring. -/
@[stacks 01CV "global functions in the degree-zero piece"]
noncomputable def scalarHom (L : X.Modules) :
    globalSectionsRing X →+ degree L 0 where
  toFun := scalar L
  map_zero' := scalar_zero L
  map_add' := scalar_add L

/-- The additive degree-zero scalar map has the expected underlying function. -/
@[simp]
theorem scalarHom_apply (L : X.Modules) (r : globalSectionsRing X) :
    scalarHom L r = scalar L r := rfl

/-- The unit global function maps to the graded unit. -/
theorem scalar_one (L : X.Modules) :
    scalar L 1 = one L := by
  exact one_smul _ _

/-- The canonical comparison used by the twisted graded action. -/
@[stacks 01CV "twisted graded module, action comparison"]
noncomputable def actionIso
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) (m : ℕ) (n : ℤ) :
    TensorPower.sheaf L m ⊗ (F ⊗ (L ^⊗ n)) ≅
      F ⊗ (L ^⊗ ((m : ℤ) + n)) :=
  (InvertiblePower.natIso L m ⊗ᵢ Iso.refl (F ⊗ (L ^⊗ n))) ≪≫
    (α_ (L ^⊗ (m : ℤ)) F (L ^⊗ n)).symm ≪≫
    ((β_ (L ^⊗ (m : ℤ)) F) ⊗ᵢ Iso.refl (L ^⊗ n)) ≪≫
    α_ F (L ^⊗ (m : ℤ)) (L ^⊗ n) ≪≫
    (Iso.refl F ⊗ᵢ InvertiblePower.addIso L (m : ℤ) n)

/-- Action of a tensor-power section on a twisted global section, before evaluating at the top
open. -/
@[stacks 01CV "twisted graded module, action on compatible sections"]
noncomputable def smulSection
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ} :
    (TensorPower.sheaf L m).sections → (F ⊗ (L ^⊗ n)).sections →
      (F ⊗ (L ^⊗ ((m : ℤ) + n))).sections :=
  fun x y ↦ SheafOfModules.sectionsMap (actionIso L F m n).hom
    (tensorSection (X := X) (ℱ := TensorPower.sheaf L m)
      (𝒢 := F ⊗ (L ^⊗ n)) x y)

/-- Homogeneous action of the section ring on the twisted section pieces. -/
@[stacks 01CV "twisted graded module, homogeneous action"]
noncomputable def smul
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ} :
    degree L m → twistedDegree L F n → twistedDegree L F ((m : ℤ) + n) :=
  fun x y ↦ sectionsEquivTop (F ⊗ (L ^⊗ ((m : ℤ) + n)))
    (smulSection L F (sectionFromTop (TensorPower.sheaf L m) x)
      (sectionFromTop (F ⊗ (L ^⊗ n)) y))

set_option maxRecDepth 2048 in
/-- The homogeneous action is the pointwise pure tensor followed by the action comparison. -/
theorem smul_eq_tensorSection
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ}
    (x : degree L m) (y : twistedDegree L F n) :
    smul L F x y = (actionIso L F m n).hom.val.app (op ⊤)
      (SheafOfModules.RingedSite.tensorSection X.sheaf (op ⊤) x y) := by
  change (actionIso L F m n).hom.val.app (op ⊤)
    (SheafOfModules.RingedSite.tensorSection X.sheaf (op ⊤)
      ((sectionFromTop (TensorPower.sheaf L m) x).1 (op ⊤))
      ((sectionFromTop (F ⊗ (L ^⊗ n)) y).1 (op ⊤))) = _
  rw [sectionFromTop_eval_top, sectionFromTop_eval_top]

/-- The nonnegative graded section ring associated to `L`. -/
@[stacks 01CV "graded ring"]
abbrev ring (L : X.Modules) : Type _ :=
  ⨁ n : ℕ, degree L n

/-- The integer-graded section module obtained by twisting `F` by the integral powers of an
invertible module sheaf `L`. -/
@[stacks 01CV "twisted graded module"]
abbrev twisted
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) : Type _ :=
  ⨁ n : ℤ, twistedDegree L F n

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Right multiplication by zero vanishes on homogeneous section-ring pieces. -/
theorem mul_zero
    (L : X.Modules) {m n : ℕ} (x : degree L m) :
    mul L x (0 : degree L n) = 0 := by
  let f := (TensorPower.addIso L m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (TensorPower.sheaf L n)).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (TensorPower.sheaf L n).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [mul_eq_tensorSection]
  change b x 0 = 0
  exact (b x).map_zero

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Left multiplication by zero vanishes on homogeneous section-ring pieces. -/
theorem zero_mul
    (L : X.Modules) {m n : ℕ} (y : degree L n) :
    mul L (0 : degree L m) y = 0 := by
  let f := (TensorPower.addIso L m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (TensorPower.sheaf L n)).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (TensorPower.sheaf L n).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [mul_eq_tensorSection]
  change b 0 y = 0
  exact congrArg (fun f => f y) b.map_zero

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Homogeneous multiplication distributes over addition in the right variable. -/
theorem mul_add
    (L : X.Modules) {m n : ℕ}
    (x : degree L m) (y z : degree L n) :
    mul L x (y + z) = mul L x y + mul L x z := by
  let f := (TensorPower.addIso L m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (TensorPower.sheaf L n)).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (TensorPower.sheaf L n).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [mul_eq_tensorSection]
  change b x (y + z) = b x y + b x z
  exact (b x).map_add y z

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Homogeneous multiplication distributes over addition in the left variable. -/
theorem add_mul
    (L : X.Modules) {m n : ℕ}
    (x y : degree L m) (z : degree L n) :
    mul L (x + y) z = mul L x z + mul L y z := by
  let f := (TensorPower.addIso L m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (TensorPower.sheaf L n)).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (TensorPower.sheaf L n).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [mul_eq_tensorSection]
  change b (x + y) z = b x z + b y z
  exact congrArg (fun f => f z) (b.map_add x y)

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Homogeneous multiplication is linear in its left argument over global functions. -/
theorem mul_smul_left
    (L : X.Modules) {m n : ℕ} (r : globalSectionsRing X)
    (x : degree L m) (y : degree L n) :
    mul L (r • x) y = r • mul L x y := by
  let f := (TensorPower.addIso L m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (TensorPower.sheaf L n)).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (TensorPower.sheaf L n).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [mul_eq_tensorSection]
  change b (r • x) y = r • b x y
  exact congrArg (fun f => f y) (b.map_smul r x)

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Homogeneous multiplication is linear in its right argument over global functions. -/
theorem mul_smul_right
    (L : X.Modules) {m n : ℕ} (r : globalSectionsRing X)
    (x : degree L m) (y : degree L n) :
    mul L x (r • y) = r • mul L x y := by
  let f := (TensorPower.addIso L m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (TensorPower.sheaf L n)).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (TensorPower.sheaf L n).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [mul_eq_tensorSection]
  change b x (r • y) = r • b x y
  exact (b x).map_smul r y

/-- The explicit homogeneous multiplication supplies the additive graded multiplication data. -/
noncomputable instance instGNonUnitalNonAssocSemiring (L : X.Modules) :
    DirectSum.GNonUnitalNonAssocSemiring (degree L) where
  mul := fun x y ↦ mul L x y
  mul_zero := mul_zero L
  zero_mul := zero_mul L
  mul_add := mul_add L
  add_mul := add_mul L

/-- The explicit degree-zero section supplies the graded unit data. -/
noncomputable instance instGOne (L : X.Modules) :
    GradedMonoid.GOne (degree L) where
  one := one L

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The morphism classified by a homogeneous product is the tensor of the classified factors,
followed by the tensor-power comparison. -/
theorem topSectionMorphism_mul (L : X.Modules) {m n : ℕ}
    (x : degree L m) (y : degree L n) :
    topSectionMorphism _ (mul L x y) =
      (unitIsoTensorUnit X).hom ≫ (λ_ (𝟙_ X.Modules)).inv ≫
        (((unitIsoTensorUnit X).inv ≫ topSectionMorphism _ x) ⊗ₘ
          ((unitIsoTensorUnit X).inv ≫ topSectionMorphism _ y)) ≫
            (TensorPower.addIso L m n).hom := by
  have h := topSectionMorphism_tensorSection (sectionFromTop _ x) (sectionFromTop _ y)
  simp only [sectionsEquivTop_apply, tensorSection_apply, sectionFromTop_eval_top] at h
  rw [mul_eq_tensorSection, topSectionMorphism_map, h]
  simp only [Category.assoc]

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Associativity of compatible homogeneous sections, with the degree transport displayed. -/
theorem mulSection_assoc (L : X.Modules) {m n k : ℕ}
    (s : (TensorPower.sheaf L m).sections)
    (t : (TensorPower.sheaf L n).sections)
    (u : (TensorPower.sheaf L k).sections) :
    SheafOfModules.sectionsMap
      (eqToHom (congrArg (TensorPower.sheaf L) (Nat.add_assoc m n k)))
      (mulSection L (mulSection L s t) u) = mulSection L s (mulSection L t u) := by
  have hl := sectionsMap_tensorSection (TensorPower.addIso L m n).hom
    (𝟙 (TensorPower.sheaf L k)) (tensorSection s t) u
  simp only [tensorHom_id, SheafOfModules.sectionsMap_id] at hl
  have hr := sectionsMap_tensorSection (𝟙 (TensorPower.sheaf L m))
    (TensorPower.addIso L n k).hom s (tensorSection t u)
  simp only [id_tensorHom, SheafOfModules.sectionsMap_id] at hr
  unfold mulSection
  rw [← hl, ← hr]
  simp only [← SheafOfModules.sectionsMap_comp, Category.assoc]
  have hc := SheafOfModules.RingedSite.TensorPower.mul_assoc X.sheaf L m n k
  change (α_ (TensorPower.sheaf L m) (TensorPower.sheaf L n)
      (TensorPower.sheaf L k)).hom ≫
      (TensorPower.sheaf L m ◁ (TensorPower.addIso L n k).hom) ≫
      (TensorPower.addIso L m (n + k)).hom =
    ((TensorPower.addIso L m n).hom ▷ TensorPower.sheaf L k) ≫
      (TensorPower.addIso L (m + n) k).hom ≫
        eqToHom (congrArg (TensorPower.sheaf L) (Nat.add_assoc m n k)) at hc
  rw [← hc]
  simp only [SheafOfModules.sectionsMap_comp, tensorSection_assoc]

private theorem graded_eq_of_map (L : X.Modules) {m n : ℕ} (h : m = n)
    (x : degree L m) (y : degree L n)
    (he : (eqToHom (congrArg (TensorPower.sheaf L) h)).val.app (op ⊤) x = y) :
    GradedMonoid.mk m x = GradedMonoid.mk n y := by
  subst n
  exact congrArg (GradedMonoid.mk m) he

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem topSectionMorphism_injective (M : X.Modules) :
    Function.Injective (topSectionMorphism M) := by
  intro x y h
  have h' := congrArg
    (fun f : SheafOfModules.unit X.ringCatSheaf ⟶ M =>
      f.val.app (op ⊤) (unitTopValue X)) h
  simpa only [unitTopValue, topSectionMorphism_apply_top, PresheafOfModules.presheaf] using h'

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The graded unit is a left identity. -/
theorem one_mul (L : X.Modules) (x : GradedMonoid (degree L)) :
    (1 : GradedMonoid (degree L)) * x = x := by
  rcases x with ⟨n, x⟩
  apply graded_eq_of_map L (Nat.zero_add n)
  change (eqToHom (congrArg (TensorPower.sheaf L) (Nat.zero_add n))).val.app (op ⊤)
    (mul L (one L) x) = x
  apply topSectionMorphism_injective
  rw [topSectionMorphism_map, topSectionMorphism_mul]
  have ho : topSectionMorphism (TensorPower.sheaf L 0) (one L) =
      𝟙 (SheafOfModules.unit X.ringCatSheaf) := by
    exact topSectionMorphism_unit_one
  rw [ho]
  have hz : (TensorPower.addIso L 0 n).hom ≫
      eqToHom (congrArg (TensorPower.sheaf L) (Nat.zero_add n)) =
      ((unitIsoTensorUnit X).hom ▷ TensorPower.sheaf L n) ≫
        (λ_ (TensorPower.sheaf L n)).hom := by
    change (((unitIsoTensorUnit X).hom ▷ TensorPower.sheaf L n) ≫
        (λ_ (TensorPower.sheaf L n)).hom ≫
          eqToHom (congrArg (TensorPower.sheaf L) (Nat.zero_add n)).symm) ≫
        eqToHom (congrArg (TensorPower.sheaf L) (Nat.zero_add n)) = _
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simp only [Category.assoc, Category.comp_id]
  rw [hz, leftUnitor_inv_comp_tensorHom_assoc]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id,
    inv_hom_whiskerRight_assoc]

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The graded unit is a right identity. -/
theorem mul_one (L : X.Modules) (x : GradedMonoid (degree L)) :
    x * (1 : GradedMonoid (degree L)) = x := by
  rcases x with ⟨n, x⟩
  apply graded_eq_of_map L (Nat.add_zero n)
  change (eqToHom (congrArg (TensorPower.sheaf L) (Nat.add_zero n))).val.app (op ⊤)
    (mul L x (one L)) = x
  apply topSectionMorphism_injective
  rw [topSectionMorphism_map, topSectionMorphism_mul]
  have ho : topSectionMorphism (TensorPower.sheaf L 0) (one L) =
      𝟙 (SheafOfModules.unit X.ringCatSheaf) := by
    exact topSectionMorphism_unit_one
  rw [ho]
  have hu := SheafOfModules.RingedSite.TensorPower.mul_one X.sheaf L n
  simp only [SheafOfModules.RingedSite.TensorPower.one, whiskerLeft_id,
    Category.id_comp] at hu
  change (ρ_ (TensorPower.sheaf L n)).hom =
    (TensorPower.sheaf L n ◁ (unitIsoTensorUnit X).inv) ≫
      (TensorPower.addIso L n 0).hom ≫
        eqToHom (congrArg (TensorPower.sheaf L) (Nat.add_zero n)) at hu
  have hz : (TensorPower.addIso L n 0).hom ≫
      eqToHom (congrArg (TensorPower.sheaf L) (Nat.add_zero n)) =
      (TensorPower.sheaf L n ◁ (unitIsoTensorUnit X).hom) ≫
        (ρ_ (TensorPower.sheaf L n)).hom := by
    rw [hu]
    simp only [whiskerLeft_hom_inv_assoc]
  simp only [Category.assoc, Category.comp_id]
  have he : λ_ (𝟙_ X.Modules) = ρ_ (𝟙_ X.Modules) := Iso.ext unitors_equal
  rw [hz, he, rightUnitor_inv_comp_tensorHom_assoc]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerLeft_inv_hom_assoc]

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Homogeneous multiplication is associative. -/
theorem mul_assoc
    (L : X.Modules) (x y z : GradedMonoid (degree L)) :
    x * y * z = x * (y * z) := by
  rcases x with ⟨m, x⟩
  rcases y with ⟨n, y⟩
  rcases z with ⟨k, z⟩
  apply graded_eq_of_map L (Nat.add_assoc m n k)
  change (eqToHom (congrArg (TensorPower.sheaf L) (Nat.add_assoc m n k))).val.app (op ⊤)
    (mul L (mul L x y) z) = mul L x (mul L y z)
  have h := congrArg (sectionsEquivTop (TensorPower.sheaf L (m + (n + k))))
    (mulSection_assoc L (sectionFromTop _ x) (sectionFromTop _ y) (sectionFromTop _ z))
  simpa only [mul, sectionsEquivTop_apply, sectionFromTop_of_section,
    SheafOfModules.sectionsMap, PresheafOfModules.sectionsMap,
    PresheafOfModules.sectionsMk] using h

/-- The homogeneous section-ring pieces form a graded monoid. -/
noncomputable instance instGMonoid (L : X.Modules) :
    GradedMonoid.GMonoid (degree L) where
  one_mul := one_mul L
  mul_one := mul_one L
  mul_assoc := mul_assoc L

/-- The natural-number cast in degree zero. -/
noncomputable def natCast (L : X.Modules) (n : ℕ) : degree L 0 :=
  n • one L

/-- The degree-zero natural-number cast sends zero to zero. -/
theorem natCast_zero (L : X.Modules) :
    natCast L 0 = 0 := by
  exact zero_nsmul _

/-- The degree-zero natural-number cast respects successors. -/
theorem natCast_succ (L : X.Modules) (n : ℕ) :
    natCast L (n + 1) = natCast L n + one L := by
  exact succ_nsmul _ _

/-- The homogeneous section-ring pieces form a graded semiring. -/
noncomputable instance instGSemiring (L : X.Modules) :
    DirectSum.GSemiring (degree L) where
  natCast := natCast L
  natCast_zero := natCast_zero L
  natCast_succ := natCast_succ L

/-- The integer cast in degree zero. -/
noncomputable def intCast (L : X.Modules) (z : ℤ) : degree L 0 :=
  z • one L

/-- The degree-zero integer cast extends the natural-number cast. -/
theorem intCast_ofNat (L : X.Modules) (n : ℕ) :
    intCast L n = natCast L n := by
  exact natCast_zsmul _ _

/-- The degree-zero integer cast has the canonical negative-successor value. -/
theorem intCast_negSucc (L : X.Modules) (n : ℕ) :
    intCast L (Int.negSucc n) = -natCast L (n + 1) := by
  exact negSucc_zsmul _ _

/-- The homogeneous section-ring pieces form a graded ring. -/
noncomputable instance instGRing (L : X.Modules) :
    DirectSum.GRing (degree L) where
  intCast := intCast L
  intCast_ofNat := intCast_ofNat L
  intCast_negSucc_ofNat := intCast_negSucc L

/-- The action of global functions commutes with homogeneous multiplication on the left. -/
theorem smul_mul_graded
    (L : X.Modules) (r : globalSectionsRing X)
    (x y : GradedMonoid (degree L)) :
    (r • x) * y = r • (x * y) := by
  rcases x with ⟨m, x⟩
  rcases y with ⟨n, y⟩
  change GradedMonoid.mk _ (mul L (r • x) y) =
    GradedMonoid.mk _ (r • mul L x y)
  rw [mul_smul_left]

/-- The action of global functions commutes with homogeneous multiplication on the right. -/
theorem mul_smul_graded
    (L : X.Modules) (r : globalSectionsRing X)
    (x y : GradedMonoid (degree L)) :
    x * (r • y) = r • (x * y) := by
  rcases x with ⟨m, x⟩
  rcases y with ⟨n, y⟩
  change GradedMonoid.mk _ (mul L x (r • y)) =
    GradedMonoid.mk _ (r • mul L x y)
  rw [mul_smul_right]

/-- Multiplication of global functions is multiplication in degree zero. -/
theorem scalar_mul (L : X.Modules) (r s : globalSectionsRing X) :
    GradedMonoid.mk 0 (scalar L (r * s)) =
      GradedMonoid.mk (0 + 0) (mul L (scalar L r) (scalar L s)) := by
  change (r * s) • (1 : GradedMonoid (degree L)) =
    (r • (1 : GradedMonoid (degree L))) * (s • (1 : GradedMonoid (degree L)))
  rw [smul_mul_graded, one_mul, ← _root_.smul_smul]

/-- Degree-zero global functions commute with every homogeneous section. -/
theorem scalar_commutes
    (L : X.Modules) (r : globalSectionsRing X) (x : GradedMonoid (degree L)) :
    GradedMonoid.mk 0 (scalar L r) * x =
      x * GradedMonoid.mk 0 (scalar L r) := by
  change (r • (1 : GradedMonoid (degree L))) * x =
    x * (r • (1 : GradedMonoid (degree L)))
  rw [smul_mul_graded, mul_smul_graded, one_mul, mul_one]

/-- The sectionwise action of a global function is multiplication by its degree-zero image. -/
theorem scalar_smul
    (L : X.Modules) (r : globalSectionsRing X) (x : GradedMonoid (degree L)) :
    r • x = GradedMonoid.mk 0 (scalar L r) * x := by
  change r • x = (r • (1 : GradedMonoid (degree L))) * x
  rw [smul_mul_graded, one_mul]

/-- The tensor-power section ring is canonically an algebra over the global functions on `X`. -/
@[stacks 01CV "graded section algebra over global functions"]
noncomputable instance instGAlgebra (L : X.Modules) :
    DirectSum.GAlgebra (globalSectionsRing X) (degree L) where
  toFun := scalarHom L
  map_one := scalar_one L
  map_mul := scalar_mul L
  commutes := scalar_commutes L
  smul_def := scalar_smul L

/-- The algebra map from global functions is inclusion through the degree-zero scalar map. -/
@[stacks 01CV "global-functions map to the graded section algebra", simp]
theorem algebraMap_apply (L : X.Modules) (r : globalSectionsRing X) :
    algebraMap (globalSectionsRing X) (ring L) r =
      DirectSum.of (degree L) 0 (scalar L r) := rfl

/-- For an invertible module sheaf, homogeneous multiplication is graded-commutative. -/
@[stacks 01CV "graded commutativity for an invertible module"]
theorem mul_comm
    (L : X.Modules) [isInvertibleObject L]
    (x y : GradedMonoid (degree L)) :
    x * y = y * x := sorry

/-- The homogeneous powers of an invertible module sheaf form a graded commutative monoid. -/
@[stacks 01CV "graded commutative monoid structure"]
noncomputable instance instGCommMonoid
    (L : X.Modules) [isInvertibleObject L] :
    GradedMonoid.GCommMonoid (degree L) where
  mul_comm := mul_comm L

/-- The homogeneous powers of an invertible module sheaf form a graded commutative semiring. -/
@[stacks 01CV "graded commutative semiring structure"]
noncomputable instance instGCommSemiring
    (L : X.Modules) [isInvertibleObject L] :
    DirectSum.GCommSemiring (degree L) where

/-- The canonical graded commutative-ring structure on the section ring. -/
@[stacks 01CV "graded ring, commutative-ring structure"]
noncomputable instance instGCommRing
    (L : X.Modules) [isInvertibleObject L] :
    DirectSum.GCommRing (degree L) where

/-- The explicit homogeneous action supplies graded scalar multiplication. -/
noncomputable instance instGSMul
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) :
    GradedMonoid.GSMul (degree L) (twistedDegree L F) where
  smul := fun x y ↦ smul L F x y

section UnitActionProof

set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open MonoidalCategory.InvertiblePower in
private theorem categoricalAddIso_add_zero_hom {C : Type*} [Category C] [MonoidalCategory C]
    (L : C) [isInvertibleObject L] (n : ℤ) :
    (addIso L n 0).hom ≫ (indexIso L (Int.add_zero n)).hom =
      (ρ_ (obj L n)).hom := by
  have ha : (evalAddIso L (𝟙_ C) n 0).hom =
      (indexIso L (Int.add_zero n)).hom := by
    simpa [indexIso, evalZeroIso, Equivalence.powZeroIso] using
      evalAddIso_add_zero_hom L (𝟙_ C) n
  simp only [addIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← ha,
    Iso.inv_hom_id, Category.comp_id]
  simp [evalTensorIso, Aux.evalTensorOfNatIso, Aux.evalTensorOfNatFunctorIso,
    Equivalence.powZeroIso]

private theorem categoricalIso_inv_indexIso_hom {X : RingedSpace} (L : X.Modules) [isInvertibleObject L]
    {a b : ℤ} (h : a = b) :
    (InvertiblePower.categoricalIso L a).inv ≫ (InvertiblePower.indexIso L h).hom =
      (MonoidalCategory.InvertiblePower.indexIso L h).hom ≫
        (InvertiblePower.categoricalIso L b).inv := by
  cases h
  simp [InvertiblePower.indexIso, MonoidalCategory.InvertiblePower.indexIso,
    MonoidalCategory.InvertiblePower.evalIndexIso, Equivalence.powObjIndexIso,
    Equivalence.powIndexIso]

private theorem integralAddIso_add_zero_hom {X : RingedSpace} (L : X.Modules) [isInvertibleObject L]
    (n : ℤ) :
    (InvertiblePower.addIso L n 0).hom ≫
        (InvertiblePower.indexIso L (Int.add_zero n)).hom =
      ((L ^⊗ n) ◁ (unitIsoTensorUnit X).hom) ≫ (ρ_ (L ^⊗ n)).hom := by
  simp only [InvertiblePower.addIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Category.assoc]
  rw [categoricalIso_inv_indexIso_hom L (Int.add_zero n)]
  rw [← Category.assoc (MonoidalCategory.InvertiblePower.addIso L n 0).hom
    (MonoidalCategory.InvertiblePower.indexIso L (Int.add_zero n)).hom
    (InvertiblePower.categoricalIso L n).inv,
    categoricalAddIso_add_zero_hom]
  change ((InvertiblePower.categoricalIso L n).hom ⊗ₘ (unitIsoTensorUnit X).hom) ≫
    (ρ_ (MonoidalCategory.InvertiblePower.obj L n)).hom ≫
      (InvertiblePower.categoricalIso L n).inv = _
  simp only [tensorHom_def', Category.assoc, rightUnitor_naturality_assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem integralAddIso_zero_add_hom {X : RingedSpace} (L : X.Modules) [isInvertibleObject L]
    (n : ℤ) :
    (InvertiblePower.addIso L 0 n).hom ≫
        (InvertiblePower.indexIso L (Int.zero_add n)).hom =
      ((unitIsoTensorUnit X).hom ▷ (L ^⊗ n)) ≫ (λ_ (L ^⊗ n)).hom := by
  rw [← InvertiblePower.addIso_braiding L 0 n]
  simp only [Iso.trans_hom, Category.assoc]
  have hi : (InvertiblePower.indexIso L (Int.add_comm n 0)).hom ≫
      (InvertiblePower.indexIso L (Int.zero_add n)).hom =
        (InvertiblePower.indexIso L (Int.add_zero n)).hom := by
    simp [InvertiblePower.indexIso, MonoidalCategory.InvertiblePower.evalIndexIso,
      Equivalence.powObjIndexIso, Equivalence.powIndexIso]
  rw [hi, integralAddIso_add_zero_hom]
  change (β_ (SheafOfModules.unit X.ringCatSheaf) (L ^⊗ n)).hom ≫
    ((L ^⊗ n) ◁ (unitIsoTensorUnit X).hom) ≫ (ρ_ (L ^⊗ n)).hom = _
  rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]

private theorem zeroAction_coherence {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (A F P : C) (e : A ≅ 𝟙_ C) :
    (α_ A F P).inv ≫ ((β_ A F).hom ▷ P) ≫ (α_ F A P).hom ≫
        (F ◁ ((e.hom ▷ P) ≫ (λ_ P).hom)) =
      (e.hom ▷ (F ⊗ P)) ≫ (λ_ (F ⊗ P)).hom := by
  simp only [whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc]
  rw [← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_left]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc]
  rw [triangle, ← comp_whiskerRight, braiding_rightUnitor]
  simp

/-- The degree-zero action comparison is the left unitor after identifying the structure
module with the tensor unit. -/
theorem actionIso_zero_hom {X : RingedSpace} (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) (n : ℤ) :
    (actionIso L F 0 n).hom ≫
        (F ◁ (InvertiblePower.indexIso L (Int.zero_add n)).hom) =
      ((unitIsoTensorUnit X).hom ▷ (F ⊗ (L ^⊗ n))) ≫
        (λ_ (F ⊗ (L ^⊗ n))).hom := by
  have hn : (InvertiblePower.natIso L 0).hom =
      𝟙 (SheafOfModules.unit X.ringCatSheaf) := rfl
  simp only [actionIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    hn, tensorHom_id, id_tensorHom, Category.assoc]
  rw [← whiskerLeft_comp]
  change (𝟙 (SheafOfModules.unit X.ringCatSheaf) ▷ (F ⊗ (L ^⊗ n))) ≫
    (α_ (SheafOfModules.unit X.ringCatSheaf) F (L ^⊗ n)).inv ≫
      ((β_ (SheafOfModules.unit X.ringCatSheaf) F).hom ▷ (L ^⊗ n)) ≫
        (α_ F (SheafOfModules.unit X.ringCatSheaf) (L ^⊗ n)).hom ≫
          F ◁ ((InvertiblePower.addIso L 0 n).hom ≫
            (InvertiblePower.indexIso L (Int.zero_add n)).hom) = _
  rw [integralAddIso_zero_add_hom L n, id_whiskerRight, Category.id_comp]
  exact zeroAction_coherence _ F (L ^⊗ n) (unitIsoTensorUnit X)

/-- The morphism classified by a twisted homogeneous action is the tensor of the classified
sections, followed by the action comparison. -/
theorem topSectionMorphism_smul {X : RingedSpace} (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ}
    (x : degree L m) (y : twistedDegree L F n) :
    topSectionMorphism _ (smul L F x y) =
      (unitIsoTensorUnit X).hom ≫ (λ_ (𝟙_ X.Modules)).inv ≫
        (((unitIsoTensorUnit X).inv ≫ topSectionMorphism _ x) ⊗ₘ
          ((unitIsoTensorUnit X).inv ≫ topSectionMorphism _ y)) ≫
            (actionIso L F m n).hom := by
  have h := topSectionMorphism_tensorSection (sectionFromTop _ x) (sectionFromTop _ y)
  simp only [sectionsEquivTop_apply, tensorSection_apply, sectionFromTop_eval_top] at h
  rw [smul_eq_tensorSection, topSectionMorphism_map, h]
  simp only [Category.assoc]

/-- The graded unit acts trivially on every twisted homogeneous element. -/
theorem one_smul
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) (x : GradedMonoid (twistedDegree L F)) :
    (1 : GradedMonoid (degree L)) • x = x := by
  rcases x with ⟨n, x⟩
  have he : (F ◁ (InvertiblePower.indexIso L (Int.zero_add n)).hom).val.app
      (Opposite.op ⊤) (smul L F (one L) x) = x := by
    apply AlgebraicGeometry.RingedSpace.topSectionMorphism_injective
    rw (config := { transparency := .default }) [topSectionMorphism_map, topSectionMorphism_smul]
    have ho : topSectionMorphism (TensorPower.sheaf L 0) (one L) =
        𝟙 (SheafOfModules.unit X.ringCatSheaf) := topSectionMorphism_unit_one
    rw [ho]
    simp only [Category.assoc, Category.comp_id]
    rw [actionIso_zero_hom, leftUnitor_inv_comp_tensorHom_assoc]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id,
      inv_hom_whiskerRight_assoc]
  have htransport {a b : ℤ} (h : a = b)
      (s : twistedDegree L F a) (t : twistedDegree L F b)
      (he : (F ◁ (InvertiblePower.indexIso L h).hom).val.app (Opposite.op ⊤) s = t) :
      GradedMonoid.mk a s = GradedMonoid.mk b t := by
    cases h
    simp only [InvertiblePower.indexIso, MonoidalCategory.InvertiblePower.evalIndexIso,
      Equivalence.powObjIndexIso, Equivalence.powIndexIso, eqToIso_refl, Iso.app_hom,
      Iso.refl_hom, NatTrans.id_app, whiskerLeft_id] at he
    change s = t at he
    exact congrArg (GradedMonoid.mk a) he
  exact htransport (Int.zero_add n) _ _ he


end UnitActionProof

/-- Homogeneous multiplication and the twisted homogeneous action are associative. -/
theorem mul_smul
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) (a b : GradedMonoid (degree L))
    (x : GradedMonoid (twistedDegree L F)) :
    (a * b) • x = a • b • x := sorry

/-- The twisted homogeneous pieces carry the canonical graded multiplicative action. -/
noncomputable instance instGMulAction
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) :
    GradedMonoid.GMulAction (degree L) (twistedDegree L F) where
  one_smul := one_smul L F
  mul_smul := mul_smul L F

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The homogeneous action distributes over addition in the module variable. -/
theorem smul_add
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ}
    (a : degree L m) (x y : twistedDegree L F n) :
    smul L F a (x + y) = smul L F a x + smul L F a y := by
  let f := (actionIso L F m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (F ⊗ (L ^⊗ n))).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (F ⊗ (L ^⊗ n)).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [smul_eq_tensorSection]
  change b a (x + y) = b a x + b a y
  exact (b a).map_add x y

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Every homogeneous section acts trivially on zero. -/
theorem smul_zero
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ} (a : degree L m) :
    smul L F a (0 : twistedDegree L F n) = 0 := by
  let f := (actionIso L F m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (F ⊗ (L ^⊗ n))).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (F ⊗ (L ^⊗ n)).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [smul_eq_tensorSection]
  change b a 0 = 0
  exact (b a).map_zero

/-- The twisted homogeneous action is additive in the module variable. -/
noncomputable instance instGdistribMulAction
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) :
    DirectSum.GdistribMulAction (degree L) (twistedDegree L F) where
  smul_add := smul_add L F
  smul_zero := smul_zero L F

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The homogeneous action distributes over addition in the scalar variable. -/
theorem add_smul
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ}
    (a b : degree L m) (x : twistedDegree L F n) :
    smul L F (a + b) x = smul L F a x + smul L F b x := by
  let f := (actionIso L F m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (F ⊗ (L ^⊗ n))).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (F ⊗ (L ^⊗ n)).val)).app (op ⊤)
  let B := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [smul_eq_tensorSection]
  change B (a + b) x = B a x + B b x
  exact congrArg (fun f => f x) (B.map_add a b)

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The zero homogeneous scalar acts trivially. -/
theorem zero_smul
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ} (x : twistedDegree L F n) :
    smul L F (0 : degree L m) x = 0 := by
  let f := (actionIso L F m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (F ⊗ (L ^⊗ n))).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (F ⊗ (L ^⊗ n)).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [smul_eq_tensorSection]
  change b 0 x = 0
  exact congrArg (fun f => f x) b.map_zero

/-- The canonical graded-module structure on the twisted section pieces. -/
@[stacks 01CV "twisted graded module, module structure"]
noncomputable instance instGmodule
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) :
    DirectSum.Gmodule (degree L) (twistedDegree L F) where
  add_smul := add_smul L F
  zero_smul := zero_smul L F

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The twisted homogeneous action is linear in its left argument over global functions. -/
theorem smul_smul_left
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ} (r : globalSectionsRing X)
    (a : degree L m) (x : twistedDegree L F n) :
    smul L F (r • a) x = r • smul L F a x := by
  let f := (actionIso L F m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (F ⊗ (L ^⊗ n))).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (F ⊗ (L ^⊗ n)).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [smul_eq_tensorSection]
  change b (r • a) x = r • b a x
  exact congrArg (fun f => f x) (b.map_smul r a)

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The twisted homogeneous action is linear in its right argument over global functions. -/
theorem smul_smul_right
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ} (r : globalSectionsRing X)
    (a : degree L m) (x : twistedDegree L F n) :
    smul L F a (r • x) = r • smul L F a x := by
  let f := (actionIso L F m n).hom.val.app (op ⊤)
  let g := (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso
    X.sheaf (TensorPower.sheaf L m) (F ⊗ (L ^⊗ n))).inv.val.app (op ⊤)
  let h := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
    (PresheafOfModules.Monoidal.tensorObj (TensorPower.sheaf L m).val (F ⊗ (L ^⊗ n)).val)).app (op ⊤)
  let b := (TensorProduct.mk (X.sheaf.obj.obj (op ⊤)) _ _).compr₂
    (((ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) f).comp
      (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) g)).comp
        (ModuleCat.Hom.hom (R := ↑(X.sheaf.obj.obj (op ⊤))) h))
  simp only [smul_eq_tensorSection]
  change b a (r • x) = r • b a x
  exact (b a).map_smul r x

/-- The global-function action and the graded section-ring action on twisted sections form the
canonical scalar tower. -/
@[stacks 01CV "global functions acting through the graded section algebra"]
instance instIsScalarTowerTwisted (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) :
    IsScalarTower (globalSectionsRing X) (ring L) (twisted L F) where
  smul_assoc r a x := by
    induction a using DirectSum.induction_on with
    | zero => simp only [_root_.smul_zero, _root_.zero_smul]
    | add a b ha hb =>
        simp only [_root_.smul_add, _root_.add_smul, ha, hb]
    | of m a =>
        induction x using DirectSum.induction_on with
        | zero => simp only [_root_.smul_zero]
        | add x y hx hy => simp only [_root_.smul_add, hx, hy]
        | of n x =>
            rw [← DirectSum.of_smul, DirectSum.Gmodule.of_smul_of,
              DirectSum.Gmodule.of_smul_of, ← DirectSum.of_smul]
            exact congrArg (DirectSum.of (twistedDegree L F) (m +ᵥ n))
              (smul_smul_left L F r a x)

/-- Global functions commute with the graded section-ring action on twisted sections. -/
@[stacks 01CV "commuting global and graded scalar actions"]
instance instSMulCommClassTwisted (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) :
    SMulCommClass (globalSectionsRing X) (ring L) (twisted L F) where
  smul_comm r a x := by
    induction a using DirectSum.induction_on with
    | zero => simp only [_root_.smul_zero, _root_.zero_smul]
    | add a b ha hb =>
        simp only [_root_.smul_add, _root_.add_smul, ha, hb]
    | of m a =>
        induction x using DirectSum.induction_on with
        | zero => simp only [_root_.smul_zero]
        | add x y hx hy => simp only [_root_.smul_add, hx, hy]
        | of n x =>
            rw [DirectSum.Gmodule.of_smul_of, ← DirectSum.of_smul,
              ← DirectSum.of_smul, DirectSum.Gmodule.of_smul_of]
            exact congrArg (DirectSum.of (twistedDegree L F) (m +ᵥ n))
              (smul_smul_right L F r a x).symm

/-- Pure homogeneous summands multiply through the explicit twisted action. -/
@[simp]
theorem of_smul_of
    (L : X.Modules) [isInvertibleObject L]
    (F : X.Modules) {m : ℕ} {n : ℤ}
    (x : degree L m) (y : twistedDegree L F n) :
    DirectSum.of (degree L) m x • DirectSum.of (twistedDegree L F) n y =
      DirectSum.of (twistedDegree L F) ((m : ℤ) + n) (smul L F x y) := by
  exact DirectSum.Gmodule.of_smul_of (degree L) (twistedDegree L F) x y

end AlgebraicGeometry.RingedSpace.GradedSections

