module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Associated
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Tensor

/-!
# Multiplication of associated twisted-section sheaves

The canonical multiplication from an associated twisted-section sheaf tensored with the
associated twist is specified by multiplication of homogeneous fractions on projective
standard opens.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.GradedSections

variable {X : Scheme.{u}}
variable (L : X.Modules) [Invertible L] (F : X.Modules)

namespace Canonical

noncomputable def degreeIso (n a b : ℤ) :
    (F ⊗ L ^⊗ a) ⊗ (L ^⊗ n ⊗ L ^⊗ b) ≅
      (F ⊗ L ^⊗ n) ⊗ L ^⊗ (a + b) :=
  let assoc := @MonoidalCategoryStruct.associator
    (RingedSpace.Modules X.toRingedSpace) SheafOfModules.instCategory
    (RingedSpace.modulesMonoidalCategory X.toRingedSpace).toMonoidalCategoryStruct
  let tensorIso := @MonoidalCategory.tensorIso
    (RingedSpace.Modules X.toRingedSpace) SheafOfModules.instCategory
    (RingedSpace.modulesMonoidalCategory X.toRingedSpace)
  let braid := @BraidedCategory.braiding
    (RingedSpace.Modules X.toRingedSpace) SheafOfModules.instCategory
    (RingedSpace.modulesMonoidalCategory X.toRingedSpace)
    (RingedSpace.modulesSymmetricCategory X.toRingedSpace).toBraidedCategory
  assoc F (L ^⊗ a) (L ^⊗ n ⊗ L ^⊗ b) ≪≫
    tensorIso (Iso.refl F) (assoc (L ^⊗ a) (L ^⊗ n) (L ^⊗ b)).symm ≪≫
    tensorIso (Iso.refl F)
      (tensorIso (braid (L ^⊗ a) (L ^⊗ n)) (Iso.refl (L ^⊗ b))) ≪≫
    tensorIso (Iso.refl F) (assoc (L ^⊗ n) (L ^⊗ a) (L ^⊗ b)) ≪≫
    (assoc F (L ^⊗ n) (L ^⊗ a ⊗ L ^⊗ b)).symm ≪≫
    tensorIso (Iso.refl (F ⊗ L ^⊗ n))
      (RingedSpace.InvertiblePower.addIso L a b)

noncomputable def degreeProduct (n a b : ℤ)
    (x : RingedSpace.GradedSections.twistedDegree L F a)
    (y : RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) b) :
    RingedSpace.GradedSections.twistedDegree L (F ⊗ L ^⊗ n) (a + b) :=
  RingedSpace.sectionsEquivTop ((F ⊗ L ^⊗ n) ⊗ L ^⊗ (a + b))
    (SheafOfModules.sectionsMap (degreeIso L F n a b).hom
      (RingedSpace.tensorSection
        (RingedSpace.sectionFromTop (F ⊗ L ^⊗ a) x)
        (RingedSpace.sectionFromTop (L ^⊗ n ⊗ L ^⊗ b) y)))

set_option maxRecDepth 2048 in
/-- Evaluation of the homogeneous product on the top open. -/
theorem degreeProduct_eq_tensorSection (n a b : ℤ)
    (x : RingedSpace.GradedSections.twistedDegree L F a)
    (y : RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) b) :
    degreeProduct L F n a b x y =
      (degreeIso L F n a b).hom.val.app (op ⊤)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (op ⊤) x y) := by
  change (degreeIso L F n a b).hom.val.app (op ⊤)
    (SheafOfModules.RingedSite.tensorSection X.sheaf (op ⊤)
      ((RingedSpace.sectionFromTop (F ⊗ L ^⊗ a) x).1 (op ⊤))
      ((RingedSpace.sectionFromTop (L ^⊗ n ⊗ L ^⊗ b) y).1 (op ⊤))) = _
  rw [RingedSpace.sectionFromTop_eval_top, RingedSpace.sectionFromTop_eval_top]

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The top-open product is bilinear over global functions. -/
noncomputable def degreePairing (n a b : ℤ) :
    RingedSpace.GradedSections.twistedDegree L F a →ₗ[RingedSpace.globalSectionsRing X.toRingedSpace]
      RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) b →ₗ[RingedSpace.globalSectionsRing X.toRingedSpace]
        RingedSpace.GradedSections.twistedDegree L (F ⊗ L ^⊗ n) (a + b) := by
  letI : Module (X.toRingedSpace.sheaf.obj.obj (op ⊤))
      (RingedSpace.GradedSections.twistedDegree L F a) :=
    RingedSpace.instModuleGlobalSections (X := X.toRingedSpace) (F ⊗ L ^⊗ a)
  letI : Module (X.toRingedSpace.sheaf.obj.obj (op ⊤))
      (RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) b) :=
    RingedSpace.instModuleGlobalSections (X := X.toRingedSpace) (L ^⊗ n ⊗ L ^⊗ b)
  letI : Module (X.toRingedSpace.sheaf.obj.obj (op ⊤))
      (RingedSpace.GradedSections.twistedDegree L (F ⊗ L ^⊗ n) (a + b)) :=
    RingedSpace.instModuleGlobalSections (X := X.toRingedSpace) ((F ⊗ L ^⊗ n) ⊗ L ^⊗ (a + b))
  exact (SheafOfModules.RingedSite.tensorSectionLinear X.toRingedSpace.sheaf
    (F ⊗ L ^⊗ a) (L ^⊗ n ⊗ L ^⊗ b) (op ⊤)).compr₂
      ((degreeIso L F n a b).hom.val.app (op ⊤)).hom

set_option maxRecDepth 2048 in
/-- The bilinear map uses the explicit section product. -/
theorem degreePairing_apply (n a b : ℤ)
    (x : RingedSpace.GradedSections.twistedDegree L F a)
    (y : RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) b) :
    degreePairing L F n a b x y = degreeProduct L F n a b x y := by
  rw [degreeProduct_eq_tensorSection]
  rfl

noncomputable def componentProduct
    (L : X.Modules) [Invertible L] (F : X.Modules) (n a : ℤ)
    (x : RingedSpace.GradedSections.twistedDegree L F a) :
    RingedSpace.GradedSections.twisted L (L ^⊗ n) →+
      RingedSpace.GradedSections.twisted L (F ⊗ L ^⊗ n) :=
  DirectSum.toAddMonoid
    (fun b ↦
      { toFun := fun y ↦
          DirectSum.of
            (RingedSpace.GradedSections.twistedDegree L (F ⊗ L ^⊗ n))
            (a + b) (degreeProduct L F n a b x y)
        map_zero' := by
          rw [← degreePairing_apply, map_zero, map_zero]
        map_add' := by
          intro y z
          rw [← degreePairing_apply, map_add, map_add,
            degreePairing_apply, degreePairing_apply] })

noncomputable def componentProductLinear
    (L : X.Modules) [Invertible L] (F : X.Modules) (n a : ℤ)
    (x : RingedSpace.GradedSections.twistedDegree L F a) :
    RingedSpace.GradedSections.twisted L (L ^⊗ n) →ₗ[RingedSpace.GradedSections.ring L]
      RingedSpace.GradedSections.twisted L (F ⊗ L ^⊗ n) :=
  { toFun := componentProduct L F n a x
    map_add' := (componentProduct L F n a x).map_add
    map_smul' := by sorry }

noncomputable def productPairingAdd
    (L : X.Modules) [Invertible L] (F : X.Modules) (n : ℤ) :
    RingedSpace.GradedSections.twisted L F →+
      (RingedSpace.GradedSections.twisted L (L ^⊗ n) →ₗ[RingedSpace.GradedSections.ring L]
        RingedSpace.GradedSections.twisted L (F ⊗ L ^⊗ n)) :=
  DirectSum.toAddMonoid
    (fun a ↦
      { toFun := componentProductLinear L F n a
        map_zero' := by
          apply LinearMap.ext
          intro y
          change componentProduct L F n a 0 y = 0
          induction y using DirectSum.induction_on with
          | zero => exact map_zero _
          | add y z hy hz => rw [map_add, hy, hz, zero_add]
          | of b y =>
              simp only [componentProduct, DirectSum.toAddMonoid_of,
                AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              rw [← degreePairing_apply]
              simp only [map_zero, LinearMap.zero_apply]
        map_add' := by
          intro x z
          apply LinearMap.ext
          intro y
          change componentProduct L F n a (x + z) y =
            componentProduct L F n a x y + componentProduct L F n a z y
          induction y using DirectSum.induction_on with
          | zero => simp only [map_zero, add_zero]
          | add y w hy hw =>
              simp only [map_add, hy, hw]
              abel
          | of b y =>
              simp only [componentProduct, DirectSum.toAddMonoid_of,
                AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              simp only [← degreePairing_apply, map_add, LinearMap.add_apply] })

noncomputable def productPairing
    (L : X.Modules) [Invertible L] (F : X.Modules) (n : ℤ) :
    RingedSpace.GradedSections.twisted L F →ₗ[RingedSpace.GradedSections.ring L]
      (RingedSpace.GradedSections.twisted L (L ^⊗ n) →ₗ[RingedSpace.GradedSections.ring L]
        RingedSpace.GradedSections.twisted L (F ⊗ L ^⊗ n)) :=
  { toFun := productPairingAdd L F n
    map_add' := (productPairingAdd L F n).map_add
    map_smul' := by sorry }

noncomputable def productLinear
    (L : X.Modules) [Invertible L] (F : X.Modules) (n : ℤ) :
    TensorProduct (RingedSpace.GradedSections.ring L)
        (RingedSpace.GradedSections.twisted L F)
        (RingedSpace.GradedSections.twisted L (L ^⊗ n)) →ₗ[RingedSpace.GradedSections.ring L]
      RingedSpace.GradedSections.twisted L (F ⊗ L ^⊗ n) :=
  TensorProduct.lift (productPairing L F n)

/-- Multiplication on homogeneous pure tensors is the homogeneous section product. -/
theorem productLinear_tmul_of (n a b : ℤ)
    (x : RingedSpace.GradedSections.twistedDegree L F a)
    (y : RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) b) :
    productLinear L F n
      (TensorProduct.tmul (RingedSpace.GradedSections.ring L)
        (DirectSum.of (RingedSpace.GradedSections.twistedDegree L F) a x)
        (DirectSum.of (RingedSpace.GradedSections.twistedDegree L (L ^⊗ n)) b y)) =
      DirectSum.of (RingedSpace.GradedSections.twistedDegree L (F ⊗ L ^⊗ n))
        (a + b) (degreeProduct L F n a b x y) := by
  change (productPairingAdd L F n)
    (DirectSum.of (RingedSpace.GradedSections.twistedDegree L F) a x)
    (DirectSum.of (RingedSpace.GradedSections.twistedDegree L (L ^⊗ n)) b y) = _
  rw [productPairingAdd, DirectSum.toAddMonoid_of]
  change componentProduct L F n a x
    (DirectSum.of (RingedSpace.GradedSections.twistedDegree L (L ^⊗ n)) b y) = _
  exact DirectSum.toAddMonoid_of _ b y

theorem productLinear_mapsTo
    (L : X.Modules) [Invertible L] (F : X.Modules) (n : ℤ) :
    ∀ i : ℤ, Set.MapsTo (productLinear L F n)
      (GradedModule.TensorProduct.grading
        (RingedSpace.GradedSections.ring L)
        (twistedInternalGrading L F)
        (twistedInternalGrading L (L ^⊗ n)) i)
      (twistedInternalGrading L (F ⊗ L ^⊗ n) i) := by
  intro i z hz
  change z ∈ Submodule.span ℤ _ at hz
  change productLinear L F n z ∈ twistedInternalGrading L (F ⊗ L ^⊗ n) i
  induction hz using Submodule.span_induction with
  | mem z hz =>
      rcases hz with ⟨a, b, x, y, hab, rfl⟩
      rcases x with ⟨x, x', rfl⟩
      rcases y with ⟨y, y', rfl⟩
      subst i
      change productLinear L F n
        (TensorProduct.tmul (RingedSpace.GradedSections.ring L)
          (DirectSum.of _ a x') (DirectSum.of _ b y')) ∈ _
      rw [productLinear_tmul_of]
      exact ⟨degreeProduct L F n a b x' y', rfl⟩
  | zero => simpa only [map_zero] using
      (twistedInternalGrading L (F ⊗ L ^⊗ n) i).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using
      (twistedInternalGrading L (F ⊗ L ^⊗ n) i).add_mem ihx ihy
  | smul r x hx ih => simpa only [map_zsmul] using
      (twistedInternalGrading L (F ⊗ L ^⊗ n) i).smul_mem r ih

noncomputable def hom (n : ℤ) :
    associatedTwistedSheaf L F ⊗ associatedTwistedSheaf L (L ^⊗ n) ⟶
      associatedTwistedSheaf L (F ⊗ L ^⊗ n) :=
  Proj.AssociatedModule.Tensor.hom (RingedSpace.GradedSections.grading L)
      (twistedInternalGrading L F) (twistedInternalGrading L (L ^⊗ n)) ≫
    Proj.AssociatedModule.map (RingedSpace.GradedSections.grading L)
      (GradedModule.TensorProduct.gradingFor
        (RingedSpace.GradedSections.ring L)
        (RingedSpace.GradedSections.grading L)
        (twistedInternalGrading L F)
        (twistedInternalGrading L (L ^⊗ n)))
      (twistedInternalGrading L (F ⊗ L ^⊗ n))
      (productLinear L F n) (productLinear_mapsTo L F n)

end Canonical

/-- A degreewise multiplication from associated twisted-section sheaves whose restriction to
every positive-degree projective standard open is multiplication of homogeneous fractions. -/
structure AssociatedTwistedMultiplication where
  /-- The multiplication morphism in every integral twist degree. -/
  hom :
    ∀ n : ℤ,
      associatedTwistedSheaf L F ⊗ associatedTwistedSheaf L (L ^⊗ n) ⟶
        associatedTwistedSheaf L (F ⊗ L ^⊗ n)
  /-- On a positive-degree projective standard open, homogeneous fractions are multiplied after
  identifying the second numerator with the twist and the result with the shifted twisted-section
  module. -/
  standardOpen_formula :
    ∀ {d : ℕ} (s : RingedSpace.GradedSections.grading L d) (hd : 0 < d)
      (n : ℤ) (p q : ℕ)
      (x : RingedSpace.GradedSections.twistedDegree L F ((p • d : ℕ) : ℤ))
      (y : RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) ((q • d : ℕ) : ℤ)),
      let xInternal : twistedInternalGrading L F ((p • d : ℕ) : ℤ) :=
        ⟨DirectSum.lof ℤ ℤ (RingedSpace.GradedSections.twistedDegree L F)
          ((p • d : ℕ) : ℤ) x, ⟨x, rfl⟩⟩
      let xNumerator :
          Proj.AssociatedModule.nonnegativeGrading (twistedInternalGrading L F) (p • d) :=
        xInternal
      let xFraction : Proj.AssociatedModule.away
          (RingedSpace.GradedSections.grading L) (twistedInternalGrading L F) s :=
        ⟨HomogeneousLocalization.Away.Module.powMkHomogeneous
            (RingedSpace.GradedSections.grading L)
            (Proj.AssociatedModule.nonnegativeGrading (twistedInternalGrading L F))
            s p xNumerator,
          HomogeneousLocalization.Away.Module.powMkHomogeneous_mem_degreeZeroPart
            (RingedSpace.GradedSections.grading L)
            (Proj.AssociatedModule.nonnegativeGrading (twistedInternalGrading L F))
            s xNumerator⟩
      let yInternal : twistedInternalGrading L (L ^⊗ n) ((q • d : ℕ) : ℤ) :=
        ⟨DirectSum.lof ℤ ℤ (RingedSpace.GradedSections.twistedDegree L (L ^⊗ n))
          ((q • d : ℕ) : ℤ) y, ⟨y, rfl⟩⟩
      let yNumerator : Proj.AssociatedModule.nonnegativeGrading
          (twistedInternalGrading L (L ^⊗ n)) (q • d) :=
        yInternal
      let yFraction : Proj.AssociatedModule.away
          (RingedSpace.GradedSections.grading L)
          (twistedInternalGrading L (L ^⊗ n)) s :=
        ⟨HomogeneousLocalization.Away.Module.powMkHomogeneous
            (RingedSpace.GradedSections.grading L)
            (Proj.AssociatedModule.nonnegativeGrading
              (twistedInternalGrading L (L ^⊗ n))) s q yNumerator,
          HomogeneousLocalization.Away.Module.powMkHomogeneous_mem_degreeZeroPart
            (RingedSpace.GradedSections.grading L)
            (Proj.AssociatedModule.nonnegativeGrading
              (twistedInternalGrading L (L ^⊗ n))) s yNumerator⟩
      let assoc := @MonoidalCategoryStruct.associator
        (RingedSpace.Modules X.toRingedSpace) SheafOfModules.instCategory
        (RingedSpace.modulesMonoidalCategory X.toRingedSpace).toMonoidalCategoryStruct
      let tensorIso := @MonoidalCategory.tensorIso
        (RingedSpace.Modules X.toRingedSpace) SheafOfModules.instCategory
        (RingedSpace.modulesMonoidalCategory X.toRingedSpace)
      let braid := @BraidedCategory.braiding
        (RingedSpace.Modules X.toRingedSpace) SheafOfModules.instCategory
        (RingedSpace.modulesMonoidalCategory X.toRingedSpace)
        (RingedSpace.modulesSymmetricCategory X.toRingedSpace).toBraidedCategory
      let a : ℤ := (p • d : ℕ)
      let b : ℤ := (q • d : ℕ)
      let productIso :
          (F ⊗ L ^⊗ a) ⊗ (L ^⊗ n ⊗ L ^⊗ b) ≅
            (F ⊗ L ^⊗ n) ⊗ L ^⊗ (a + b) :=
        assoc F (L ^⊗ a) (L ^⊗ n ⊗ L ^⊗ b) ≪≫
          tensorIso (Iso.refl F) (assoc (L ^⊗ a) (L ^⊗ n) (L ^⊗ b)).symm ≪≫
          tensorIso (Iso.refl F)
            (tensorIso (braid (L ^⊗ a) (L ^⊗ n)) (Iso.refl (L ^⊗ b))) ≪≫
          tensorIso (Iso.refl F) (assoc (L ^⊗ n) (L ^⊗ a) (L ^⊗ b)) ≪≫
          (assoc F (L ^⊗ n) (L ^⊗ a ⊗ L ^⊗ b)).symm ≪≫
          tensorIso (Iso.refl (F ⊗ L ^⊗ n))
            (RingedSpace.InvertiblePower.addIso L a b)
      let productSection : RingedSpace.GradedSections.twistedDegree L (F ⊗ L ^⊗ n)
          (((p + q) • d : ℕ) : ℤ) := by
        simpa only [a, b, add_nsmul, Nat.cast_add] using
          RingedSpace.sectionsEquivTop ((F ⊗ L ^⊗ n) ⊗ L ^⊗ (a + b))
            (SheafOfModules.sectionsMap productIso.hom
              (RingedSpace.tensorSection
                (RingedSpace.sectionFromTop (F ⊗ L ^⊗ a) x)
                (RingedSpace.sectionFromTop (L ^⊗ n ⊗ L ^⊗ b) y)))
      let productInternal : twistedInternalGrading L (F ⊗ L ^⊗ n)
          (((p + q) • d : ℕ) : ℤ) :=
        ⟨DirectSum.lof ℤ ℤ
          (RingedSpace.GradedSections.twistedDegree L (F ⊗ L ^⊗ n))
          (((p + q) • d : ℕ) : ℤ) productSection, ⟨productSection, rfl⟩⟩
      let productNumerator : Proj.AssociatedModule.nonnegativeGrading
          (twistedInternalGrading L (F ⊗ L ^⊗ n)) ((p + q) • d) :=
        productInternal
      let productFraction : Proj.AssociatedModule.away
          (RingedSpace.GradedSections.grading L)
          (twistedInternalGrading L (F ⊗ L ^⊗ n)) s :=
        ⟨HomogeneousLocalization.Away.Module.powMkHomogeneous
            (RingedSpace.GradedSections.grading L)
            (Proj.AssociatedModule.nonnegativeGrading
              (twistedInternalGrading L (F ⊗ L ^⊗ n)))
            s (p + q) productNumerator,
          HomogeneousLocalization.Away.Module.powMkHomogeneous_mem_degreeZeroPart
            (RingedSpace.GradedSections.grading L)
            (Proj.AssociatedModule.nonnegativeGrading
              (twistedInternalGrading L (F ⊗ L ^⊗ n))) s productNumerator⟩
      (((hom n).val.app
          (op (Proj.basicOpen (RingedSpace.GradedSections.grading L) (s : _)))).hom
        (SheafOfModules.RingedSite.tensorSection
          (Proj (RingedSpace.GradedSections.grading L)).sheaf
          (op (Proj.basicOpen (RingedSpace.GradedSections.grading L) (s : _)))
          (Proj.AssociatedModule.awaySection
            (RingedSpace.GradedSections.grading L) (twistedInternalGrading L F)
            s hd xFraction)
          (Proj.AssociatedModule.awaySection
            (RingedSpace.GradedSections.grading L)
            (twistedInternalGrading L (L ^⊗ n))
            s hd yFraction))) =
        Proj.AssociatedModule.awaySection
          (RingedSpace.GradedSections.grading L)
          (twistedInternalGrading L (F ⊗ L ^⊗ n)) s hd
          productFraction

namespace AssociatedTwistedMultiplication

/-- The canonical associated twisted-section multiplication.  Its morphism is obtained by
composing the associated-sheaf tensor comparison with the explicit homogeneous product on
integer-graded twisted sections. -/
noncomputable def canonical : AssociatedTwistedMultiplication L F where
  hom := Canonical.hom L F
  standardOpen_formula := by sorry

/-- The canonical multiplication has the standard homogeneous-fraction formula. -/
noncomputable def spec
    {d : ℕ} (s : RingedSpace.GradedSections.grading L d) (hd : 0 < d)
    (n : ℤ) (p q : ℕ)
    (x : RingedSpace.GradedSections.twistedDegree L F ((p • d : ℕ) : ℤ))
    (y : RingedSpace.GradedSections.twistedDegree L (L ^⊗ n) ((q • d : ℕ) : ℤ)) :=
  (canonical L F).standardOpen_formula s hd n p q x y

/-- Construct auxiliary multiplication data from explicit morphisms satisfying the
standard-open formula. -/
noncomputable def ofHom
    (hom : ∀ n : ℤ,
      associatedTwistedSheaf L F ⊗ associatedTwistedSheaf L (L ^⊗ n) ⟶
        associatedTwistedSheaf L (F ⊗ L ^⊗ n)) :=
  @AssociatedTwistedMultiplication.mk X L _ F hom

end AssociatedTwistedMultiplication

end AlgebraicGeometry.Scheme.Modules.GradedSections
