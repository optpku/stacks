module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower.Canonical
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Exact
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus
public import ReasLib.LinearAlgebra.ExteriorPower.LeftTensor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The degree-one divided-power de Rham differential

The ordinary relative differential descends through the divided-power relation quotient
with values in its second exterior-power sheaf. The resulting differential is linear over
the inverse-image base structure sheaf and satisfies the relative Leibniz rule.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

universe u

noncomputable section

namespace DividedPowerScheme.RelativeDifferentials

variable (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)

/-- The second exterior-power sheaf of canonical divided-power relative differentials. -/
abbrev twoForms : T.scheme.Modules :=
  ExteriorPower.sheaf T.scheme.sheaf (canonical T S f).module 2

/-- The canonical comparison from exterior powers of sections to sections of exterior powers. -/
def exteriorComparison (U : (Opens T.scheme)ᵒᵖ) :
    (PresheafOfModules.ExteriorPower.sectionObj T.scheme.sheaf.obj
      (canonical T S f).module.val U).exteriorPower 2 ⟶
      (twoForms T S f).val.obj U :=
  (moduleSheafificationUnitToVal T.scheme.sheaf
    (ExteriorPower.presheaf T.scheme.sheaf (canonical T S f).module 2)).app U

set_option maxHeartbeats 800000 in
/-- The wedge of two differential sections, valued in the exterior-power sheaf. -/
def wedgeApp (U : (Opens T.scheme)ᵒᵖ) :
    (canonical T S f).module.val.obj U →ₗ[T.scheme.presheaf.obj U]
      (canonical T S f).module.val.obj U →ₗ[T.scheme.presheaf.obj U]
        (twoForms T S f).val.obj U := by
  refine {
    toFun ω := (exteriorComparison T S f U).hom.comp (exteriorPower.leftWedgeOne ω)
    map_add' := ?_
    map_smul' := ?_ }
  · intro ω η
    ext ξ
    let g := (exteriorComparison T S f U).hom.comp
      (exteriorPower.leftTensorMap 1 LinearMap.id)
    let ξ' := (exteriorPower.oneEquiv (T.scheme.sheaf.obj.obj U)
      ((canonical T S f).module.val.obj U)).symm ξ
    change g (TensorProduct.tmul (T.scheme.sheaf.obj.obj U) (ω + η) ξ') =
      g (TensorProduct.tmul (T.scheme.sheaf.obj.obj U) ω ξ') +
        g (TensorProduct.tmul (T.scheme.sheaf.obj.obj U) η ξ')
    exact (congrArg g (TensorProduct.add_tmul ω η ξ')).trans (g.map_add _ _)
  · intro a ω
    ext ξ
    let g := (exteriorComparison T S f U).hom.comp
      (exteriorPower.leftTensorMap 1 LinearMap.id)
    let ξ' := (exteriorPower.oneEquiv (T.scheme.sheaf.obj.obj U)
      ((canonical T S f).module.val.obj U)).symm ξ
    let a' : T.scheme.sheaf.obj.obj U := a
    change g (TensorProduct.tmul (T.scheme.sheaf.obj.obj U) (a' • ω) ξ') =
      a' • g (TensorProduct.tmul (T.scheme.sheaf.obj.obj U) ω ξ')
    exact (congrArg g (TensorProduct.smul_tmul' a' ω ξ').symm).trans (g.map_smul a' _)

private theorem leftWedgeOne_formula {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (x y : M) :
    exteriorPower.leftWedgeOne (R := R) x y =
      exteriorPower.ιMulti R 2 (Fin.cases x fun _ ↦ y) := by
  simp [exteriorPower.leftWedgeOne, exteriorPower.leftWedge,
    exteriorPower.leftTensorMap, exteriorPower.oneEquiv, LinearMap.comp_apply]
  congr 1

/-- The wedge of a differential section with itself vanishes. -/
theorem wedgeApp_alternating (U : (Opens T.scheme)ᵒᵖ)
    (ω : (canonical T S f).module.val.obj U) : wedgeApp T S f U ω ω = 0 := by
  change (exteriorComparison T S f U).hom (exteriorPower.leftWedgeOne ω ω) = 0
  rw [leftWedgeOne_formula]
  have h : exteriorPower.ιMulti (T.scheme.sheaf.obj.obj U) 2
      (Fin.cases ω fun _ ↦ ω) = 0 :=
    (exteriorPower.ιMulti (T.scheme.sheaf.obj.obj U) 2).map_eq_zero_of_eq
      _ (i := 0) (j := 1) rfl (by decide)
  exact (congrArg (exteriorComparison T S f U).hom h).trans (map_zero _)

/-- Restriction to the inverse-image base structure sheaf. -/
abbrev coefficientRestriction :=
  restrictionAlong.{u, u, u, u} (RingedSpace.DeRham.structureMap f.toShHom)

private theorem inverseToExterior_D (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (b : B) :
    (LinearEquiv.ofBijective (KaehlerDifferential.DeRham.toExterior A B 1).hom
      (KaehlerDifferential.DeRham.toExterior_bijective A B 1)).symm
        (KaehlerDifferential.D A B b) =
      KaehlerDifferential.DeRham.basic A B 1 1 (fun _ ↦ b) := by
  apply (LinearEquiv.ofBijective (KaehlerDifferential.DeRham.toExterior A B 1).hom
    (KaehlerDifferential.DeRham.toExterior_bijective A B 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change KaehlerDifferential.D A B b =
    KaehlerDifferential.DeRham.toExterior A B 1
      (KaehlerDifferential.DeRham.basic A B 1 1 (fun _ ↦ b))
  rw [KaehlerDifferential.DeRham.toExterior_basic]
  simp [DifferentialOperator.DeRham.basicForm, DifferentialOperator.DeRham.exactForm]

private theorem form_hom_ext_basic (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (p : ℕ) {M : ModuleCat.{u} B}
    {F G : KaehlerDifferential.DeRham.form A B p ⟶ M}
    (h : ∀ c bs, F (KaehlerDifferential.DeRham.basic A B p c bs) =
      G (KaehlerDifferential.DeRham.basic A B p c bs)) : F = G := by
  have hf : F.hom.comp (KaehlerDifferential.DeRham.relations A B p).mkQ =
      G.hom.comp (KaehlerDifferential.DeRham.relations A B p).mkQ := by
    apply Finsupp.lhom_ext
    intro t c
    have hc : Finsupp.single t c = c • Finsupp.single t 1 := by simp
    simp only [LinearMap.comp_apply, hc, map_smul]
    exact congrArg (fun z ↦ c • z) (h t.1 t.2)
  apply ConcreteCategory.hom_injective
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (KaehlerDifferential.DeRham.relations A B p).mkQ_surjective x
  exact LinearMap.congr_fun hf z

set_option maxHeartbeats 1600000 in
/-- The ordinary differential followed by projection of its two-form values to
divided-power two-forms, with scalars restricted to the base. -/
def ordinaryD :
    (coefficientRestriction T S f).obj Ω[f.toShHom] ⟶
      (coefficientRestriction T S f).obj (twoForms T S f) := by
  let φ := RingedSpace.DeRham.structureMap f.toShHom
  let P := PresheafOfModules.DifferentialsConstruction.relativeDifferentials' φ.hom
  let toOne : P ⟶ PresheafOfModules.DeRham.form φ.hom 1 :=
    { app := fun U ↦ ModuleCat.ofHom
        (LinearEquiv.ofBijective
          (@KaehlerDifferential.DeRham.toExterior ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U)
            (T.scheme.presheaf.obj U) inferInstance inferInstance
            (φ.hom.app U).hom.toAlgebra 1).hom
          (@KaehlerDifferential.DeRham.toExterior_bijective ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U)
            (T.scheme.presheaf.obj U) inferInstance inferInstance
            (φ.hom.app U).hom.toAlgebra 1)).symm.toLinearMap
      naturality := by
        intro U V i
        let e (W : (Opens T.scheme)ᵒᵖ) := LinearEquiv.ofBijective
          (@KaehlerDifferential.DeRham.toExterior
            ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj W)
            (T.scheme.presheaf.obj W) inferInstance inferInstance
            (φ.hom.app W).hom.toAlgebra 1).hom
          (@KaehlerDifferential.DeRham.toExterior_bijective
            ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj W)
            (T.scheme.presheaf.obj W) inferInstance inferInstance
            (φ.hom.app W).hom.toAlgebra 1)
        apply CommRingCat.KaehlerDifferential.ext (f := φ.hom.app U)
        intro b
        change (e V).symm (P.map i (CommRingCat.KaehlerDifferential.d b)) =
          (PresheafOfModules.DeRham.form φ.hom 1).map i
            ((e U).symm (CommRingCat.KaehlerDifferential.d b))
        erw [PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d]
        erw [inverseToExterior_D, inverseToExterior_D]
        change CommRingCat.DeRham.basic (φ.hom.app V) 1 1
            (fun _ ↦ (T.scheme.sheaf.obj.map i) b) =
          CommRingCat.DeRham.formMapApp (PresheafOfModules.DeRham.square φ.hom i) 1
            (CommRingCat.DeRham.basic (φ.hom.app U) 1 1 (fun _ ↦ b))
        simpa only [map_one] using! (CommRingCat.DeRham.formMapApp_basic
          (PresheafOfModules.DeRham.square φ.hom i) 1 1 (fun _ ↦ b)).symm
      }
  let quotientSections : P ⟶ (canonical T S f).module.val :=
    moduleSheafificationUnitToVal T.scheme.sheaf P ≫ (canonical T S f).quotient.val
  let toTwo : PresheafOfModules.DeRham.form φ.hom 2 ⟶
      (twoForms T S f).val :=
    { app := fun U ↦
        (@KaehlerDifferential.DeRham.toExterior ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U)
          (T.scheme.presheaf.obj U) inferInstance inferInstance
          (φ.hom.app U).hom.toAlgebra 2) ≫
        ModuleCat.exteriorPower.map (quotientSections.app U) 2 ≫
        exteriorComparison T S f U
      naturality := by
        intro U V i
        letI : Algebra ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U)
            (T.scheme.presheaf.obj U) := (φ.hom.app U).hom.toAlgebra
        letI : Algebra ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj V)
            (T.scheme.presheaf.obj V) := (φ.hom.app V).hom.toAlgebra
        apply form_hom_ext_basic
          ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U)
          (T.scheme.presheaf.obj U) 2
        intro c bs
        change (exteriorComparison T S f V)
          (ModuleCat.exteriorPower.map (quotientSections.app V) 2
            (KaehlerDifferential.DeRham.toExterior ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj V) (T.scheme.presheaf.obj V) 2
              (CommRingCat.DeRham.formMapApp (PresheafOfModules.DeRham.square φ.hom i) 2
                (KaehlerDifferential.DeRham.basic ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U) (T.scheme.presheaf.obj U) 2 c bs)))) =
          (twoForms T S f).val.map i
            (exteriorComparison T S f U
              (ModuleCat.exteriorPower.map (quotientSections.app U) 2
                (KaehlerDifferential.DeRham.toExterior ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U) (T.scheme.presheaf.obj U) 2
                  (KaehlerDifferential.DeRham.basic ((RingedSpace.DeRham.coefficients f.toShHom).obj.obj U) (T.scheme.presheaf.obj U) 2 c bs))))
        erw [CommRingCat.DeRham.formMapApp_basic,
          KaehlerDifferential.DeRham.toExterior_basic,
          KaehlerDifferential.DeRham.toExterior_basic]
        simp only [DifferentialOperator.DeRham.basicForm,
          DifferentialOperator.DeRham.exactForm]
        erw [(ModuleCat.exteriorPower.map (quotientSections.app V) 2).hom.map_smul,
          (exteriorComparison T S f V).hom.map_smul,
          (ModuleCat.exteriorPower.map (quotientSections.app U) 2).hom.map_smul,
          (exteriorComparison T S f U).hom.map_smul,
          ((twoForms T S f).val.map i).hom.map_smul]
        change (T.scheme.presheaf.map i) c • (_ : (twoForms T S f).val.obj V) =
          (T.scheme.presheaf.map i) c • (_ : (twoForms T S f).val.obj V)
        congr 1
        erw [ModuleCat.exteriorPower.map_mk, ModuleCat.exteriorPower.map_mk]
        change (exteriorComparison T S f V) _ =
          (twoForms T S f).val.map i ((exteriorComparison T S f U) _)
        erw [show (twoForms T S f).val.map i
            ((exteriorComparison T S f U) _) = _ from
          (PresheafOfModules.naturality_apply
            (moduleSheafificationUnitToVal T.scheme.sheaf
              (ExteriorPower.presheaf T.scheme.sheaf (canonical T S f).module 2)) i _).symm]
        congr 1
        erw [PresheafOfModules.ExteriorPower.map_mk]
        congr 1
        funext j
        erw [← PresheafOfModules.naturality_apply quotientSections i]
        erw [PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d]
        rfl }
  exact (coefficientRestriction T S f).map ((moduleSheafification T.scheme.sheaf).map toOne) ≫
    RingedSpace.DeRham.d f.toShHom 1 ≫
    (coefficientRestriction T S f).map
      ((moduleSheafificationHomEquiv T.scheme.sheaf _ _).symm toTwo)

/-- Differentiating a divided-power relation gives zero in divided-power two-forms. -/
theorem relation_d_zero :
    (coefficientRestriction T S f).map (relationInclusion T S f) ≫
      ordinaryD T S f = 0 := sorry

/-- The degree-one divided-power de Rham differential, descended through the relation quotient. -/
def d :
    (coefficientRestriction T S f).obj (canonical T S f).module ⟶
      (coefficientRestriction T S f).obj (twoForms T S f) :=
  (PreservesCokernel.iso (coefficientRestriction T S f) (relationInclusion T S f)).hom ≫
    cokernel.desc _ (ordinaryD T S f) (relation_d_zero T S f)

/-- The additive section map underlying the divided-power de Rham differential. -/
def dApp (U : (Opens T.scheme)ᵒᵖ) :
    (canonical T S f).module.val.obj U →+ (twoForms T S f).val.obj U :=
  ((d T S f).val.app U).hom.toAddMonoidHom

/-- The sectionwise universal divided-power derivation. -/
def derivationApp (U : (Opens T.scheme)ᵒᵖ) :
    T.scheme.presheaf.obj U →+ (canonical T S f).module.val.obj U :=
  (canonicalDerivation T S f).toDerivation.d (X := U)

/-- The divided-power differential satisfies the coefficient Leibniz rule. -/
theorem d_smul (U : (Opens T.scheme)ᵒᵖ) (a : T.scheme.presheaf.obj U)
    (ω : (canonical T S f).module.val.obj U) :
    dApp T S f U (a • ω) =
      a • dApp T S f U ω + wedgeApp T S f U (derivationApp T S f U a) ω := sorry

/-- Exact divided-power one-forms have zero differential. -/
theorem d_d (U : (Opens T.scheme)ᵒᵖ) (a : T.scheme.presheaf.obj U) :
    dApp T S f U (derivationApp T S f U a) = 0 := sorry

/-- Differentiation of a finite sum of basic one-forms differentiates their coefficients. -/
theorem d_sum (U : (Opens T.scheme)ᵒᵖ) {ι : Type*} (s : Finset ι)
    (a b : ι → T.scheme.presheaf.obj U) :
    dApp T S f U (∑ i ∈ s, a i • derivationApp T S f U (b i)) =
      ∑ i ∈ s, wedgeApp T S f U (derivationApp T S f U (a i))
        (derivationApp T S f U (b i)) := by
  simp only [map_sum, d_smul, d_d, smul_zero, zero_add]

/-- On affine opens, exterior powers of canonical differential sections compute the
sections of the exterior-power sheaf. -/
theorem affineComparison_isIso (W : T.scheme.affineOpens) :
    IsIso (exteriorComparison T S f (op W.1)) := sorry

/-- On compatible affine opens, the sheaf differential agrees with the canonical
ring-level divided-power exterior calculus under every derivation-compatible comparison. -/
theorem d_affine (W : T.scheme.affineOpens) (V : S.affineOpens)
    (hWV : W.1 ≤ f ⁻¹ᵁ V.1) :
    -- Local instance justification (defeq pin): the explicit affine section morphism determines the algebra used by the divided-power differential comparison.
    letI := (f.appLE V.1 W.1 hWV).hom.toAlgebra
    ∀ (eΩ : Γ((canonical T S f).module, W.1) ≃ₗ[Γ(T.scheme, W.1)]
        KaehlerDifferential.DeRham.dividedPowerDifferential
          (f.appLE V.1 W.1 hWV).hom (T.dividedPowers W)),
      (∀ a : Γ(T.scheme, W.1),
        eΩ (derivationApp T S f (op W.1) a) =
          KaehlerDifferential.DeRham.dividedPowerDifferentialDerivation
            (f.appLE V.1 W.1 hWV).hom (T.dividedPowers W) a) →
      ∀ ω : Γ((canonical T S f).module, W.1),
        ModuleCat.exteriorPower.map (ModuleCat.ofHom eΩ.toLinearMap) 2
          ((@inv _ _ _ _ (exteriorComparison T S f (op W.1))
            (affineComparison_isIso T S f W)) (dApp T S f (op W.1) ω)) =
          DPPolynomial.DeRham.canonicalFamily Γ(S, V.1) Γ(T.scheme, W.1)
            (T.dividedPowers W) 1 (eΩ ω) := sorry

end DividedPowerScheme.RelativeDifferentials
