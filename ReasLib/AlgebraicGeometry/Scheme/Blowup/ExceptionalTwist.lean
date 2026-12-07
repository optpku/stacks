module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter.Charts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- The degree-`i` tensor-power twist of the exceptional divisor on a blowup. -/
noncomputable abbrev exceptionalTwist (π : Blowup X I) (i : ℕ) : π.scheme.Modules :=
  RingedSpace.TensorPower.sheaf
    (@Scheme.IdealSheafData.associatedSheaf π.scheme π.exceptionalDivisor
      π.isBlowup.toIsEffectiveCartierDivisor) i

/-- The canonical section of the exceptional divisor, raised to the `i`th tensor power. -/
noncomputable def exceptionalTwistSectionHom (π : Blowup X I) :
    (i : ℕ) → SheafOfModules.unit π.scheme.ringCatSheaf ⟶ π.exceptionalTwist i
  | 0 => RingedSpace.TensorPower.one _
  | i + 1 =>
      (RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).hom ≫
        (λ_ (𝟙_ π.scheme.Modules)).inv ≫
        @tensorHom π.scheme.Modules _
          (RingedSpace.modulesMonoidalCategory
            π.scheme.toRingedSpace).toMonoidalCategoryStruct _ _ _ _
          (((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
            ((@Scheme.IdealSheafData.associatedSheaf π.scheme π.exceptionalDivisor
                π.isBlowup.toIsEffectiveCartierDivisor).unitHomEquiv.symm
              (@Scheme.IdealSheafData.canonicalSection π.scheme π.exceptionalDivisor
                π.isBlowup.toIsEffectiveCartierDivisor))) :
            (𝟙_ π.scheme.Modules) ⟶
              @Scheme.IdealSheafData.associatedSheaf π.scheme π.exceptionalDivisor
                π.isBlowup.toIsEffectiveCartierDivisor)
          (((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
            exceptionalTwistSectionHom π i) :
              (𝟙_ π.scheme.Modules) ⟶ π.exceptionalTwist i)

/-- The zeroth exceptional-divisor section power is the tensor-power unit. -/
theorem exceptionalTwistSectionHom_zero (π : Blowup X I) :
    π.exceptionalTwistSectionHom 0 =
      RingedSpace.TensorPower.one
        (@Scheme.IdealSheafData.associatedSheaf π.scheme π.exceptionalDivisor
          π.isBlowup.toIsEffectiveCartierDivisor) := rfl

/-- Exceptional-divisor section powers are obtained by tensoring once more with the canonical
section. -/
theorem exceptionalTwistSectionHom_succ (π : Blowup X I) (i : ℕ) :
    π.exceptionalTwistSectionHom (i + 1) =
      (RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).hom ≫
        (λ_ (𝟙_ π.scheme.Modules)).inv ≫
        @tensorHom π.scheme.Modules _
          (RingedSpace.modulesMonoidalCategory
            π.scheme.toRingedSpace).toMonoidalCategoryStruct _ _ _ _
          (((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
            ((@Scheme.IdealSheafData.associatedSheaf π.scheme π.exceptionalDivisor
                π.isBlowup.toIsEffectiveCartierDivisor).unitHomEquiv.symm
              (@Scheme.IdealSheafData.canonicalSection π.scheme π.exceptionalDivisor
                π.isBlowup.toIsEffectiveCartierDivisor))) :
            (𝟙_ π.scheme.Modules) ⟶
              @Scheme.IdealSheafData.associatedSheaf π.scheme π.exceptionalDivisor
                π.isBlowup.toIsEffectiveCartierDivisor)
          (((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
            π.exceptionalTwistSectionHom i) :
              (𝟙_ π.scheme.Modules) ⟶ π.exceptionalTwist i) := rfl

/-- The underived adjoint of the canonical map to a pushed-forward twisted pullback. -/
noncomputable def exceptionalTwistAdjoint (π : Blowup X I) (𝓔 : X.Modules) (i : ℕ) :
    𝓔 ⟶ (Scheme.Modules.pushforward π.hom).obj
      ((Scheme.Modules.pullback π.hom).obj 𝓔 ⊗ π.exceptionalTwist i) :=
  (Scheme.Modules.pullbackPushforwardAdjunction π.hom).homEquiv _ _
    ((ρ_ ((Scheme.Modules.pullback π.hom).obj 𝓔)).inv ≫
      tensorHom (𝟙 _)
        ((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
          π.exceptionalTwistSectionHom i))

/-- Transposing the exceptional-twist adjoint back recovers the section-power tensor map. -/
theorem exceptionalTwistAdjoint_adj (π : Blowup X I) (𝓔 : X.Modules) (i : ℕ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction π.hom).homEquiv _ _).symm
      (π.exceptionalTwistAdjoint 𝓔 i) =
      (ρ_ ((Scheme.Modules.pullback π.hom).obj 𝓔)).inv ≫
        tensorHom (𝟙 _)
          ((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
            π.exceptionalTwistSectionHom i) := by
  exact Equiv.symm_apply_apply _ _

/-- The derived comparison from a module in degree zero to the pushforward of its twisted
pullback in degree zero. -/
noncomputable def exceptionalTwistComparison (π : Blowup X I) (𝓔 : X.Modules) (i : ℕ) :
    (DerivedCategory.singleFunctor X.Modules 0).obj 𝓔 ⟶
      (RingedSpace.moduleDerivedPushforward π.hom.toShHom).obj
        ((DerivedCategory.singleFunctor π.scheme.Modules 0).obj
          ((Scheme.Modules.pullback π.hom).obj 𝓔 ⊗ π.exceptionalTwist i)) :=
  RingedSpace.moduleDerivedPushforward.comparison π.hom.toShHom 𝓔
    ((Scheme.Modules.pullback π.hom).obj 𝓔 ⊗ π.exceptionalTwist i)
    (π.exceptionalTwistAdjoint 𝓔 i)

/-- The exceptional-twist comparison is the standard derived-pushforward comparison for its
underived adjoint. -/
theorem exceptionalTwistComparison_def (π : Blowup X I) (𝓔 : X.Modules) (i : ℕ) :
    π.exceptionalTwistComparison 𝓔 i =
      RingedSpace.moduleDerivedPushforward.comparison π.hom.toShHom 𝓔
        ((Scheme.Modules.pullback π.hom).obj 𝓔 ⊗ π.exceptionalTwist i)
        (π.exceptionalTwistAdjoint 𝓔 i) := rfl

end AlgebraicGeometry.Blowup

namespace AlgebraicGeometry.Blowup.CoordinateCenter.Charts

open CategoryTheory.Limits CategoryTheory.MonoidalClosed

set_option backward.isDefEq.respectTransparency false

variable (R : Type u) [CommRing R] (n : ℕ)
variable (π : Blowup (ambient R n) (center R n))

local instance : MonoidalCategory π.scheme.Modules :=
  RingedSpace.modulesMonoidalCategory π.scheme.toRingedSpace

/-- Multiplication by a specified global function, on the structure module. -/
noncomputable def chartScalarHom {Y : Scheme.{u}} (s : Γ(Y, ⊤)) :
    SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  (SheafOfModules.unit Y.ringCatSheaf).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk
      (fun U ↦ Y.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s)
      (by
        intro U V f
        change Y.presheaf.map f
          (Y.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) = _
        rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
        rfl))

/-- The global coordinate `yᵢ`, pulled to the supplied blowup. -/
noncomputable def exceptionalCoordinateHom (i : Fin n) :
    SheafOfModules.unit π.scheme.ringCatSheaf ⟶
      SheafOfModules.unit π.scheme.ringCatSheaf :=
  chartScalarHom (π.hom.appTop (toSections R n (MvPolynomial.X i)))

/-- A center coordinate vanishes on the inverse-image center. -/
theorem exceptionalCoordinateHom_quotient (i : Fin n) :
    exceptionalCoordinateHom R n π i ≫
      SheafOfModules.unitToPushforwardObjUnit
        π.exceptionalDivisor.subschemeι.toRingCatSheafHom = 0 := sorry

/-- The specified coordinate lifted through the kernel ideal inclusion.
This uses the categorical kernel lift, not a choice of a local basis. -/
noncomputable def exceptionalCoordinateGenerator (i : Fin n) :
    SheafOfModules.unit π.scheme.ringCatSheaf ⟶ π.exceptionalDivisor.toModule :=
  kernel.lift _ (exceptionalCoordinateHom R n π i)
      (exceptionalCoordinateHom_quotient R n π i) ≫
    (kernelSubobjectIso _).inv

/-- The lifted generator is exactly multiplication by the original coordinate. -/
@[reassoc] theorem exceptionalCoordinateGenerator_arrow (i : Fin n) :
    exceptionalCoordinateGenerator R n π i ≫ π.exceptionalDivisor.toSubobject.arrow =
      exceptionalCoordinateHom R n π i := by
  unfold exceptionalCoordinateGenerator
  erw [Category.assoc, kernelSubobject_arrow', kernel.lift_ι]

/-- Evaluation of `O(E) = Hom(I_E,O)` at the coordinate generator `yᵢ`. -/
noncomputable def exceptionalCoordinateEvaluation (i : Fin n) :
    @Scheme.IdealSheafData.associatedSheaf π.scheme π.exceptionalDivisor
      π.isBlowup.toIsEffectiveCartierDivisor ⟶
        SheafOfModules.unit π.scheme.ringCatSheaf :=
  (λ_ _).inv ≫
    tensorHom ((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
      exceptionalCoordinateGenerator R n π i) (𝟙 _) ≫
    @Scheme.effectiveCartierDivisorEvaluationHom π.scheme inferInstance
      π.exceptionalDivisor.toSubobject
      (Scheme.IdealSheafData.effectiveCartierIdealFact π.exceptionalDivisor
        π.isBlowup.toIsEffectiveCartierDivisor)

/-- Tensor evaluation at `yᵢ` in every factor, with the zeroth power equal to the unit. -/
noncomputable def exceptionalCoordinatePowerEvaluation (i : Fin n) :
    (k : ℕ) → π.exceptionalTwist k ⟶ SheafOfModules.unit π.scheme.ringCatSheaf
  | 0 => 𝟙 _
  | k + 1 => by
    letI : MonoidalCategory π.scheme.Modules :=
      RingedSpace.modulesMonoidalCategory π.scheme.toRingedSpace
    exact tensorHom (exceptionalCoordinateEvaluation R n π i)
      (exceptionalCoordinatePowerEvaluation i k) ≫
      tensorHom (RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).hom (𝟙 _) ≫
        (λ_ _).hom

/-- The actual restriction map, evaluated at the specified exceptional parameter. -/
noncomputable def chartExceptionalTwistHom (i : Fin n) (k : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).obj (π.exceptionalTwist k) ⟶
      SheafOfModules.unit (Spec (.of (Model R n i))).ringCatSheaf :=
  (Scheme.Modules.pullback (chartι R n π i)).map
      (exceptionalCoordinatePowerEvaluation R n π i k) ≫
    SheafOfModules.pullbackObjUnitToUnit (chartι R n π i).toRingCatSheafHom

/-- On this chart `I_E = (yᵢ) = (parameter)` and the parameter is a nonzerodivisor.
Thus evaluation at its specified generator is invertible in every tensor degree. -/
theorem chartExceptionalTwistHom_isIso (i : Fin n) (k : ℕ) :
    IsIso (chartExceptionalTwistHom R n π i k) := sorry

/-- The inverse is uniquely determined by the explicit evaluation morphism (D1). -/
noncomputable def chartExceptionalTwistIso (i : Fin n) (k : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).obj (π.exceptionalTwist k) ≅
      SheafOfModules.unit (Spec (.of (Model R n i))).ringCatSheaf := by
  letI := chartExceptionalTwistHom_isIso R n π i k
  exact asIso (chartExceptionalTwistHom R n π i k)

/-- The forward trivialization is evaluation at `yᵢ` in every tensor factor. -/
@[simp] theorem chartExceptionalTwistIso_hom (i : Fin n) (k : ℕ) :
    (chartExceptionalTwistIso R n π i k).hom =
      chartExceptionalTwistHom R n π i k := rfl

/-- The reverse map sends a function to its multiple of the dual generator to the `k`th power. -/
noncomputable def chartExceptionalTwistInv (i : Fin n) (k : ℕ) :
    SheafOfModules.unit (Spec (.of (Model R n i))).ringCatSheaf ⟶
      (Scheme.Modules.pullback (chartι R n π i)).obj (π.exceptionalTwist k) :=
  (chartExceptionalTwistIso R n π i k).inv

/-- The two specified chart maps are inverse in the forward direction. -/
@[simp] theorem chartExceptionalTwistHom_inv (i : Fin n) (k : ℕ) :
    chartExceptionalTwistHom R n π i k ≫ chartExceptionalTwistInv R n π i k = 𝟙 _ :=
  (chartExceptionalTwistIso R n π i k).hom_inv_id

/-- The two specified chart maps are inverse in the reverse direction. -/
@[simp] theorem chartExceptionalTwistInv_hom (i : Fin n) (k : ℕ) :
    chartExceptionalTwistInv R n π i k ≫ chartExceptionalTwistHom R n π i k = 𝟙 _ :=
  (chartExceptionalTwistIso R n π i k).inv_hom_id

/-- In the specified trivialization the canonical section is multiplication by `parameter^k`.
The source is the pullback structure module; its canonical unit comparison is displayed. -/
theorem chartExceptionalTwistSectionHom (i : Fin n) (k : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).map
        (π.exceptionalTwistSectionHom k) ≫ chartExceptionalTwistHom R n π i k =
      SheafOfModules.pullbackObjUnitToUnit (chartι R n π i).toRingCatSheafHom ≫
        chartScalarHom ((Scheme.ΓSpecIso (.of (Model R n i))).inv
          (parameter R n i ^ k)) := sorry

end AlgebraicGeometry.Blowup.CoordinateCenter.Charts
