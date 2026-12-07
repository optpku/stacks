module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import ReasLib.Algebra.Module.RelativeDualizing
public import ReasLib.Algebra.Module.RelativeDualizing.Comparison
public import ReasLib.Algebra.Module.LocalizedModule.Away.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Equiv
public import ReasLib.LinearAlgebra.TensorProduct.Bimodule.Associator
public import ReasLib.RingTheory.Localization.Away.Relative
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

namespace Algebra.RelativeDualizingModule

open scoped ModuleCat.Algebra

variable (A : Type u) (B' B : Type v)
variable [CommRing A] [CommRing B'] [CommRing B]
variable [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]

/-- The action induced by the fixed localized algebra map agrees with the original
base action. This proof uses the coefficient formula for localization maps. -/
theorem awayMap_scalarTower (f : A) :
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    IsScalarTower A (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) := by
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  change algebraMap A (Localization.Away (algebraMap A B' f)) a =
    Localization.awayMap (algebraMap A B') f (algebraMap A (Localization.Away f) a)
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  exact IsScalarTower.algebraMap_apply A B' (Localization.Away (algebraMap A B' f)) a

/-- The canonical map from the localization of the finite model `B'` to a target `B` in which
`f : A` is invertible. -/
noncomputable def awayFactorMap (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    Localization.Away (algebraMap A B' f) →+* B :=
  IsLocalization.Away.lift (algebraMap A B' f)
    (Eq.mp
      (congrArg IsUnit
        ((IsScalarTower.algebraMap_apply A (Localization.Away f) B f).symm.trans
          (IsScalarTower.algebraMap_apply A B' B f)))
      ((IsLocalization.Away.algebraMap_isUnit f).map
        (algebraMap (Localization.Away f) B)))

/-- The map `awayFactorMap` extends the original map from the chosen finite model to `B`. -/
theorem awayFactorMap_comp (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    (awayFactorMap A B' B f).comp
        (algebraMap B' (Localization.Away (algebraMap A B' f))) =
      algebraMap B' B := by
  simpa [awayFactorMap] using
    (IsLocalization.Away.lift_comp (R := B')
      (S := Localization.Away (algebraMap A B' f)) (P := B)
      (x := algebraMap A B' f) _)

/-- The relative action on `B` induced by `awayFactorMap` is compatible with the localized
base-ring action. -/
theorem awayFactorMap_isScalarTower (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    -- Local instance justification (instance diamond): this action is induced by the chosen
    -- factorization through `Localization.Away f` and can compete with another action on `B`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
      (awayFactorMap A B' B f).toAlgebra
    -- Local instance justification (instance diamond): this is the action on the localized
    -- finite model induced by the fixed map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    IsScalarTower (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) B := by
  letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
    (awayFactorMap A B' B f).toAlgebra
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  apply IsScalarTower.of_algebraMap_eq'
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext a
  change algebraMap (Localization.Away f) B (algebraMap A (Localization.Away f) a) =
    awayFactorMap A B' B f
      (Localization.awayMap (algebraMap A B') f (algebraMap A (Localization.Away f) a))
  rw [← IsScalarTower.algebraMap_apply A (Localization.Away f) B]
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
    awayFactorMap, IsLocalization.Away.lift_eq]
  exact IsScalarTower.algebraMap_apply A B' B a

/-- Localizing the base of a finite-type quasi-finite map along a factorization preserves
finite-type quasi-finiteness. -/
theorem quasiFiniteAwayBase [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) (f : A)
    [Algebra (Localization.Away f) B] [IsScalarTower A (Localization.Away f) B] :
    Algebra.FiniteType.QuasiFinite (Localization.Away f) B := by
  letI : Algebra.FiniteType A B :=
    Algebra.FiniteType.QuasiFinite.finiteType h_quasiFinite
  constructor
  · exact Algebra.FiniteType.of_restrictScalars_finiteType A
      (Localization.Away f) B
  · letI : Algebra.QuasiFinite A B :=
      Algebra.FiniteType.QuasiFinite.toQuasiFinite h_quasiFinite
    exact Algebra.QuasiFinite.of_restrictScalars A (Localization.Away f) B

/-- Localizing the target of a finite-type quasi-finite map preserves finite-type
quasi-finiteness. -/
theorem quasiFiniteAwayTarget [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) (g : B) :
    Algebra.FiniteType.QuasiFinite A (Localization.Away g) := by
  constructor
  · exact Algebra.FiniteType.trans
      (Algebra.FiniteType.QuasiFinite.finiteType h_quasiFinite) inferInstance
  · letI : Algebra.QuasiFinite A B :=
      Algebra.FiniteType.QuasiFinite.toQuasiFinite h_quasiFinite
    exact Algebra.QuasiFinite.trans A B (Localization.Away g)

/-- The finite chosen model remains finite after simultaneously localizing its base. -/
theorem finiteAwayBase [IsNoetherianRing A] [Module.Finite A B'] (f : A) :
    -- Local instance justification (instance diamond): this is the action induced by
    -- `Localization.awayMap (algebraMap A B') f`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    Module.Finite (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) := by
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  letI : IsScalarTower A B'
      (Localization.Away (algebraMap A B' f)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    awayMap_scalarTower A B' f
  exact Module.Finite.of_isLocalization A B' (Submonoid.powers f)

/-- The localized finite model still presents `Spec B` as an open subscheme when the original
chosen model does and the map `A → B` factors through `Localization.Away f`. -/
theorem openAwayBase
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (awayFactorMap A B' B f))) := by
  letI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        (algebraMap B' (Localization.Away (algebraMap A B' f))))) := inferInstance
  have hcomp : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (awayFactorMap A B' B f)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap B' (Localization.Away (algebraMap A B' f))))) := by
    simpa [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      awayFactorMap_comp] using h_open
  letI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (awayFactorMap A B' B f)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap B' (Localization.Away (algebraMap A B' f))))) := hcomp
  exact AlgebraicGeometry.IsOpenImmersion.of_comp
    (Spec.map (CommRingCat.ofHom (awayFactorMap A B' B f)))
    (Spec.map (CommRingCat.ofHom
      (algebraMap B' (Localization.Away (algebraMap A B' f)))))

/-- Localizing the target preserves the chosen open-immersion presentation. -/
theorem openAwayTarget
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (g : B) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        (algebraMap B' (Localization.Away g)))) := by
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))) := h_open
  letI : IsScalarTower B' B (Localization.Away g) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))) := inferInstance
  have hcomp : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B' B))) := inferInstance
  simpa [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    IsScalarTower.algebraMap_eq] using hcomp

/-- Localization of the `A`-linear dual of the finite model is canonically its dual after
localizing both `A` and `B'`. -/
noncomputable def awayDualEquiv [IsNoetherianRing A] [Module.Finite A B'] (f : A) :
    -- Local instance justification (instance diamond): this is the action induced by the
    -- fixed map `A → B'`, not a globally preferred action on the target localization.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    LocalizedModule.Away f (Module.Dual A B') ≃ₗ[Localization.Away f]
      Module.Dual (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
  -- Local instance justification (proof-local temporary data): finite presentation is
  -- canonically derived here from Noetherianity and finiteness for the Hom-localization theorem.
  -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
  letI : Module.FinitePresentation A B' := Module.finitePresentation_of_finite A B'
  -- Local instance justification (instance diamond): this pins the action induced by the
  -- selected map `A → B'` only for the localization comparison.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  -- Local instance justification (instance diamond): the tower belongs to that selected
  -- relative localization action.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : IsScalarTower A (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    awayMap_scalarTower A B' f
  let sourceEquiv := LinearEquiv.extendScalarsOfIsLocalization
    (Submonoid.powers f) (Localization.Away f)
      (Module.FinitePresentation.linearEquivMapExtendScalars (Submonoid.powers f))
  let modelEquiv := LinearEquiv.extendScalarsOfIsLocalization
    (Submonoid.powers f) (Localization.Away f)
      (IsLocalizedModule.iso (Submonoid.powers f)
        (IsScalarTower.toAlgHom A B'
          (Localization.Away (algebraMap A B' f))).toLinearMap)
  sourceEquiv.trans
    (LinearEquiv.arrowCongr modelEquiv
      (LocalizedModule.selfEquiv (Submonoid.powers f)))

/-- On canonical localized functionals, `awayDualEquiv` is the Hom-localization comparison
followed by the canonical identifications of the localized source and target modules. -/
theorem awayDualEquiv_apply [IsNoetherianRing A] [Module.Finite A B'] (f : A)
    (φ : Module.Dual A B') (b : B') :
    -- Local instance justification (instance diamond): this is the action induced by the
    -- fixed map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    awayDualEquiv A B' f (LocalizedModule.mk φ 1)
        (algebraMap B' (Localization.Away (algebraMap A B' f)) b) =
      algebraMap A (Localization.Away f) (φ b) := by
  letI : Module.FinitePresentation A B' := Module.finitePresentation_of_finite A B'
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  letI : IsScalarTower A (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    awayMap_scalarTower A B' f
  let modelMap := (IsScalarTower.toAlgHom A B'
    (Localization.Away (algebraMap A B' f))).toLinearMap
  have hmodel : (IsLocalizedModule.iso (Submonoid.powers f) modelMap).symm
      (algebraMap B' (Localization.Away (algebraMap A B' f)) b) =
        LocalizedModule.mk b 1 :=
    IsLocalizedModule.iso_symm_apply (Submonoid.powers f) modelMap b
  change LocalizedModule.selfEquiv (Submonoid.powers f)
      ((Module.FinitePresentation.linearEquivMapExtendScalars (Submonoid.powers f))
        (LocalizedModule.mk φ 1)
        ((IsLocalizedModule.iso (Submonoid.powers f) modelMap).symm
          (algebraMap B' (Localization.Away (algebraMap A B' f)) b))) = _
  rw [hmodel]
  rw [show LocalizedModule.mk φ 1 =
    LocalizedModule.mkLinearMap (Submonoid.powers f) (Module.Dual A B') φ from rfl,
    Module.FinitePresentation.linearEquivMapExtendScalars_apply]
  change LocalizedModule.selfEquiv (Submonoid.powers f)
    (LocalizedModule.map (Submonoid.powers f) φ (LocalizedModule.mk b 1)) = _
  rw [LocalizedModule.map_mk]
  simp [LocalizedModule.selfEquiv, LocalizedModule.equivTensorProduct_apply_mk,
    Localization.mk_one_eq_algebraMap, Algebra.smul_def]

/-- The scalar action on the chosen relative dualizing module inherited from a factorization
through `Localization.Away f` is compatible with its original `A`-module structure. -/
private theorem awayLocalizedDualToTensor_isScalarTower (f : A)
    [Algebra (Localization.Away f) B] [IsScalarTower A (Localization.Away f) B] :
    IsScalarTower A (Localization.Away f) (Module.Dual A B' ⊗[B'] B) := by
  constructor
  intro a s x
  induction x using TensorProduct.induction_on with
  | zero => simp <;> try rfl
  | tmul φ b =>
      simp only [TensorProduct.Right.smul_tmul, smul_assoc] <;> try rfl
  | add x y hx hy => simp only [smul_add, hx, hy]

/-- Once `f` is invertible in `B`, the localized dual maps canonically into the original
chosen relative dualizing module by absorbing denominators into its `B`-factor. -/
private noncomputable def awayLocalizedDualToTensor (f : A)
    [Algebra (Localization.Away f) B] [IsScalarTower A (Localization.Away f) B] :
    LocalizedModule.Away f (Module.Dual A B') →ₗ[Localization.Away f]
      Module.Dual A B' ⊗[B'] B :=
  -- Local instance justification (proof-local temporary data): this records compatibility of
  -- the inherited localized-base action with the original `A`-action at this construction.
  -- Local instance justification (proof-local temporary data): this transported scalar-tower data is needed only for the localized comparison.
  letI : IsScalarTower A (Localization.Away f) (Module.Dual A B' ⊗[B'] B) :=
    awayLocalizedDualToTensor_isScalarTower A B' B f
  let numerator : Module.Dual A B' →ₗ[A] (Module.Dual A B' ⊗[B'] B) :=
    { toFun := fun φ ↦ φ ⊗ₜ[B'] 1
      map_add' := by
        intro φ ψ
        exact TensorProduct.add_tmul φ ψ 1
      map_smul' := by
        try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
          ModuleCat.of]
        intro a φ
        first
        | exact (TensorProduct.smul_tmul' a φ (1 : B)).symm
        | have hφ : algebraMap A B' a • φ = a • φ := by
            ext x
            change φ (algebraMap A B' a * x) = a • φ x
            simpa only [Algebra.smul_def] using φ.map_smul a x
          change (a • φ) ⊗ₜ[B'] (1 : B) = a • (φ ⊗ₜ[B'] (1 : B))
          rw [← hφ, TensorProduct.smul_tmul, TensorProduct.Right.smul_tmul]
          simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] <;> try rfl }
  LinearMap.extendScalarsOfIsLocalization (Submonoid.powers f)
    (Localization.Away f)
      (LocalizedModule.lift (Submonoid.powers f) numerator (fun s ↦
        Eq.mp
          (congrArg IsUnit
            ((Algebra.lsmul A (A := Localization.Away f) A
              (Module.Dual A B' ⊗[B'] B)).commutes s))
          ((IsLocalization.map_units (Localization.Away f) s).map
            (Algebra.lsmul A (A := Localization.Away f) A
              (Module.Dual A B' ⊗[B'] B)))))

/-- The denominator-absorption map sends a functional with denominator `1` to its pure tensor
with `1 : B`. -/
private theorem awayLocalizedDualToTensor_mk (f : A)
    [Algebra (Localization.Away f) B] [IsScalarTower A (Localization.Away f) B]
    (φ : Module.Dual A B') :
    awayLocalizedDualToTensor A B' B f (LocalizedModule.mk φ 1) =
      φ ⊗ₜ[B'] (1 : B) := by
  simp [awayLocalizedDualToTensor]

/-- The forward comparison for base localization sends a pure tensor to the localized
functional tensored with the same target coefficient. -/
private noncomputable def awayBaseHom [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    -- Local instance justification (instance diamond): this target action is induced by the
    -- source factorization through `Localization.Away f`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
      (awayFactorMap A B' B f).toAlgebra
    -- Local instance justification (instance diamond): this pins the relative action induced
    -- by the selected map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    -- Local instance justification (instance diamond): the tower uses the two selected
    -- factorization actions above.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B :=
      awayFactorMap_isScalarTower A B' B f
    -- Local instance justification (proof-local temporary data): finiteness is transported
    -- from the chosen finite model only for this localized presentation.
    -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
    RelativeDualizingModule.of A B' B h_quasiFinite h_open →ₗ[B]
      RelativeDualizingModule.of (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B
          (quasiFiniteAwayBase A B h_quasiFinite f)
          (openAwayBase A B' B h_open f) :=
  -- Local instance justification (instance diamond): this target action is induced by the
  -- source factorization through `Localization.Away f`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
    (awayFactorMap A B' B f).toAlgebra
  -- Local instance justification (instance diamond): this pins the relative action induced
  -- by the selected map `A → B'`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  -- Local instance justification (instance diamond): the tower uses the two selected
  -- factorization actions above.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : IsScalarTower (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) B :=
    awayFactorMap_isScalarTower A B' B f
  -- Local instance justification (proof-local temporary data): finiteness is transported
  -- from the chosen finite model only for this localized presentation.
  -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
  letI : Module.Finite (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
  { toFun := TensorProduct.liftAddHom
      ({ toFun := fun φ ↦
          { toFun := fun b ↦
              awayDualEquiv A B' f (LocalizedModule.mk φ 1) ⊗ₜ[
                Localization.Away (algebraMap A B' f)] b
            map_zero' := by
              try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                ModuleCat.of]
              simp [LocalizedModule.zero_mk] <;> try rfl
            map_add' := by
              try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                ModuleCat.of]
              intros
              simp [TensorProduct.tmul_add, add_smul] <;> try rfl }
         map_zero' := by
           try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
             ModuleCat.of]
           ext
           simp <;> try rfl
         map_add' := by
           try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
             ModuleCat.of]
           intros
           ext
           simp [TensorProduct.add_tmul, smul_add, ← LocalizedModule.mkLinearMap_apply] <;> try rfl } :
        Module.Dual A B' →+
          (B →+ (Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) ⊗[
              Localization.Away (algebraMap A B' f)] B)))
      (fun r φ b ↦ by
        letI : IsScalarTower A (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) :=
          awayMap_scalarTower A B' f
        have h : awayDualEquiv A B' f (LocalizedModule.mk (r • φ) 1) =
            algebraMap B' (Localization.Away (algebraMap A B' f)) r •
              awayDualEquiv A B' f (LocalizedModule.mk φ 1) := by
          apply LinearMap.restrictScalars_injective A
          apply IsLocalizedModule.linearMap_ext (Submonoid.powers f)
            (IsScalarTower.toAlgHom A B'
              (Localization.Away (algebraMap A B' f))).toLinearMap
            (Algebra.linearMap A (Localization.Away f))
          ext x
          change awayDualEquiv A B' f (LocalizedModule.mk (r • φ) 1)
              (algebraMap B' (Localization.Away (algebraMap A B' f)) x) =
            (algebraMap B' (Localization.Away (algebraMap A B' f)) r •
              awayDualEquiv A B' f (LocalizedModule.mk φ 1))
                (algebraMap B' (Localization.Away (algebraMap A B' f)) x)
          rw [Algebra.DualModule.smul_apply, ← map_mul,
            awayDualEquiv_apply, awayDualEquiv_apply]
          rfl
        change awayDualEquiv A B' f (LocalizedModule.mk (r • φ) 1) ⊗ₜ[
            Localization.Away (algebraMap A B' f)] b =
          awayDualEquiv A B' f (LocalizedModule.mk φ 1) ⊗ₜ[
            Localization.Away (algebraMap A B' f)] (r • b)
        rw [h, TensorProduct.smul_tmul]
        congr 1
        letI : IsScalarTower B' (Localization.Away (algebraMap A B' f)) B :=
          IsScalarTower.of_algebraMap_eq' (awayFactorMap_comp A B' B f).symm
        exact IsScalarTower.algebraMap_smul
          (Localization.Away (algebraMap A B' f)) r b)
    map_add' := (TensorProduct.liftAddHom _ _).map_add
    map_smul' := by
      try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
        ModuleCat.of]
      intro r x
      induction x using TensorProduct.induction_on with
      | zero => simp <;> try rfl
      | tmul φ b =>
          simp [TensorProduct.Right.smul_tmul, smul_smul, Algebra.smul_def, map_mul] <;> try rfl
      | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

/-- The inverse base-localization comparison absorbs the localized functional's denominator
into the target `B`-factor. -/
private noncomputable def awayBaseInv [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    -- Local instance justification (instance diamond): this target action is induced by the
    -- source factorization through `Localization.Away f`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
      (awayFactorMap A B' B f).toAlgebra
    -- Local instance justification (instance diamond): this pins the relative action induced
    -- by the selected map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    -- Local instance justification (instance diamond): the tower uses the two selected
    -- factorization actions above.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B :=
      awayFactorMap_isScalarTower A B' B f
    -- Local instance justification (proof-local temporary data): finiteness is transported
    -- from the chosen finite model only for this localized presentation.
    -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
    RelativeDualizingModule.of (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B
          (quasiFiniteAwayBase A B h_quasiFinite f)
          (openAwayBase A B' B h_open f) →ₗ[B]
      RelativeDualizingModule.of A B' B h_quasiFinite h_open :=
  -- Local instance justification (instance diamond): this target action is induced by the
  -- source factorization through `Localization.Away f`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
    (awayFactorMap A B' B f).toAlgebra
  -- Local instance justification (instance diamond): this pins the relative action induced
  -- by the selected map `A → B'`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  -- Local instance justification (instance diamond): the tower uses the two selected
  -- factorization actions above.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : IsScalarTower (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) B :=
    awayFactorMap_isScalarTower A B' B f
  -- Local instance justification (proof-local temporary data): finiteness is transported
  -- from the chosen finite model only for this localized presentation.
  -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
  letI : Module.Finite (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
  { toFun := TensorProduct.liftAddHom
      ({ toFun := fun ψ ↦
          { toFun := fun b ↦ b • awayLocalizedDualToTensor A B' B f
                ((awayDualEquiv A B' f).symm ψ)
            map_zero' := by
              try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                ModuleCat.of]
              simp [LocalizedModule.zero_mk] <;> try rfl
            map_add' := by
              try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                ModuleCat.of]
              intros
              simp [TensorProduct.tmul_add, add_smul] <;> try rfl }
         map_zero' := by
           try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
             ModuleCat.of]
           ext
           simp <;> try rfl
         map_add' := by
           try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
             ModuleCat.of]
           intros
           ext
           simp [TensorProduct.add_tmul, smul_add, ← LocalizedModule.mkLinearMap_apply] <;> try rfl } :
        Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) →+
          (B →+ (Module.Dual A B' ⊗[B'] B)))
      (fun r ψ b ↦ by
        letI : IsScalarTower A (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) :=
          awayMap_scalarTower A B' f
        letI : IsScalarTower (Localization.Away f)
            (Localization.Away (algebraMap A B' f))
            (Module.Dual (Localization.Away f)
              (Localization.Away (algebraMap A B' f))) := by
          constructor
          intro a c χ
          ext x
          change χ ((a • c) * x) = a • χ (c * x)
          rw [smul_mul_assoc, χ.map_smul]
        letI : SMulCommClass (Localization.Away f)
            (Localization.Away (algebraMap A B' f))
            (Module.Dual (Localization.Away f)
              (Localization.Away (algebraMap A B' f))) := by
          constructor
          intro a c χ
          ext x
          rfl
        letI : IsScalarTower (Localization.Away f) B
            (Module.Dual A B' ⊗[B'] B) := by
          constructor
          intro a c x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul φ d => simp only [TensorProduct.Right.smul_tmul, smul_assoc]
          | add x y hx hy => simp only [smul_add, hx, hy]
        letI : SMulCommClass (Localization.Away f) B
            (Module.Dual A B' ⊗[B'] B) := by
          constructor
          intro a c x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul φ d => simp only [TensorProduct.Right.smul_tmul, smul_comm a c d]
          | add x y hx hy => simp only [smul_add, hx, hy]
        let E := awayDualEquiv A B' f
        let K := (awayLocalizedDualToTensor A B' B f).comp E.symm.toLinearMap
        let q := IsScalarTower.toAlgHom (Localization.Away f)
          (Localization.Away (algebraMap A B' f)) B
        suffices h : K (r • ψ) = q r • K ψ by
          change b • K (r • ψ) = (r • b) • K ψ
          rw [h, smul_smul]
          change (b * q r) • K ψ = (q r * b) • K ψ
          rw [mul_comm b]
        obtain ⟨⟨c, s⟩, hr⟩ := IsLocalizedModule.surj (Submonoid.powers f)
          (IsScalarTower.toAlgHom A B'
            (Localization.Away (algebraMap A B' f))).toLinearMap r
        change (s : A) • r = algebraMap B'
          (Localization.Away (algebraMap A B' f)) c at hr
        rw [← IsScalarTower.algebraMap_smul (Localization.Away f)] at hr
        apply (IsLocalization.map_units (Localization.Away f) s).smul_left_cancel.mp
        rw [← K.map_smul, ← smul_assoc, ← smul_assoc]
        have hq : q (algebraMap A (Localization.Away f) (s : A) • r) =
            algebraMap A (Localization.Away f) (s : A) • q r := map_smul q _ _
        rw [← hq, hr]
        obtain ⟨⟨φ, t⟩, hφ⟩ := IsLocalizedModule.surj (Submonoid.powers f)
          (LocalizedModule.mkLinearMap (Submonoid.powers f) (Module.Dual A B'))
          (E.symm ψ)
        change (t : A) • E.symm ψ = LocalizedModule.mk φ 1 at hφ
        rw [← IsScalarTower.algebraMap_smul (Localization.Away f)] at hφ
        have hψ := congrArg E hφ
        simp only [map_smul, LinearEquiv.apply_symm_apply] at hψ
        apply (IsLocalization.map_units (Localization.Away f) t).smul_left_cancel.mp
        rw [← K.map_smul, smul_comm (algebraMap A (Localization.Away f) (t : A)),
          smul_comm (algebraMap A (Localization.Away f) (t : A)), ← K.map_smul, hψ]
        have hE : E (LocalizedModule.mk (c • φ) 1) =
            algebraMap B' (Localization.Away (algebraMap A B' f)) c •
              E (LocalizedModule.mk φ 1) := by
          apply LinearMap.restrictScalars_injective A
          apply IsLocalizedModule.linearMap_ext (Submonoid.powers f)
            (IsScalarTower.toAlgHom A B'
              (Localization.Away (algebraMap A B' f))).toLinearMap
            (Algebra.linearMap A (Localization.Away f))
          ext x
          change E (LocalizedModule.mk (c • φ) 1)
              (algebraMap B' (Localization.Away (algebraMap A B' f)) x) =
            (algebraMap B' (Localization.Away (algebraMap A B' f)) c •
              E (LocalizedModule.mk φ 1))
                (algebraMap B' (Localization.Away (algebraMap A B' f)) x)
          rw [Algebra.DualModule.smul_apply, ← map_mul,
            awayDualEquiv_apply, awayDualEquiv_apply]
          rfl
        rw [← hE]
        change awayLocalizedDualToTensor A B' B f
            (E.symm (E (LocalizedModule.mk (c • φ) 1))) =
          q (algebraMap B' (Localization.Away (algebraMap A B' f)) c) •
            awayLocalizedDualToTensor A B' B f
              (E.symm (E (LocalizedModule.mk φ 1)))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          awayLocalizedDualToTensor_mk, awayLocalizedDualToTensor_mk,
          TensorProduct.smul_tmul, TensorProduct.Right.smul_tmul]
        congr 1
        change c • (1 : B) =
          awayFactorMap A B' B f
            (algebraMap B' (Localization.Away (algebraMap A B' f)) c) • (1 : B)
        have hc := DFunLike.congr_fun (awayFactorMap_comp A B' B f) c
        change awayFactorMap A B' B f
          (algebraMap B' (Localization.Away (algebraMap A B' f)) c) =
            algebraMap B' B c at hc
        rw [hc, Algebra.smul_def, smul_eq_mul])
    map_add' := (TensorProduct.liftAddHom _ _).map_add
    map_smul' := by
      try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
        ModuleCat.of]
      intro r x
      induction x using TensorProduct.induction_on with
      | zero => simp <;> try rfl
      | tmul φ b =>
          simp [TensorProduct.Right.smul_tmul, smul_smul, Algebra.smul_def, map_mul] <;> try rfl
      | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

set_option maxHeartbeats 800000 in
/-- Base localization canonically identifies the chosen relative dualizing `B`-modules for
`A → B' → B` and `A_f → B'_f → B`. -/
@[no_expose]
noncomputable def awayBaseIso [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B] :
    -- Local instance justification (instance diamond): this target action is induced by the
    -- source factorization through `Localization.Away f`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
      (awayFactorMap A B' B f).toAlgebra
    -- Local instance justification (instance diamond): this pins the relative action induced
    -- by the selected map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    -- Local instance justification (instance diamond): the tower uses the two selected
    -- factorization actions above.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B :=
      awayFactorMap_isScalarTower A B' B f
    -- Local instance justification (proof-local temporary data): finiteness is transported
    -- from the chosen finite model only for this localized presentation.
    -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
    RelativeDualizingModule.of A B' B h_quasiFinite h_open ≅
      RelativeDualizingModule.of (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B
          (quasiFiniteAwayBase A B h_quasiFinite f)
          (openAwayBase A B' B h_open f) :=
  -- Local instance justification (instance diamond): this target action is induced by the
  -- source factorization through `Localization.Away f`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
    (awayFactorMap A B' B f).toAlgebra
  -- Local instance justification (instance diamond): this pins the relative action induced
  -- by the selected map `A → B'`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B') f
  -- Local instance justification (instance diamond): the tower uses the two selected
  -- factorization actions above.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : IsScalarTower (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) B :=
    awayFactorMap_isScalarTower A B' B f
  -- Local instance justification (proof-local temporary data): finiteness is transported
  -- from the chosen finite model only for this localized presentation.
  -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
  letI : Module.Finite (Localization.Away f)
      (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
  { hom := ModuleCat.ofHom (awayBaseHom A B' B h_quasiFinite h_open f)
    inv := ModuleCat.ofHom (awayBaseInv A B' B h_quasiFinite h_open f)
    hom_inv_id := by
      let F : (Module.Dual A B' ⊗[B'] B) →ₗ[B]
          (Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) ⊗[
              Localization.Away (algebraMap A B' f)] B) :=
        awayBaseHom A B' B h_quasiFinite h_open f
      let G : (Module.Dual (Localization.Away f)
          (Localization.Away (algebraMap A B' f)) ⊗[
            Localization.Away (algebraMap A B' f)] B) →ₗ[B]
          (Module.Dual A B' ⊗[B'] B) :=
        awayBaseInv A B' B h_quasiFinite h_open f
      apply ModuleCat.hom_ext
      ext x
      change G (F x) = x
      try dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
      induction x using TensorProduct.induction_on (R := B') (M := Module.Dual A B')
          (N := B) with
      | zero => rw [map_zero, map_zero]
      | tmul φ b =>
          change b • awayLocalizedDualToTensor A B' B f
            ((awayDualEquiv A B' f).symm
              (awayDualEquiv A B' f (LocalizedModule.mk φ 1))) = φ ⊗ₜ[B'] b
          rw [LinearEquiv.symm_apply_apply, awayLocalizedDualToTensor_mk,
            TensorProduct.Right.smul_tmul]
          simp
      | add x y hx hy => simp only [map_add, hx, hy]
    inv_hom_id := by
      let F : (Module.Dual A B' ⊗[B'] B) →ₗ[B]
          (Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) ⊗[
              Localization.Away (algebraMap A B' f)] B) :=
        awayBaseHom A B' B h_quasiFinite h_open f
      let G : (Module.Dual (Localization.Away f)
          (Localization.Away (algebraMap A B' f)) ⊗[
            Localization.Away (algebraMap A B' f)] B) →ₗ[B]
          (Module.Dual A B' ⊗[B'] B) :=
        awayBaseInv A B' B h_quasiFinite h_open f
      let E := awayDualEquiv A B' f
      let H := awayLocalizedDualToTensor A B' B f
      letI : IsScalarTower A (Localization.Away f)
          (Module.Dual A B' ⊗[B'] B) :=
        awayLocalizedDualToTensor_isScalarTower A B' B f
      letI : IsScalarTower A (Localization.Away f)
          (Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) ⊗[
              Localization.Away (algebraMap A B' f)] B) := by
        constructor
        intro a s x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul ψ b => simp only [TensorProduct.Right.smul_tmul, smul_assoc]
        | add x y hx hy => simp only [smul_add, hx, hy]
      letI : IsScalarTower A B
          (Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) ⊗[
              Localization.Away (algebraMap A B' f)] B) := by
        constructor
        intro a b x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul ψ c => simp only [TensorProduct.Right.smul_tmul, smul_assoc]
        | add x y hx hy => simp only [smul_add, hx, hy]
      letI : IsScalarTower A B (Module.Dual A B' ⊗[B'] B) := by
        constructor
        intro a b x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul φ c => simp only [TensorProduct.Right.smul_tmul, smul_assoc]
        | add x y hx hy => simp only [smul_add, hx, hy]
      let F' := LinearMap.extendScalarsOfIsLocalization (Submonoid.powers f)
        (Localization.Away f) (F.restrictScalars A)
      let toTensor : Module.Dual (Localization.Away f)
          (Localization.Away (algebraMap A B' f)) →ₗ[Localization.Away f]
          (Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) ⊗[
              Localization.Away (algebraMap A B' f)] B) :=
        { toFun := fun ψ ↦ ψ ⊗ₜ[Localization.Away (algebraMap A B' f)] (1 : B)
          map_add' := fun ψ χ ↦ TensorProduct.add_tmul ψ χ 1
          map_smul' := by
            intro r ψ
            have hψ : algebraMap (Localization.Away f)
                (Localization.Away (algebraMap A B' f)) r • ψ = r • ψ := by
              ext x
              change ψ (algebraMap (Localization.Away f)
                (Localization.Away (algebraMap A B' f)) r * x) = r • ψ x
              simpa only [Algebra.smul_def] using ψ.map_smul r x
            rw [← hψ, TensorProduct.smul_tmul, TensorProduct.Right.smul_tmul,
              IsScalarTower.algebraMap_smul]
            rfl }
      have hFH : F'.comp H = toTensor.comp E.toLinearMap := by
        apply LinearMap.restrictScalars_injective A
        letI := isLocalizedModule_id (Submonoid.powers f)
          (Module.Dual (Localization.Away f)
            (Localization.Away (algebraMap A B' f)) ⊗[
              Localization.Away (algebraMap A B' f)] B) (Localization.Away f)
        apply IsLocalizedModule.linearMap_ext (Submonoid.powers f)
          (LocalizedModule.mkLinearMap (Submonoid.powers f) (Module.Dual A B'))
          (LinearMap.id : _ →ₗ[A] _)
        ext φ
        change F (H (LocalizedModule.mk φ 1)) =
          E (LocalizedModule.mk φ 1) ⊗ₜ[Localization.Away (algebraMap A B' f)] (1 : B)
        rw [awayLocalizedDualToTensor_mk]
        rfl
      apply ModuleCat.hom_ext
      ext x
      change F (G x) = x
      try dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul ψ b =>
          change F (b • H (E.symm ψ)) = ψ ⊗ₜ[_] b
          rw [map_smul]
          have h := DFunLike.congr_fun hFH (E.symm ψ)
          change F (H (E.symm ψ)) = E (E.symm ψ) ⊗ₜ[_] (1 : B) at h
          rw [h, LinearEquiv.apply_symm_apply, TensorProduct.Right.smul_tmul]
          simp
      | add x y hx hy => simp only [map_add, hx, hy] }

/-- The forward base-localization isomorphism acts on pure tensors by localizing the functional
and retaining its `B`-coefficient. -/
theorem awayBaseIso_hom_tmul [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B]
    (φ : Module.Dual A B') (b : B) :
    -- Local instance justification (instance diamond): this target action is induced by the
    -- source factorization through `Localization.Away f`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
      (awayFactorMap A B' B f).toAlgebra
    -- Local instance justification (instance diamond): this pins the relative action induced
    -- by the selected map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    -- Local instance justification (instance diamond): the tower uses the two selected
    -- factorization actions above.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B :=
      awayFactorMap_isScalarTower A B' B f
    -- Local instance justification (proof-local temporary data): finiteness is transported
    -- from the chosen finite model only for this localized presentation.
    -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
    (awayBaseIso A B' B h_quasiFinite h_open f).hom (φ ⊗ₜ[B'] b) =
      awayDualEquiv A B' f (LocalizedModule.mk φ 1) ⊗ₜ[
        Localization.Away (algebraMap A B' f)] b := by
  change awayBaseHom A B' B h_quasiFinite h_open f (φ ⊗ₜ[B'] b) = _
  simp [awayBaseHom, TensorProduct.liftAddHom_tmul]

/-- The explicit inverse base-localization comparison recovers every pure tensor
from its localized functional and unchanged target coefficient. -/
theorem awayBaseIso_inv_tmul [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B]
    (φ : Module.Dual A B') (b : B) :
    -- Local instance justification (instance diamond): this target action is induced by the
    -- source factorization through `Localization.Away f`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away (algebraMap A B' f)) B :=
      (awayFactorMap A B' B f).toAlgebra
    -- Local instance justification (instance diamond): this pins the relative action induced
    -- by the selected map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    -- Local instance justification (instance diamond): the tower uses the two selected
    -- factorization actions above.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B :=
      awayFactorMap_isScalarTower A B' B f
    -- Local instance justification (proof-local temporary data): finiteness is transported
    -- from the chosen finite model only for this localized presentation.
    -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
    (awayBaseIso A B' B h_quasiFinite h_open f).inv
        (awayDualEquiv A B' f (LocalizedModule.mk φ 1) ⊗ₜ[
          Localization.Away (algebraMap A B' f)] b) =
      (φ ⊗ₜ[B'] b : RelativeDualizingModule.of A B' B h_quasiFinite h_open) := by
  rw [← awayBaseIso_hom_tmul A B' B h_quasiFinite h_open f φ b]
  exact (awayBaseIso A B' B h_quasiFinite h_open f).toLinearEquiv.symm_apply_apply _

/-- The forward target-localization comparison sends a localized tensor to the tensor obtained
by localizing its `B`-coefficient. -/
private noncomputable def awayTargetHom [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (g : B) :
    LocalizedModule.Away g
        (RelativeDualizingModule.of A B' B h_quasiFinite h_open) →ₗ[
          Localization.Away g]
      RelativeDualizingModule.of A B' (Localization.Away g)
        (quasiFiniteAwayTarget A B h_quasiFinite g)
        (openAwayTarget B' B h_open g) :=
  let numerator :
      RelativeDualizingModule.of A B' B h_quasiFinite h_open →ₗ[B]
        RelativeDualizingModule.of A B' (Localization.Away g)
          (quasiFiniteAwayTarget A B h_quasiFinite g)
          (openAwayTarget B' B h_open g) :=
    { toFun := TensorProduct.liftAddHom
        ({ toFun := fun φ ↦
            { toFun := fun b ↦
                φ ⊗ₜ[B'] algebraMap B (Localization.Away g) b
              map_zero' := by
                try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                  ModuleCat.of]
                simp [LocalizedModule.zero_mk] <;> try rfl
              map_add' := by
                try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                  ModuleCat.of]
                intros
                simp [TensorProduct.tmul_add, add_smul] <;> try rfl }
           map_zero' := by
             try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
               ModuleCat.of]
             ext
             simp <;> try rfl
           map_add' := by
             try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
               ModuleCat.of]
             intros
             ext
             simp [TensorProduct.add_tmul, smul_add, ← LocalizedModule.mkLinearMap_apply] <;> try rfl } :
          Module.Dual A B' →+
            (B →+ RelativeDualizingModule.of A B' (Localization.Away g)
              (quasiFiniteAwayTarget A B h_quasiFinite g)
              (openAwayTarget B' B h_open g)))
        (fun r φ b ↦ by
          change (r • φ) ⊗ₜ[B'] algebraMap B (Localization.Away g) b =
            φ ⊗ₜ[B'] algebraMap B (Localization.Away g) (r • b)
          rw [TensorProduct.smul_tmul]
          simp [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] <;> try rfl)
      map_add' := (TensorProduct.liftAddHom _ _).map_add
      map_smul' := by
        try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
          ModuleCat.of]
        intro r x
        induction x using TensorProduct.induction_on with
        | zero => simp <;> try rfl
        | tmul φ b =>
            simp [TensorProduct.Right.smul_tmul, smul_smul, Algebra.smul_def, map_mul] <;> try rfl
        | add x y hx hy =>
            simp only [smul_add, map_add, hx, hy]
            exact (smul_add (M := B) (A := RelativeDualizingModule.of A B'
              (Localization.Away g) (quasiFiniteAwayTarget A B h_quasiFinite g)
                (openAwayTarget B' B h_open g)) r _ _).symm }
  LinearMap.extendScalarsOfIsLocalization (Submonoid.powers g)
    (Localization.Away g)
      (LocalizedModule.lift (Submonoid.powers g) numerator (fun s ↦
        Eq.mp
          (congrArg IsUnit
            ((Algebra.lsmul B (A := Localization.Away g) B
                (RelativeDualizingModule.of A B' (Localization.Away g)
                  (quasiFiniteAwayTarget A B h_quasiFinite g)
                  (openAwayTarget B' B h_open g))).commutes s))
          ((IsLocalization.map_units (Localization.Away g) s).map
            (Algebra.lsmul B (A := Localization.Away g) B
                (RelativeDualizingModule.of A B' (Localization.Away g)
                  (quasiFiniteAwayTarget A B h_quasiFinite g)
                  (openAwayTarget B' B h_open g))))))

/-- The inverse target-localization comparison tensors a functional with a localized
coefficient and regards the result as a localized tensor. -/
private noncomputable def awayTargetInv [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (g : B) :
    RelativeDualizingModule.of A B' (Localization.Away g)
        (quasiFiniteAwayTarget A B h_quasiFinite g)
        (openAwayTarget B' B h_open g) →ₗ[Localization.Away g]
      LocalizedModule.Away g
        (RelativeDualizingModule.of A B' B h_quasiFinite h_open) :=
  { toFun := TensorProduct.liftAddHom
      ({ toFun := fun φ ↦
          { toFun := fun b ↦ b •
                LocalizedModule.mk (φ ⊗ₜ[B'] (1 : B)) 1
            map_zero' := by
              try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                ModuleCat.of]
              simp [LocalizedModule.zero_mk] <;> try rfl
            map_add' := by
              try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
                ModuleCat.of]
              intros
              simp [TensorProduct.tmul_add, add_smul] <;> try rfl }
         map_zero' := by
           try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
             ModuleCat.of]
           ext
           simp <;> try rfl
         map_add' := by
           try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
             ModuleCat.of]
           intros
           ext
           simp [TensorProduct.add_tmul, smul_add, ← LocalizedModule.mkLinearMap_apply] <;> try rfl } :
        Module.Dual A B' →+
          (Localization.Away g →+
            LocalizedModule.Away g
              (RelativeDualizingModule.of A B' B h_quasiFinite h_open)))
      (fun r φ b ↦ by
        change b • LocalizedModule.mk ((r • φ) ⊗ₜ[B'] (1 : B))
            (1 : Submonoid.powers g) =
          (r • b) • LocalizedModule.mk (φ ⊗ₜ[B'] (1 : B)) (1 : Submonoid.powers g)
        rw [TensorProduct.smul_tmul]
        have h : φ ⊗ₜ[B'] (r • (1 : B)) =
            algebraMap B' B r • (φ ⊗ₜ[B'] (1 : B)) := by
          rw [TensorProduct.Right.smul_tmul]
          simp [Algebra.smul_def] <;> try rfl
        rw [h, ← LocalizedModule.smul'_mk (algebraMap B' B r)
          (φ ⊗ₜ[B'] (1 : B)) (1 : Submonoid.powers g)]
        rw [← IsScalarTower.algebraMap_smul (Localization.Away g) (algebraMap B' B r)
          (LocalizedModule.mk (φ ⊗ₜ[B'] (1 : B)) (1 : Submonoid.powers g) :
            LocalizedModule.Away g (Module.Dual A B' ⊗[B'] B))]
        rw [← mul_smul]
        congr 1
        exact (mul_comm b (algebraMap B (Localization.Away g) (algebraMap B' B r))).trans
          ((IsScalarTower.algebraMap_smul (Localization.Away g) (algebraMap B' B r) b).trans
            (IsScalarTower.algebraMap_smul B r b)))
    map_add' := (TensorProduct.liftAddHom _ _).map_add
    map_smul' := by
      try dsimp +instances only [RelativeDualizingModule.of, DualModule.of,
        ModuleCat.of]
      intro r x
      induction x using TensorProduct.induction_on with
      | zero => simp <;> try rfl
      | tmul φ b =>
          simp [TensorProduct.Right.smul_tmul, smul_smul, Algebra.smul_def, map_mul] <;> try rfl
      | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

/-- Localizing the chosen relative dualizing module at `g : B` canonically gives the
chosen relative dualizing module of `A → Localization.Away g`. -/
@[no_expose]
noncomputable def awayTargetIso [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (g : B) :
    ModuleCat.of (Localization.Away g)
        (LocalizedModule.Away g
          (RelativeDualizingModule.of A B' B h_quasiFinite h_open)) ≅
      RelativeDualizingModule.of A B' (Localization.Away g)
        (quasiFiniteAwayTarget A B h_quasiFinite g)
        (openAwayTarget B' B h_open g) :=
  { hom := ModuleCat.ofHom
      (awayTargetHom A B' B h_quasiFinite h_open g)
    inv := ModuleCat.ofHom
      (awayTargetInv A B' B h_quasiFinite h_open g)
    hom_inv_id := by
      let F : LocalizedModule.Away g (Module.Dual A B' ⊗[B'] B) →ₗ[Localization.Away g]
          (Module.Dual A B' ⊗[B'] Localization.Away g) :=
        awayTargetHom A B' B h_quasiFinite h_open g
      let G : (Module.Dual A B' ⊗[B'] Localization.Away g) →ₗ[Localization.Away g]
          LocalizedModule.Away g (Module.Dual A B' ⊗[B'] B) :=
        awayTargetInv A B' B h_quasiFinite h_open g
      apply ModuleCat.hom_ext
      apply LinearMap.restrictScalars_injective B
      apply IsLocalizedModule.linearMap_ext (Submonoid.powers g)
        (LocalizedModule.mkLinearMap (Submonoid.powers g) (Module.Dual A B' ⊗[B'] B))
        (LocalizedModule.mkLinearMap (Submonoid.powers g) (Module.Dual A B' ⊗[B'] B))
      ext x
      change G (F (LocalizedModule.mk x 1)) = LocalizedModule.mk x 1
      try dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
      induction x using TensorProduct.induction_on (R := B') (M := Module.Dual A B')
          (N := B) with
      | zero => rw [LocalizedModule.zero_mk, map_zero, map_zero]
      | tmul φ b =>
          have hF : F (LocalizedModule.mk (φ ⊗ₜ[B'] b) 1) =
              φ ⊗ₜ[B'] algebraMap B (Localization.Away g) b := by
            change awayTargetHom A B' B h_quasiFinite h_open g
              (LocalizedModule.mk (φ ⊗ₜ[B'] b) 1) = _
            simp [awayTargetHom, TensorProduct.liftAddHom_tmul]
          rw [hF]
          change algebraMap B (Localization.Away g) b •
            LocalizedModule.mk (φ ⊗ₜ[B'] (1 : B)) (1 : Submonoid.powers g) =
              LocalizedModule.mk (φ ⊗ₜ[B'] b) 1
          rw [IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk,
            TensorProduct.Right.smul_tmul]
          simp
      | add x y hx hy =>
          have h : LocalizedModule.mk (x + y) (1 : Submonoid.powers g) =
              LocalizedModule.mk x 1 + LocalizedModule.mk y 1 :=
            (LocalizedModule.mkLinearMap (Submonoid.powers g)
              (Module.Dual A B' ⊗[B'] B)).map_add x y
          rw [h, map_add, map_add, hx, hy]
    inv_hom_id := by
      let F : LocalizedModule.Away g (Module.Dual A B' ⊗[B'] B) →ₗ[Localization.Away g]
          (Module.Dual A B' ⊗[B'] Localization.Away g) :=
        awayTargetHom A B' B h_quasiFinite h_open g
      let G : (Module.Dual A B' ⊗[B'] Localization.Away g) →ₗ[Localization.Away g]
          LocalizedModule.Away g (Module.Dual A B' ⊗[B'] B) :=
        awayTargetInv A B' B h_quasiFinite h_open g
      apply ModuleCat.hom_ext
      ext x
      change F (G x) = x
      try dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
      induction x using TensorProduct.induction_on (R := B') (M := Module.Dual A B')
          (N := Localization.Away g) with
      | zero => rw [map_zero, map_zero]
      | tmul φ b =>
          change F (b • LocalizedModule.mk (φ ⊗ₜ[B'] (1 : B)) 1) = φ ⊗ₜ[B'] b
          rw [map_smul]
          have hF : F (LocalizedModule.mk (φ ⊗ₜ[B'] (1 : B)) 1) =
              φ ⊗ₜ[B'] algebraMap B (Localization.Away g) 1 := by
            change awayTargetHom A B' B h_quasiFinite h_open g
              (LocalizedModule.mk (φ ⊗ₜ[B'] (1 : B)) 1) = _
            simp [awayTargetHom, TensorProduct.liftAddHom_tmul]
          rw [hF, map_one, TensorProduct.Right.smul_tmul]
          simp
      | add x y hx hy => simp only [map_add, hx, hy] }

/-- The target-localization isomorphism sends a localized pure tensor to the same functional
tensored with the localized coefficient. -/
theorem awayTargetIso_hom_mk [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (g : B) (φ : Module.Dual A B') (b : B) :
    (awayTargetIso A B' B h_quasiFinite h_open g).hom
        (LocalizedModule.mk (φ ⊗ₜ[B'] b) 1) =
      φ ⊗ₜ[B'] algebraMap B (Localization.Away g) b := by
  change awayTargetHom A B' B h_quasiFinite h_open g
      (LocalizedModule.mk (φ ⊗ₜ[B'] b) 1) = _
  simp [awayTargetHom, TensorProduct.liftAddHom_tmul]

/-- Simultaneous localization of the source and target canonically identifies the localized
relative dualizing module with the relative dualizing module of the localized map. -/
noncomputable def awayIso [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) :
    -- Local instance justification (instance diamond): this is the relative localization
    -- action induced by the fixed map `A → B`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B) f
    -- Local instance justification (instance diamond): the tower belongs to the selected
    -- relative localization action on `Localization.Away (algebraMap A B f)`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower A (Localization.Away f)
        (Localization.Away (algebraMap A B f)) :=
      awayMap_scalarTower A B f
    let h_quasiFiniteTarget :=
      quasiFiniteAwayTarget A B h_quasiFinite (algebraMap A B f)
    let h_openTarget :=
      openAwayTarget B' B h_open (algebraMap A B f)
    -- Local instance justification (instance diamond): this target action is induced by the
    -- localized chosen-model factorization.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away (algebraMap A B' f))
        (Localization.Away (algebraMap A B f)) :=
      (awayFactorMap A B' (Localization.Away (algebraMap A B f)) f).toAlgebra
    -- Local instance justification (instance diamond): this is the action induced by the
    -- fixed chosen-model map `A → B'`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B') f
    -- Local instance justification (instance diamond): the tower uses the two selected
    -- localization actions above.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B' f))
        (Localization.Away (algebraMap A B f)) :=
      awayFactorMap_isScalarTower A B'
        (Localization.Away (algebraMap A B f)) f
    -- Local instance justification (proof-local temporary data): finiteness is transported
    -- from the chosen finite model for this localized presentation.
    -- Local instance justification (proof-local temporary data): this transported finiteness data is needed only for the localized comparison.
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) := finiteAwayBase A B' f
    RelativeDualizingModule.of (Localization.Away f)
        (Localization.Away (algebraMap A B' f))
        (Localization.Away (algebraMap A B f))
          (quasiFiniteAwayBase A
            (Localization.Away (algebraMap A B f)) h_quasiFiniteTarget f)
          (openAwayBase A B' (Localization.Away (algebraMap A B f))
            h_openTarget f) ≅
      ModuleCat.of (Localization.Away (algebraMap A B f))
        (LocalizedModule.Away (algebraMap A B f)
          (RelativeDualizingModule.of A B' B h_quasiFinite h_open)) :=
  -- Local instance justification (instance diamond): this is the relative localization
  -- action induced by the fixed map `A → B`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B) f
  -- Local instance justification (instance diamond): the tower belongs to the selected
  -- relative localization action on `Localization.Away (algebraMap A B f)`.
  -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
  letI : IsScalarTower A (Localization.Away f)
      (Localization.Away (algebraMap A B f)) :=
    awayMap_scalarTower A B f
  let h_quasiFiniteTarget :=
    quasiFiniteAwayTarget A B h_quasiFinite (algebraMap A B f)
  let h_openTarget :=
    openAwayTarget B' B h_open (algebraMap A B f)
  (awayBaseIso A B' (Localization.Away (algebraMap A B f))
      h_quasiFiniteTarget h_openTarget f).symm ≪≫
    (awayTargetIso A B' B h_quasiFinite h_open
      (algebraMap A B f)).symm

/-- The simultaneous localization comparison is the source-localization comparison followed
by the inverse target-localization comparison. -/
theorem awayIso_eq [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) :
    -- Local instance justification (instance diamond): this is the relative localization
    -- action induced by the fixed map `A → B`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B) f
    -- Local instance justification (instance diamond): the tower belongs to the selected
    -- relative localization action on `Localization.Away (algebraMap A B f)`.
    -- Local instance justification (instance diamond): this localized action is selected locally because competing scalar actions exist.
    letI : IsScalarTower A (Localization.Away f)
        (Localization.Away (algebraMap A B f)) :=
      awayMap_scalarTower A B f
    let h_quasiFiniteTarget :=
      quasiFiniteAwayTarget A B h_quasiFinite (algebraMap A B f)
    let h_openTarget :=
      openAwayTarget B' B h_open (algebraMap A B f)
    awayIso A B' B h_quasiFinite h_open f =
      (awayBaseIso A B' (Localization.Away (algebraMap A B f))
        h_quasiFiniteTarget h_openTarget f).symm ≪≫
        (awayTargetIso A B' B h_quasiFinite h_open
          (algebraMap A B f)).symm := by
  rfl


section RefinementNaturality

variable (B₀ B₁ : Type v) [CommRing B₀] [CommRing B₁]
variable [Algebra A B₀] [Algebra B₀ B] [IsScalarTower A B₀ B]
variable [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]

/-- The comparison of finite/open models commutes with target localization, on every
fraction. Consequently the target-localization isomorphism descends through the
choice-independent common-refinement identifications of 0BT1. -/
theorem awayTargetIso_comparison [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_inj : Function.Injective (algebraMap B₁ B))
    (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B)
    (g : B)
    (h_inj_g : Function.Injective
      ((algebraMap B (Localization.Away g)).comp (algebraMap B₁ B)))
    (x : RelativeDualizingModule.of A B₁ B h_quasiFinite h_open₁)
    (s : Submonoid.powers g) :
    comparison A B₀ B₁ (Localization.Away g)
        (quasiFiniteAwayTarget A B h_quasiFinite g)
        (openAwayTarget B₀ B h_open₀ g) (openAwayTarget B₁ B h_open₁ g) h_inj_g i
        (by
          ext b
          exact congrArg (algebraMap B (Localization.Away g))
            (RingHom.congr_fun h_triangle b))
        ((awayTargetIso A B₁ B h_quasiFinite h_open₁ g).hom
          (LocalizedModule.mk x s)) =
      (awayTargetIso A B₀ B h_quasiFinite h_open₀ g).hom
        (LocalizedModule.mk
          (comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle x) s) := by
  let C := comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle
  let Cg := comparison A B₀ B₁ (Localization.Away g)
    (quasiFiniteAwayTarget A B h_quasiFinite g)
    (openAwayTarget B₀ B h_open₀ g) (openAwayTarget B₁ B h_open₁ g) h_inj_g i
    (by
      ext b
      exact congrArg (algebraMap B (Localization.Away g))
        (RingHom.congr_fun h_triangle b))
  let F := (awayTargetIso A B₁ B h_quasiFinite h_open₁ g).hom
  let G := (awayTargetIso A B₀ B h_quasiFinite h_open₀ g).hom
  change Cg (F (LocalizedModule.mk x s)) = G (LocalizedModule.mk (C x) s)
  have h : ∀ y, Cg (F (LocalizedModule.mk y 1)) = G (LocalizedModule.mk (C y) 1) := by
    intro y
    dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul l b =>
        change Cg ((awayTargetIso A B₁ B h_quasiFinite h_open₁ g).hom
          (LocalizedModule.mk (l ⊗ₜ[B₁] b) 1)) =
          (awayTargetIso A B₀ B h_quasiFinite h_open₀ g).hom
            (LocalizedModule.mk ((l.comp i.toLinearMap) ⊗ₜ[B₀] b) 1)
        rw [awayTargetIso_hom_mk, awayTargetIso_hom_mk]
        rfl
    | add y z hy hz =>
        rw [show LocalizedModule.mk (y + z) (1 : Submonoid.powers g) =
          LocalizedModule.mk y 1 + LocalizedModule.mk z 1 from
            (LocalizedModule.mkLinearMap (Submonoid.powers g) _).map_add y z]
        simp only [map_add, hy, hz]
        rw [← map_add, ← LocalizedModule.mkLinearMap_apply,
          ← LocalizedModule.mkLinearMap_apply, ← map_add]
        rfl
  have hx : LocalizedModule.mk x s =
      Localization.mk (1 : B) s • LocalizedModule.mk x 1 := by
    rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
  have hy : LocalizedModule.mk (C x) s =
      Localization.mk (1 : B) s • LocalizedModule.mk (C x) 1 := by
    rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
  rw [hx, hy, map_smul, map_smul, map_smul, h]

/-- Base localization commutes with refinement. The localized algebra map is specified by
its values on the original finite model, rather than by an arbitrary module isomorphism.
Together with target naturality and `awayIso_eq`, this also controls simultaneous
localization, independently of the finite/open presentation. -/
theorem awayBaseIso_comparison [IsNoetherianRing A] [IsNoetherianRing B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_inj : Function.Injective (algebraMap B₁ B))
    (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B)
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B]
    (h_inj_f : Function.Injective (awayFactorMap A B₁ B f))
    (x : RelativeDualizingModule.of A B₁ B h_quasiFinite h_open₁) :
    -- These actions are fixed by the localization maps; none is a global instance.
    letI : Algebra (Localization.Away (algebraMap A B₀ f)) B :=
      (awayFactorMap A B₀ B f).toAlgebra
    letI : Algebra (Localization.Away (algebraMap A B₁ f)) B :=
      (awayFactorMap A B₁ B f).toAlgebra
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B₀ f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B₀) f
    letI : Algebra (Localization.Away f)
        (Localization.Away (algebraMap A B₁ f)) :=
      Localization.Away.Relative.mapAlgebra (algebraMap A B₁) f
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B₀ f)) B :=
      awayFactorMap_isScalarTower A B₀ B f
    letI : IsScalarTower (Localization.Away f)
        (Localization.Away (algebraMap A B₁ f)) B :=
      awayFactorMap_isScalarTower A B₁ B f
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B₀ f)) := finiteAwayBase A B₀ f
    letI : Module.Finite (Localization.Away f)
        (Localization.Away (algebraMap A B₁ f)) := finiteAwayBase A B₁ f
    ∀ (i_f : Localization.Away (algebraMap A B₀ f) →ₐ[Localization.Away f]
        Localization.Away (algebraMap A B₁ f)),
      (∀ b : B₀, i_f (algebraMap B₀ (Localization.Away (algebraMap A B₀ f)) b) =
        algebraMap B₁ (Localization.Away (algebraMap A B₁ f)) (i b)) →
      ∀ (h_triangle_f : (awayFactorMap A B₁ B f).comp i_f.toRingHom =
        awayFactorMap A B₀ B f),
      comparison (Localization.Away f)
          (Localization.Away (algebraMap A B₀ f))
          (Localization.Away (algebraMap A B₁ f)) B
          (quasiFiniteAwayBase A B h_quasiFinite f)
          (openAwayBase A B₀ B h_open₀ f) (openAwayBase A B₁ B h_open₁ f)
          h_inj_f i_f h_triangle_f
          ((awayBaseIso A B₁ B h_quasiFinite h_open₁ f).hom x) =
        (awayBaseIso A B₀ B h_quasiFinite h_open₀ f).hom
          (comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle x) := by
  letI : Algebra (Localization.Away (algebraMap A B₀ f)) B :=
    (awayFactorMap A B₀ B f).toAlgebra
  letI : Algebra (Localization.Away (algebraMap A B₁ f)) B :=
    (awayFactorMap A B₁ B f).toAlgebra
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B₀ f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B₀) f
  letI : Algebra (Localization.Away f)
      (Localization.Away (algebraMap A B₁ f)) :=
    Localization.Away.Relative.mapAlgebra (algebraMap A B₁) f
  letI : IsScalarTower (Localization.Away f)
      (Localization.Away (algebraMap A B₀ f)) B :=
    awayFactorMap_isScalarTower A B₀ B f
  letI : IsScalarTower (Localization.Away f)
      (Localization.Away (algebraMap A B₁ f)) B :=
    awayFactorMap_isScalarTower A B₁ B f
  letI : Module.Finite (Localization.Away f)
      (Localization.Away (algebraMap A B₀ f)) := finiteAwayBase A B₀ f
  letI : Module.Finite (Localization.Away f)
      (Localization.Away (algebraMap A B₁ f)) := finiteAwayBase A B₁ f
  intro i_f hi h_triangle_f
  letI : IsScalarTower A B₀ (Localization.Away (algebraMap A B₀ f)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A (Localization.Away f)
      (Localization.Away (algebraMap A B₀ f)) :=
    awayMap_scalarTower A B₀ f
  have hd (l : Module.Dual A B₁) :
      (awayDualEquiv A B₁ f (LocalizedModule.mk l 1)).comp i_f.toLinearMap =
        awayDualEquiv A B₀ f (LocalizedModule.mk (l.comp i.toLinearMap) 1) := by
    apply LinearMap.restrictScalars_injective A
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers f)
      (IsScalarTower.toAlgHom A B₀ (Localization.Away (algebraMap A B₀ f))).toLinearMap
      (Algebra.linearMap A (Localization.Away f))
    ext c
    change awayDualEquiv A B₁ f (LocalizedModule.mk l 1)
      (i_f (algebraMap B₀ (Localization.Away (algebraMap A B₀ f)) c)) =
        awayDualEquiv A B₀ f (LocalizedModule.mk (l.comp i.toLinearMap) 1)
          (algebraMap B₀ (Localization.Away (algebraMap A B₀ f)) c)
    rw [hi, awayDualEquiv_apply, awayDualEquiv_apply]
    rfl
  dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
  induction x using TensorProduct.induction_on (R := B₁) (M := Module.Dual A B₁) (N := B) with
  | zero => simp
  | tmul l b =>
      change ((awayDualEquiv A B₁ f (LocalizedModule.mk l 1)).comp i_f.toLinearMap)
          ⊗ₜ[Localization.Away (algebraMap A B₀ f)] b =
        awayDualEquiv A B₀ f (LocalizedModule.mk (l.comp i.toLinearMap) 1)
          ⊗ₜ[Localization.Away (algebraMap A B₀ f)] b
      rw [hd]
  | add y z hy hz => simp only [map_add, hy, hz]

end RefinementNaturality


/-! ## Target restriction with an arbitrary localization model -/

section TargetTensorRestriction

variable {C T D : Type u} [CommRing C] [CommRing T] [CommRing D]
variable [Algebra C T] [Algebra T D] [Algebra C D] [IsScalarTower C T D]
variable (N : Type v) [AddCommGroup N] [Module C N]

/-- Tensor commutation with the scalar action on the ring factor. -/
noncomputable def targetTensorComm : (N ⊗[C] T) ≃ₗ[T] (T ⊗[C] N) where
  __ := (_root_.TensorProduct.comm C N T).toAddEquiv
  map_smul' r x := by
    change (_root_.TensorProduct.comm C N T) (r • x) =
      r • (_root_.TensorProduct.comm C N T) x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul n t => rfl
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The same tensor commutation over a smaller ring of scalars. -/
noncomputable def targetTensorCommRestricted : (N ⊗[C] D) ≃ₗ[T] (D ⊗[C] N) where
  __ := (_root_.TensorProduct.comm C N D).toAddEquiv
  map_smul' r x := by
    change (_root_.TensorProduct.comm C N D) (r • x) =
      r • (_root_.TensorProduct.comm C N D) x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul n t => rfl
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Extension on the target factor, retaining the original scalar ring. -/
noncomputable def targetTensorMap : (N ⊗[C] T) →ₗ[T] (N ⊗[C] D) :=
  (targetTensorCommRestricted (C := C) (T := T) (D := D) N).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.AlgebraTensorModule.rTensor C N (Algebra.linearMap T D) ∘ₗ
      (targetTensorComm (C := C) (T := T) N).toLinearMap

@[simp] theorem targetTensorMap_tmul (n : N) (t : T) :
    targetTensorMap (C := C) (T := T) (D := D) N (n ⊗ₜ[C] t) =
      n ⊗ₜ[C] algebraMap T D t := rfl

/-- The target-factor map is semilinear for the target ring homomorphism. -/
theorem targetTensorMap_smul (r : T) (x : N ⊗[C] T) :
    targetTensorMap (C := C) (T := T) (D := D) N (r • x) =
      algebraMap T D r • targetTensorMap (C := C) (T := T) (D := D) N x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul n t =>
      change n ⊗ₜ[C] algebraMap T D (r * t) =
        n ⊗ₜ[C] (algebraMap T D r * algebraMap T D t)
      rw [map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Target restriction is module localization whenever its ring map is localization.
No finiteness or flatness hypothesis on `N` is needed. -/
theorem targetTensorMap_isLocalized (S : Submonoid T) [IsLocalization S D] :
    IsLocalizedModule S (targetTensorMap (C := C) (T := T) (D := D) N) := by
  letI : IsLocalizedModule S (Algebra.linearMap T D) := inferInstance
  letI : IsLocalizedModule S
      (_root_.TensorProduct.AlgebraTensorModule.rTensor C N (Algebra.linearMap T D)) := inferInstance
  letI := IsLocalizedModule.of_linearEquiv_right S
    (_root_.TensorProduct.AlgebraTensorModule.rTensor C N (Algebra.linearMap T D))
    (targetTensorComm (C := C) (T := T) N)
  exact IsLocalizedModule.of_linearEquiv S _
    (targetTensorCommRestricted (C := C) (T := T) (D := D) N).symm

end TargetTensorRestriction

end Algebra.RelativeDualizingModule
