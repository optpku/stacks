module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Restriction

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- Restriction along an open immersion is strong monoidal via its comparison with pullback. -/
@[implicit_reducible]
noncomputable def restrictionMonoidal : (restrictFunctor f).Monoidal :=
  Functor.Monoidal.transport (restrictFunctorIsoPullback f).symm

/-- Open-immersion restriction carries the canonical transported monoidal structure. -/
noncomputable instance instRestrictionMonoidal : (restrictFunctor f).Monoidal :=
  restrictionMonoidal f

/-- The canonical restriction/pullback comparison preserves the unit, forward direction. -/
theorem restrictFunctorIsoPullback_ε :
    Functor.LaxMonoidal.ε (restrictFunctor f) ≫
      (restrictFunctorIsoPullback f).hom.app (𝟙_ Y.Modules) =
        (pullbackUnitIso f).inv := by
  change ((pullbackUnitIso f).inv ≫
    (restrictFunctorIsoPullback f).inv.app _) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Iso.symm_symm_eq, Iso.app_hom]

/-- The same unit square in the inverse direction. -/
theorem restrictFunctorIsoPullback_inv_ε :
    (pullbackUnitIso f).inv ≫ (restrictFunctorIsoPullback f).inv.app (𝟙_ Y.Modules) =
      Functor.LaxMonoidal.ε (restrictFunctor f) := by
  rfl

/-- The canonical restriction/pullback comparison preserves tensor products. -/
theorem restrictFunctorIsoPullback_μ (M N : Y.Modules) :
    Functor.LaxMonoidal.μ (restrictFunctor f) M N ≫
      (restrictFunctorIsoPullback f).hom.app (M ⊗ N) =
    ((restrictFunctorIsoPullback f).hom.app M ⊗ₘ
      (restrictFunctorIsoPullback f).hom.app N) ≫ (pullbackTensorIso f M N).inv := by
  change (((_ ⊗ₘ _) ≫ (pullbackTensorIso f M N).inv) ≫
    (restrictFunctorIsoPullback f).inv.app _) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Iso.symm_symm_eq, Iso.app_hom]

/-- The tensor square in the inverse direction. -/
theorem restrictFunctorIsoPullback_inv_μ (M N : Y.Modules) :
    (pullbackTensorIso f M N).inv ≫ (restrictFunctorIsoPullback f).inv.app (M ⊗ N) =
    ((restrictFunctorIsoPullback f).inv.app M ⊗ₘ
      (restrictFunctorIsoPullback f).inv.app N) ≫
        Functor.LaxMonoidal.μ (restrictFunctor f) M N := by
  change _ = (_ ⊗ₘ _) ≫ (((_ ⊗ₘ _) ≫
    (pullbackTensorIso f M N).inv) ≫ (restrictFunctorIsoPullback f).inv.app _)
  simp only [Iso.symm_symm_eq, Iso.app_hom]
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]

/-- The forward unit square evaluated on a native ring section of any source open. -/
theorem restrictFunctorIsoPullback_ε_app (U : X.Opens)
    (r : X.sheaf.obj.obj (Opposite.op U)) :
    ((restrictFunctorIsoPullback f).hom.app (𝟙_ Y.Modules)).val.app (Opposite.op U)
      ((Functor.LaxMonoidal.ε (restrictFunctor f)).val.app (Opposite.op U)
        ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom.val.app (Opposite.op U) r)) =
    (pullbackUnitIso f).inv.val.app (Opposite.op U)
      ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom.val.app (Opposite.op U) r) := by
  exact congrArg (fun k ↦ k.val.app (Opposite.op U)
    ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom.val.app (Opposite.op U) r))
    (restrictFunctorIsoPullback_ε f)

/-- The tensor square evaluated on arbitrary native pure tensor sections. -/
theorem restrictFunctorIsoPullback_μ_tensorSection (M N : Y.Modules) (U : X.Opens)
    (x : ((restrictFunctor f).obj M).val.obj (Opposite.op U))
    (y : ((restrictFunctor f).obj N).val.obj (Opposite.op U)) :
    ((restrictFunctorIsoPullback f).hom.app (M ⊗ N)).val.app (Opposite.op U)
      ((Functor.LaxMonoidal.μ (restrictFunctor f) M N).val.app (Opposite.op U)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) x y)) =
    (pullbackTensorIso f M N).inv.val.app (Opposite.op U)
      (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U)
        (((restrictFunctorIsoPullback f).hom.app M).val.app (Opposite.op U) x)
        (((restrictFunctorIsoPullback f).hom.app N).val.app (Opposite.op U) y)) := by
  have h := congrArg (fun k ↦ k.val.app (Opposite.op U)
    (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) x y))
    (restrictFunctorIsoPullback_μ f M N)
  change ((restrictFunctorIsoPullback f).hom.app (M ⊗ N)).val.app (Opposite.op U)
      ((Functor.LaxMonoidal.μ (restrictFunctor f) M N).val.app (Opposite.op U)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) x y)) =
    (pullbackTensorIso f M N).inv.val.app (Opposite.op U)
      ((((restrictFunctorIsoPullback f).hom.app M ⊗ₘ
        (restrictFunctorIsoPullback f).hom.app N).val.app (Opposite.op U))
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) x y)) at h
  exact h.trans (congrArg
    (fun z ↦ (pullbackTensorIso f M N).inv.val.app (Opposite.op U) z)
    (SheafOfModules.RingedSite.tensorSection_naturality X.sheaf
      ((restrictFunctorIsoPullback f).hom.app M)
      ((restrictFunctorIsoPullback f).hom.app N) (Opposite.op U) x y))

/-- The transported restriction tensorator on sections of the image open.
The two inputs use the native restriction identifications; their scalar actions are
transported along the same `f.appIso U`. -/
theorem restrictionMonoidal_tensorSection_pullback
    (M N : Y.Modules) (U : X.Opens)
    (s : Γ(M, f ''ᵁ U)) (t : Γ(N, f ''ᵁ U)) :
    (restrictAppIso f (M ⊗ N) U).hom
        ((Functor.LaxMonoidal.μ (restrictFunctor f) M N).val.app (Opposite.op U)
          (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U)
            ((M.restrictAppIso f U).inv s) ((N.restrictAppIso f U).inv t))) =
      SheafOfModules.RingedSite.tensorSection Y.sheaf (Opposite.op (f ''ᵁ U)) s t := by
  let i : Opposite.op (f ⁻¹ᵁ (f ''ᵁ U)) ⟶ Opposite.op U :=
    (eqToHom (f.preimage_image_eq U).symm).op
  -- The native restriction comparison is the transpose of the pullback unit.
  have hα (P : Y.Modules) (z : Γ(P, f ''ᵁ U)) :
      ((restrictFunctorIsoPullback f).hom.app P).val.app (Opposite.op U)
          ((P.restrictAppIso f U).inv z) =
        (((pullback f).obj P).val.map i).hom
          (((pullbackPushforwardAdjunction f).unit.app P).val.app
            (Opposite.op (f ''ᵁ U)) z) := by
    have h := congrArg ((restrictAdjunction f).homEquiv _ _).symm
      (Adjunction.homEquiv_leftAdjointUniq_hom_app
        (restrictAdjunction f) (pullbackPushforwardAdjunction f) P)
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at h
    exact congrArg (fun k ↦ (k.app U) z) h
  have hlocal := RingedSpace.Hom.pullbackTensorIso_hom_unit_tensorSection
    f.toLRSHom.toShHom M N (Opposite.op (f ''ᵁ U)) s t
  have ht :
      (pullbackTensorIso f M N).hom.val.app (Opposite.op U)
        (((restrictFunctorIsoPullback f).hom.app (M ⊗ N)).val.app (Opposite.op U)
          (((M ⊗ N).restrictAppIso f U).inv
            (SheafOfModules.RingedSite.tensorSection Y.sheaf
              (Opposite.op (f ''ᵁ U)) s t))) =
      SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U)
        (((restrictFunctorIsoPullback f).hom.app M).val.app (Opposite.op U)
          ((M.restrictAppIso f U).inv s))
        (((restrictFunctorIsoPullback f).hom.app N).val.app (Opposite.op U)
          ((N.restrictAppIso f U).inv t)) := by
    rw [hα, hα, hα]
    exact (PresheafOfModules.naturality_apply (pullbackTensorIso f M N).hom.val i _).trans
      ((congrArg (fun z ↦ (((pullback f).obj M ⊗ (pullback f).obj N).val.map i).hom z)
        hlocal).trans (SheafOfModules.RingedSite.tensorSection_map X.sheaf i _ _))
  have ht' := (congrArg
    (fun z ↦ (pullbackTensorIso f M N).inv.val.app (Opposite.op U) z) ht).symm.trans
    (congrArg (fun k ↦ (k.app U)
      (((restrictFunctorIsoPullback f).hom.app (M ⊗ N)).val.app (Opposite.op U)
        (((M ⊗ N).restrictAppIso f U).inv
          (SheafOfModules.RingedSite.tensorSection Y.sheaf
            (Opposite.op (f ''ᵁ U)) s t)))) (pullbackTensorIso f M N).hom_inv_id)
  simp only [Hom.id_app, CategoryTheory.id_apply] at ht'
  have hcancel (P : Y.Modules) (z : Γ(P.restrict f, U)) :
      ((restrictFunctorIsoPullback f).inv.app P).val.app (Opposite.op U)
        (((restrictFunctorIsoPullback f).hom.app P).val.app (Opposite.op U) z) = z :=
    congrArg (fun k ↦ (k.app U) z) (Iso.hom_inv_id_app (restrictFunctorIsoPullback f) P)
  have htensor := restrictFunctorIsoPullback_μ_tensorSection f M N U
    ((M.restrictAppIso f U).inv s) ((N.restrictAppIso f U).inv t)
  have hμ := congrArg
    (fun z ↦ ((restrictFunctorIsoPullback f).inv.app (M ⊗ N)).val.app (Opposite.op U) z)
    (htensor.trans ht')
  rw [hcancel, hcancel] at hμ
  exact congrArg (fun z ↦ (restrictAppIso f (M ⊗ N) U).hom z) hμ

/-- Native image-open form of the restriction tensorator calculation. -/
theorem restrictionMonoidal_tensorSection_app
    (M N : Y.Modules) (U : X.Opens)
    (s : Γ(M, f ''ᵁ U)) (t : Γ(N, f ''ᵁ U)) :
    (restrictAppIso f (M ⊗ N) U).hom
        ((Functor.LaxMonoidal.μ (restrictFunctor f) M N).val.app (Opposite.op U)
          (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U)
            ((M.restrictAppIso f U).inv s) ((N.restrictAppIso f U).inv t))) =
      SheafOfModules.RingedSite.tensorSection Y.sheaf (Opposite.op (f ''ᵁ U)) s t := by
  exact restrictionMonoidal_tensorSection_pullback f M N U s t

end AlgebraicGeometry.Scheme.Modules
