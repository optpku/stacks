module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import stacks_project.Chap10.Lemma_10_127_13.TailApproximation
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Limit
public import ReasLib.Algebra.Module.FinitePresentation.RingEquiv
public import ReasLib.RingTheory.DirectLimit.Module.FinitePresentation
public import ReasLib.RingTheory.DirectLimit.Module.Transport

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w uR uS uM uN

section

variable {R : Type uR} {S : Type uS} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]
variable {M : Type uM} [AddCommGroup M] [Module S M]

/-- Helper for Lemma 10.127.13: the tail transition modules are the standard cancel-base-change
modules obtained by extending scalars from the fixed descended stage. -/
noncomputable def tail_module_transition_baseChange
    (A : DirectedLocalHomApproximation f) (i₀ : A.Λ)
    {M₀ : Type uS} [AddCommGroup M₀] [Module (A.SStage i₀) M₀]
    (j k : Set.Ici i₀) (hjk : j ≤ k) :
    let _ : Algebra (A.SStage i₀) (A.SStage j.1) := (A.targetMap i₀ j.1 j.2).toAlgebra
    let _ : Module (A.SStage i₀) (A.SStage j.1) := inferInstance
    let _ : Algebra (A.SStage i₀) (A.SStage k.1) := (A.targetMap i₀ k.1 k.2).toAlgebra
    let _ : Module (A.SStage i₀) (A.SStage k.1) := inferInstance
    let _ : Algebra (A.SStage j.1) (A.SStage k.1) := (A.targetMap j.1 k.1 hjk).toAlgebra
    A.SStage k.1 ⊗[A.SStage j.1] (A.SStage j.1 ⊗[A.SStage i₀] M₀) ≃ₗ[A.SStage k.1]
      A.SStage k.1 ⊗[A.SStage i₀] M₀ :=
  let _ : Algebra (A.SStage i₀) (A.SStage j.1) := (A.targetMap i₀ j.1 j.2).toAlgebra
  let _ : Algebra (A.SStage i₀) (A.SStage k.1) := (A.targetMap i₀ k.1 k.2).toAlgebra
  let _ : Algebra (A.SStage j.1) (A.SStage k.1) := (A.targetMap j.1 k.1 hjk).toAlgebra
  let _ : Module (A.SStage i₀) (A.SStage j.1) := inferInstance
  let _ : Module (A.SStage i₀) (A.SStage k.1) := inferInstance
  let _ : IsScalarTower (A.SStage i₀) (A.SStage j.1) (A.SStage k.1) :=
    Ring.DirectLimit.Algebra.Approximation.Hom.targetMap_isScalarTower
      A.toApproximation j.2 hjk
  -- Proof comment: tensoring once from `A.SStage i₀` to `A.SStage j.1` and then again to
  -- `A.SStage k.1` collapses to the single base change to `A.SStage k.1`.
  TensorProduct.AlgebraTensorModule.cancelBaseChange
    (A.SStage i₀) (A.SStage j.1) (A.SStage k.1) (A.SStage k.1) M₀

/-- Helper for Lemma 10.127.13: transport the descended direct-limit module equivalence across
the target-colimit ring equivalence to obtain an `S`-linear equivalence. -/
@[stacks 00QX "target-colimit module transport"]
theorem targetColimit_transport_descended_module_equiv
    (A : DirectedLocalHomApproximation f)
    (i₀ : A.Λ)
    {M₀ : Type uS} [AddCommGroup M₀] [Module (A.SStage i₀) M₀]
    (eM :
      let D := Ring.DirectLimit A.SStage (fun i j h ↦ A.targetMap i j h)
      let _ : Algebra (A.SStage i₀) D :=
        (Ring.DirectLimit.of A.SStage (fun i j h ↦ A.targetMap i j h) i₀).toAlgebra
      let _ : Module D M := Module.compHom M A.targetColimit.toRingHom
      D ⊗[A.SStage i₀] M₀ ≃ₗ[D] M) :
    let _ : Algebra (A.SStage i₀) S :=
      (DirectedLocalHomApproximation.targetStageToLimitHom A i₀).toAlgebra
    Nonempty (S ⊗[A.SStage i₀] M₀ ≃ₗ[S] M) := by
  exact ⟨Ring.DirectLimit.Module.Transport.baseChangeEquiv
    (fun i j h ↦ A.targetMap i j h) A.targetColimit i₀ eM⟩

/-- At every stage of the tail, use scalar extension of the one descended module. -/
noncomputable abbrev tailModuleStage
    (A : DirectedLocalHomApproximation f) (i₀ : A.Λ)
    (M₀ : Type uS) [AddCommGroup M₀] [Module (A.SStage i₀) M₀]
    (j : Set.Ici i₀) : Type uS :=
  let _ : Algebra (A.SStage i₀) (A.SStage j.1) :=
    (A.targetMap i₀ j.1 j.2).toAlgebra
  A.SStage j.1 ⊗[A.SStage i₀] M₀

/-- The transition is induced by the tensor-cancellation equivalence and sends `m` to
`1 ⊗ m` followed by cancellation. -/
noncomputable def tailModuleMap
    (A : DirectedLocalHomApproximation f) (i₀ : A.Λ)
    {M₀ : Type uS} [AddCommGroup M₀] [Module (A.SStage i₀) M₀]
    {j k : Set.Ici i₀} (hjk : j ≤ k) :
    let _ : Module (A.SStage j.1) (tailModuleStage (f := f) A i₀ M₀ k) :=
      Module.compHom (tailModuleStage (f := f) A i₀ M₀ k)
        (A.targetMap j.1 k.1 hjk)
    tailModuleStage (f := f) A i₀ M₀ j →ₗ[A.SStage j.1]
      tailModuleStage (f := f) A i₀ M₀ k := by
  letI : Algebra (A.SStage i₀) (A.SStage j.1) :=
    (A.targetMap i₀ j.1 j.2).toAlgebra
  letI : Algebra (A.SStage i₀) (A.SStage k.1) :=
    (A.targetMap i₀ k.1 k.2).toAlgebra
  letI : Algebra (A.SStage j.1) (A.SStage k.1) :=
    (A.targetMap j.1 k.1 hjk).toAlgebra
  letI : Module (A.SStage j.1) (tailModuleStage (f := f) A i₀ M₀ k) :=
    Module.compHom (tailModuleStage (f := f) A i₀ M₀ k)
      (A.targetMap j.1 k.1 hjk)
  letI : IsScalarTower (A.SStage i₀) (A.SStage j.1) (A.SStage k.1) :=
    Ring.DirectLimit.Algebra.Approximation.Hom.targetMap_isScalarTower
      A.toApproximation j.2 hjk
  exact TensorProduct.AlgebraTensorModule.map
    (Algebra.linearMap (A.SStage j.1) (A.SStage k.1))
    (LinearMap.id : M₀ →ₗ[A.SStage i₀] M₀)

/-- The tail cocone is induced by tensor cancellation followed by the supplied limit
identification. -/
noncomputable def tailModuleToLimit
    (A : DirectedLocalHomApproximation f) (i₀ : A.Λ)
    {M₀ : Type uS} [AddCommGroup M₀] [Module (A.SStage i₀) M₀]
    (eM :
      let _ : Algebra (A.SStage i₀) S := (A.targetStageToLimitHom i₀).toAlgebra
      S ⊗[A.SStage i₀] M₀ ≃ₗ[S] M)
    (j : Set.Ici i₀) :
    let _ : Module (A.SStage j.1) M :=
      Module.compHom M ((A.tail i₀).targetStageToLimitHom j)
    tailModuleStage (f := f) A i₀ M₀ j →ₗ[A.SStage j.1] M := by
  letI : Algebra (A.SStage i₀) (A.SStage j.1) :=
    (A.targetMap i₀ j.1 j.2).toAlgebra
  letI : Algebra (A.SStage i₀) S := (A.targetStageToLimitHom i₀).toAlgebra
  letI : Algebra (A.SStage j.1) S := ((A.tail i₀).targetStageToLimitHom j).toAlgebra
  letI : IsScalarTower (A.SStage i₀) (A.SStage j.1) S := by
    apply IsScalarTower.of_algebraMap_eq'
    change A.targetStageToLimitHom i₀ =
      ((A.tail i₀).targetStageToLimitHom j).comp
        (A.targetMap i₀ j.1 j.2)
    rw [DirectedLocalHomApproximation.tail_targetToLimit]
    exact (Ring.DirectLimit.Algebra.Approximation.Hom.targetToLimit_comp_targetMap
      A.toApproximation j.2).symm
  letI : Module (A.SStage j.1) M :=
    Module.compHom M ((A.tail i₀).targetStageToLimitHom j)
  letI : IsScalarTower (A.SStage j.1) S M :=
    RestrictScalars.isScalarTower (A.SStage j.1) S M
  letI : Module (A.SStage j.1) (S ⊗[A.SStage i₀] M₀) :=
    Module.compHom (S ⊗[A.SStage i₀] M₀)
      ((A.tail i₀).targetStageToLimitHom j)
  letI : Module S (S ⊗[A.SStage i₀] M₀) := TensorProduct.leftModule
  letI : IsScalarTower (A.SStage j.1) S (S ⊗[A.SStage i₀] M₀) :=
    RestrictScalars.isScalarTower (A.SStage j.1) S (S ⊗[A.SStage i₀] M₀)
  letI : LinearMap.CompatibleSMul (S ⊗[A.SStage i₀] M₀) M
      (A.SStage j.1) S := LinearMap.IsScalarTower.compatibleSMul
  let g : tailModuleStage (f := f) A i₀ M₀ j →ₗ[A.SStage j.1]
      (S ⊗[A.SStage i₀] M₀) := TensorProduct.AlgebraTensorModule.map
    (Algebra.linearMap (A.SStage j.1) S)
    (LinearMap.id : M₀ →ₗ[A.SStage i₀] M₀)
  exact
    { toFun := fun x ↦ eM (g x)
      map_add' := by
        intro x y
        simp [g]
      map_smul' := by
        intro r x
        rw [g.map_smul]
        change eM ((algebraMap (A.SStage j.1) S r) • g x) = _
        rw [eM.map_smul]
        rfl }

/-- Explicit compatible tail data from a supplied descended module identification. -/
noncomputable def tailModuleApproximation
    (A : DirectedLocalHomApproximation.{uR, uS, max uR uS} f)
    (hA : DirectedLocalHomApproximation.HasPrimeLocalizationTransitions A)
    (i₀ : A.Λ)
    {M₀ : Type uS} [AddCommGroup M₀] [Module (A.SStage i₀) M₀]
    [Module.FinitePresentation (A.SStage i₀) M₀]
    (eM :
      let _ : Algebra (A.SStage i₀) S := (A.targetStageToLimitHom i₀).toAlgebra
      S ⊗[A.SStage i₀] M₀ ≃ₗ[S] M) :
    DirectedLocalHomApproximation.Module.{uR, uS, uM, uS, max uR uS} f M where
  toDirectedLocalHomApproximation := A.tail i₀
  hasPrimeLocalizationTransitions := A.tail_hasPrimeLocalizationTransitions hA i₀
  moduleStage := tailModuleStage (f := f) A i₀ M₀
  moduleStageAddCommGroup := fun j ↦ by
    dsimp [tailModuleStage]
    infer_instance
  moduleStageModule := fun j ↦ by
    change Module (A.SStage j.1) (tailModuleStage (f := f) A i₀ M₀ j)
    dsimp [tailModuleStage]
    infer_instance
  moduleStageFinite := fun _ ↦ by sorry
  moduleMap := fun h ↦ tailModuleMap (f := f) A i₀ h
  moduleMap_id := by sorry
  moduleMap_comp := by sorry
  moduleToLimit := fun j ↦ by
    letI : Module (A.SStage j.1) M :=
      Module.compHom M ((A.tail i₀).targetStageToLimitHom j)
    change tailModuleStage (f := f) A i₀ M₀ j →ₗ[A.SStage j.1] M
    exact tailModuleToLimit (f := f) A i₀ eM j
  moduleToLimit_comp := by sorry
  transitionBaseChange_spec := by sorry
  moduleToLimit_surjective := by sorry
  moduleToLimit_injective := by sorry
  finalBaseChange_spec := by sorry

/-- Helper for Lemma 10.127.13: once a stage module has been descended to one target stage of the
ring approximation, the remaining source-faithful step is to restrict to the tail and define each
later stage by scalar extension from that fixed descended module. -/
@[stacks 00QX "tail module approximation"]
theorem tail_module_system_from_descended_stage
    (A : DirectedLocalHomApproximation.{uR, uS, max uR uS} f)
    (hA : DirectedLocalHomApproximation.HasPrimeLocalizationTransitions A)
    (i₀ : A.Λ)
    {M₀ : Type uS} [AddCommGroup M₀] [Module (A.SStage i₀) M₀]
    [Module.FinitePresentation (A.SStage i₀) M₀]
    (eM :
      let D := Ring.DirectLimit A.SStage (fun i j h ↦ A.targetMap i j h)
      let _ : Algebra (A.SStage i₀) D :=
        (Ring.DirectLimit.of A.SStage (fun i j h ↦ A.targetMap i j h) i₀).toAlgebra
      let _ : Module D M := Module.compHom M A.targetColimit.toRingHom
      D ⊗[A.SStage i₀] M₀ ≃ₗ[D] M) :
    Nonempty
      (DirectedLocalHomApproximation.Module.{uR, uS, uM, uS, max uR uS} f M) := by
  let eM' := Ring.DirectLimit.Module.Transport.baseChangeEquiv
    (fun i j h ↦ A.targetMap i j h) A.targetColimit i₀ eM
  exact ⟨tailModuleApproximation (f := f) A hA i₀ eM'⟩

-- Proof sketch: first approximate the local map `R → S` by a directed system of local maps whose
-- source stages are essentially of finite type over `ℤ` and whose target stages are essentially
-- of finite type over the source stages. Then descend a finite presentation matrix for `M` to a
-- sufficiently large target stage, define the stage modules by cokernels of the descended
-- matrices, and use finite presentation to obtain the base-change isomorphisms between stages and
-- after passage to the colimit.

end
