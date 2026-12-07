module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageAtAmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint.BaseChange

/-!
# Base change of complete dévissages at ambient points

This module transports complete dévissages with distinguished ambient points across
affine pointed base changes that induce isomorphisms on residue fields.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private theorem stagePointProperties {S : Scheme.{u}} {X Z Y : Over S}
    {F : X.left.Modules} [LocallyOfFiniteType X.hom]
    [F.IsQuasicoherent] [F.IsFiniteType] {x : X.left}
    (E : OneStepDevissageAtAmbientPoint X F x)
    {i : Z ⟶ X} {π : Z ⟶ Y} {z : Z.left} {y : Y.left}
    (hZ : E.toOneStepDevissage.Z = Z) (hY : E.toOneStepDevissage.Y = Y)
    (hi : HEq E.toOneStepDevissage.i i) (hπ : HEq E.toOneStepDevissage.π π)
    (hz : HEq E.z z) (hy : HEq E.y y) :
    i.left z = x ∧ π.left z = y ∧ π.left ⁻¹' {y} = {z} ∧ Y.hom y = X.hom x := by
  subst Z
  subst Y
  have hi' := eq_of_heq hi
  have hπ' := eq_of_heq hπ
  subst i
  subst π
  have hz' := eq_of_heq hz
  have hy' := eq_of_heq hy
  subst z
  subst y
  exact ⟨E.i_z, E.π_z, E.distinguishedFiber, E.basePoint⟩

private theorem pullbackPoint_ext {A B S : Scheme.{u}}
    (a : A ⟶ S) (g : B ⟶ S) (b : B) [IsIso (g.residueFieldMap b)]
    {p q : (Limits.pullback a g : Scheme)}
    (hfst : pullback.fst a g p = pullback.fst a g q)
    (hp : pullback.snd a g p = b) (hq : pullback.snd a g q = b) : p = q := by
  apply Pullback.carrierEquiv.injective
  apply Pullback.carrierEquiv_eq_iff.mpr
  let e : Pullback.Triplet.ofPoint p = Pullback.Triplet.ofPoint q :=
    Pullback.Triplet.ext hfst (hp.trans hq.symm)
  refine ⟨e, ?_⟩
  let T := Pullback.Triplet.ofPoint q
  letI : IsIso (g.residueFieldMap T.y) := by
    change IsIso (g.residueFieldMap (pullback.snd a g q))
    rw [hq]
    infer_instance
  letI : IsIso T.tensorInl := by
    dsimp [Pullback.Triplet.tensorInl, Pullback.Triplet.tensor]
    infer_instance
  letI : IsIso (Spec.map T.tensorInl) := inferInstance
  apply (Spec.map T.tensorInl).homeomorph.injective
  exact Subsingleton.elim _ _

private theorem pullbackMap_fst_apply {S S' : Scheme.{u}} {X Z : Over S}
    (i : Z ⟶ X) (g : S' ⟶ S) (p : (Limits.pullback Z.hom g : Scheme)) :
    pullback.fst X.hom g (((Over.pullback g).map i).left p) =
      i.left (pullback.fst Z.hom g p) := by
  change pullback.fst X.hom g
    (pullback.lift (pullback.fst Z.hom g ≫ i.left) (pullback.snd Z.hom g)
      (by simp only [Category.assoc, Over.w, pullback.condition]) p) =
    i.left (pullback.fst Z.hom g p)
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]

private theorem pullbackMap_snd_apply {S S' : Scheme.{u}} {X Z : Over S}
    (i : Z ⟶ X) (g : S' ⟶ S) (p : (Limits.pullback Z.hom g : Scheme)) :
    pullback.snd X.hom g (((Over.pullback g).map i).left p) =
      pullback.snd Z.hom g p := by
  change pullback.snd X.hom g
    (pullback.lift (pullback.fst Z.hom g ≫ i.left) (pullback.snd Z.hom g)
      (by simp only [Category.assoc, Over.w, pullback.condition]) p) =
    pullback.snd Z.hom g p
  rw [← Scheme.Hom.comp_apply, pullback.lift_snd]

private theorem pullbackMap_point {S S' : Scheme.{u}} {X Z : Over S}
    (i : Z ⟶ X) (g : S' ⟶ S) (s' : S') [IsIso (g.residueFieldMap s')]
    (z' : (Limits.pullback Z.hom g : Scheme)) (x' : (Limits.pullback X.hom g : Scheme))
    (hfst : i.left (pullback.fst Z.hom g z') = pullback.fst X.hom g x')
    (hz : pullback.snd Z.hom g z' = s') (hx : pullback.snd X.hom g x' = s') :
    ((Over.pullback g).map i).left z' = x' := by
  apply pullbackPoint_ext X.hom g s'
  · rw [pullbackMap_fst_apply]
    exact hfst
  · rw [pullbackMap_snd_apply]
    exact hz
  · exact hx

private theorem pullbackMap_fiber {S S' : Scheme.{u}} {Z Y : Over S}
    (π : Z ⟶ Y) (g : S' ⟶ S) (s' : S') [IsIso (g.residueFieldMap s')]
    (z : Z.left) (y : Y.left) (hfiber : π.left ⁻¹' {y} = {z})
    (z' : (Limits.pullback Z.hom g : Scheme)) (y' : (Limits.pullback Y.hom g : Scheme))
    (hzfst : pullback.fst Z.hom g z' = z) (hzsnd : pullback.snd Z.hom g z' = s')
    (hyfst : pullback.fst Y.hom g y' = y) (hysnd : pullback.snd Y.hom g y' = s') :
    ((Over.pullback g).map π).left ⁻¹' {y'} = {z'} := by
  ext p
  change ((Over.pullback g).map π).left p = y' ↔ p = z'
  constructor
  · intro hp
    apply pullbackPoint_ext Z.hom g s'
    · have hh := congrArg (pullback.fst Y.hom g) hp
      have hmem : pullback.fst Z.hom g p ∈ π.left ⁻¹' {y} := by
        rw [pullbackMap_fst_apply, hyfst] at hh
        exact hh
      rw [hfiber] at hmem
      exact hmem.trans hzfst.symm
    · have hh := congrArg (pullback.snd Y.hom g) hp
      rw [pullbackMap_snd_apply, hysnd] at hh
      exact hh
    · exact hzsnd
  · intro hp
    subst p
    apply pullbackMap_point π g s' z' y'
    · rw [hzfst, hyfst]
      have hmem : z ∈ π.left ⁻¹' {y} := by rw [hfiber]; exact rfl
      exact hmem
    · exact hzsnd
    · exact hysnd

variable {S S' X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
  [h_f : LocallyOfFiniteType f] [h_Fqc : F.IsQuasicoherent]
  [h_Fft : F.IsFiniteType] {x : X}

section

variable (D : CompleteDevissageAtAmbientPoint f F x) (g : S' ⟶ S) (s' : S')
  (h_point : g s' = f x) [h_affine : IsAffine S']
  [h_residue : IsIso (g.residueFieldMap s')]
  (x' : (Limits.pullback f g : Scheme))
  (h_x_fst : pullback.fst f g x' = x)
  (h_x_snd : pullback.snd f g x' = s')
  (z' : ∀ k, (Limits.pullback (D.toCompleteDevissageOver.stage k).Z.hom g : Scheme))
  (h_z_fst : ∀ k, pullback.fst (D.toCompleteDevissageOver.stage k).Z.hom g (z' k) =
    D.z k)
  (h_z_snd : ∀ k, pullback.snd (D.toCompleteDevissageOver.stage k).Z.hom g (z' k) = s')
  (y' : ∀ k, (Limits.pullback (D.toCompleteDevissageOver.stage k).Y.hom g : Scheme))
  (h_y_fst : ∀ k, pullback.fst (D.toCompleteDevissageOver.stage k).Y.hom g (y' k) =
    D.y k)
  (h_y_snd : ∀ k, pullback.snd (D.toCompleteDevissageOver.stage k).Y.hom g (y' k) = s')

include h_point h_x_snd in
/-- The image of a lifted source point is the base point for the canonical unpointed
base change. -/
theorem liftedBasePoint_eq :
    g (pullback.snd f g x') = f x := by
  rw [h_x_snd, h_point]

/-- The canonical unpointed base change underlying the transported complete dévissage. -/
noncomputable def underlyingBaseChange :
    CompleteDevissageOver (pullback.snd f g) (Scheme.Modules.baseChangeModule f g F)
      (pullback.snd f g x') :=
  D.toCompleteDevissageOver.baseChangeCanonical g (pullback.snd f g x')
    (liftedBasePoint_eq g s' h_point x' h_x_snd)

include D h_point h_residue h_x_fst h_x_snd in
/-- The transported source point has maximal ambient fibre-support dimension. -/
theorem initialMaximalSupportDimension :
    ambientFiberSupportDimensionAt (pullback.snd f g)
        (Scheme.Modules.baseChangeModule f g F) x' =
      fiberSupportDimension (pullback.snd f g) (Scheme.Modules.baseChangeModule f g F)
        (pullback.snd f g x') := by
  letI : LocallyOfFiniteType (Over.mk f).hom := h_f
  letI : F.IsQuasicoherent := h_Fqc
  letI : F.IsFiniteType := h_Fft
  simpa using
    (OneStepDevissageAtAmbientPoint.transportedMaximalSupportDimension
      (D := D.initialStep) (g := g) (s' := s') (h_point := h_point)
      (x' := x') (h_x_fst := h_x_fst) (h_x_snd := h_x_snd))

include h_residue h_x_fst h_z_fst h_z_snd in
/-- The lifted initial auxiliary point maps to the lifted source point. -/
theorem initial_i_z :
    (underlyingBaseChange D g s' h_point x' h_x_snd).initial.left (z' 0) = x' := by
  letI : LocallyOfFiniteType (Over.mk f).hom := h_f
  have h := stagePointProperties D.initialStep
    D.initialCompatibility.Z_eq D.initialCompatibility.Y_eq
    D.initialCompatibility.i_eq D.initialCompatibility.π_eq D.initial_z D.initial_y
  change ((Over.pullback g).map D.toCompleteDevissageOver.initial).left (z' 0) = x'
  apply pullbackMap_point D.toCompleteDevissageOver.initial g s' (z' 0) x'
  · change D.toCompleteDevissageOver.initial.left
      (pullback.fst (D.toCompleteDevissageOver.stage 0).Z.hom g (z' 0)) =
        pullback.fst f g x'
    rw [h_z_fst, h_x_fst]
    exact h.1
  · exact h_z_snd 0
  · exact h_x_snd

include h_residue h_x_fst h_z_fst h_z_snd h_y_fst h_y_snd in
/-- The lifted initial auxiliary point maps to the lifted initial model point. -/
theorem initial_π_z :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage 0).π.left
      (z' 0) = y' 0 := by
  letI : LocallyOfFiniteType (Over.mk f).hom := h_f
  have h := stagePointProperties D.initialStep
    D.initialCompatibility.Z_eq D.initialCompatibility.Y_eq
    D.initialCompatibility.i_eq D.initialCompatibility.π_eq D.initial_z D.initial_y
  change ((Over.pullback g).map (D.toCompleteDevissageOver.stage 0).π).left (z' 0) = y' 0
  apply pullbackMap_point (D.toCompleteDevissageOver.stage 0).π g s' (z' 0) (y' 0)
  · rw [h_z_fst, h_y_fst]
    exact h.2.1
  · exact h_z_snd 0
  · exact h_y_snd 0

include h_residue h_x_fst h_z_fst h_z_snd h_y_fst h_y_snd in
/-- The fibre of the initial finite map over its lifted model point is the lifted
auxiliary point. -/
theorem initialDistinguishedFiber :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage 0).π.left ⁻¹'
      {y' 0} = {z' 0} := by
  letI : LocallyOfFiniteType (Over.mk f).hom := h_f
  have h := stagePointProperties D.initialStep
    D.initialCompatibility.Z_eq D.initialCompatibility.Y_eq
    D.initialCompatibility.i_eq D.initialCompatibility.π_eq D.initial_z D.initial_y
  exact pullbackMap_fiber (D.toCompleteDevissageOver.stage 0).π g s'
    (D.z 0) (D.y 0) h.2.2.1 (z' 0) (y' 0)
    (h_z_fst 0) (h_z_snd 0) (h_y_fst 0) (h_y_snd 0)

include h_residue h_x_fst h_y_fst h_y_snd in
/-- The lifted initial model point lies over the image of the lifted source point. -/
theorem initialModelPoint :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage 0).Y.hom
      (y' 0) = pullback.snd f g x' := by
  change pullback.snd (D.toCompleteDevissageOver.stage 0).Y.hom g (y' 0) =
    pullback.snd f g x'
  rw [h_y_snd, h_x_snd]

include h_residue h_x_fst h_y_fst h_y_snd in
/-- The residue-field extension at the lifted initial model point is purely
transcendental. -/
theorem initialResidueExtension :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    let h_base : (D'.stage 0).Y.hom (y' 0) = pullback.snd f g x' :=
      initialModelPoint D g s' h_point x' h_x_fst h_x_snd y' h_y_fst h_y_snd
    ((S'.residueFieldCongr h_base).inv ≫
      (D'.stage 0).Y.hom.residueFieldMap (y' 0)).hom.IsPurelyTranscendental := sorry

/-- The ambient-point refinement of the initial canonically pulled-back stage. -/
noncomputable def initialBaseChange :
    @OneStepDevissageAtAmbientPoint S' ((Over.pullback g).obj (Over.mk f))
      (Scheme.Modules.baseChangeModule f g F)
      (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
      (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
      (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x' :=
  let D' := underlyingBaseChange D g s' h_point x' h_x_snd
  @OneStepDevissageAtAmbientPoint.ofDiagram S' ((Over.pullback g).obj (Over.mk f))
    (Scheme.Modules.baseChangeModule f g F)
    (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
    (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
    (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x'
    D'.initialStep.toOneStepDevissage
    (initialMaximalSupportDimension D g s' h_point x' h_x_fst h_x_snd)
    (z' 0) (y' 0)
    (initial_i_z D g s' h_point x' h_x_fst h_x_snd z' h_z_fst h_z_snd)
    (initial_π_z D g s' h_point x' h_x_fst h_x_snd z' h_z_fst h_z_snd
      y' h_y_fst h_y_snd)
    (initialDistinguishedFiber D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
    (initialModelPoint D g s' h_point x' h_x_fst h_x_snd y' h_y_fst h_y_snd)
    (initialResidueExtension D g s' h_point x' h_x_fst h_x_snd y' h_y_fst h_y_snd)

/-- The initial ambient-point refinement is the first stage of the canonical unpointed
base change. -/
theorem initialCompatibilityProof :
    @OneStepDevissageAtAmbientPoint.IsStage S' ((Over.pullback g).obj (Over.mk f))
      (Scheme.Modules.baseChangeModule f g F)
      (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
      (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
      (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x'
      (pullback.snd f g x')
      (initialBaseChange D g s' h_point x' h_x_fst h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
      ((underlyingBaseChange D g s' h_point x' h_x_snd).stage 0)
      (underlyingBaseChange D g s' h_point x' h_x_snd).initial := by
  letI : LocallyOfFiniteType ((Over.pullback g).obj (Over.mk f)).hom :=
    @OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f
  letI : (Scheme.Modules.baseChangeModule f g F).IsQuasicoherent :=
    @OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc
  letI : (Scheme.Modules.baseChangeModule f g F).IsFiniteType :=
    @OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The initial ambient-point refinement retains the supplied auxiliary point. -/
theorem initialZProof :
    HEq (@OneStepDevissageAtAmbientPoint.z S' ((Over.pullback g).obj (Over.mk f))
      (Scheme.Modules.baseChangeModule f g F)
      (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
      (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
      (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x'
      (initialBaseChange D g s' h_point x' h_x_fst h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd)) (z' 0) := by
  rfl

/-- The initial ambient-point refinement retains the supplied model point. -/
theorem initialYProof :
    HEq (@OneStepDevissageAtAmbientPoint.y S' ((Over.pullback g).obj (Over.mk f))
      (Scheme.Modules.baseChangeModule f g F)
      (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
      (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
      (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x'
      (initialBaseChange D g s' h_point x' h_x_fst h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd)) (y' 0) := by
  rfl

include h_residue h_y_fst h_y_snd in
/-- A lifted predecessor model point lies over the actual base point of the lifted source
point. -/
theorem successorBasePoint (i : Fin D.toCompleteDevissageOver.last) :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.castSucc).Y.hom
      (y' i.castSucc) = pullback.snd f g x' := by
  change pullback.snd (D.toCompleteDevissageOver.stage i.castSucc).Y.hom g
    (y' i.castSucc) = pullback.snd f g x'
  rw [h_y_snd, h_x_snd]

include h_residue h_y_fst h_y_snd in
/-- The fibre-dimension law for a canonical successor stage at its lifted predecessor
point. -/
theorem successorFiberDimension (i : Fin D.toCompleteDevissageOver.last) :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.succ).Y.hom.fiberDimension =
      fun _ ↦ fiberSupportDimension
        ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.castSucc).Y.hom
        (cokernel
          ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.castSucc).α)
        (((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.castSucc).Y.hom
          (y' i.castSucc)) := by
  rw [successorBasePoint D g s' h_point x' h_x_snd y' h_y_fst h_y_snd i]
  exact ((underlyingBaseChange D g s' h_point x' h_x_snd).transitionStep i).fiberDimension

/-- The unpointed successor stage reindexed at its lifted predecessor model point. -/
noncomputable def successorUnderlying
    (i : Fin D.toCompleteDevissageOver.last) :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    @OneStepDevissage S' (D'.stage i.castSucc).Y
      (cokernel (D'.stage i.castSucc).α)
      (D'.transitionStep i).locallyOfFiniteType
      (D'.transitionStep i).sourceQuasicoherent
      (D'.transitionStep i).sourceFiniteType
      ((D'.stage i.castSucc).Y.hom (y' i.castSucc)) :=
  let D' := underlyingBaseChange D g s' h_point x' h_x_snd
  @OneStepDevissage.ofDiagram S' (D'.stage i.castSucc).Y
    (cokernel (D'.stage i.castSucc).α)
    (D'.transitionStep i).locallyOfFiniteType
    (D'.transitionStep i).sourceQuasicoherent
    (D'.transitionStep i).sourceFiniteType
    ((D'.stage i.castSucc).Y.hom (y' i.castSucc))
    (D'.stage i.succ).Z (D'.stage i.succ).Y (D'.transition i)
    (D'.stage i.succ).π (D'.stage i.succ).G
    (D'.transitionStep i).isAffineS (D'.transitionStep i).isAffineX
    (D'.transitionStep i).isAffineZ (D'.transitionStep i).isAffineY
    (D'.transitionStep i).isClosedImmersion (D'.transitionStep i).finitePresentation
    (D'.transitionStep i).quasicoherent (D'.transitionStep i).finiteType
    (D'.transitionStep i).moduleIso (D'.transitionStep i).finite
    (D'.transitionStep i).smooth (D'.transitionStep i).geometricallyIrreducible
    (successorFiberDimension D g s' h_point x' h_x_snd y' h_y_fst h_y_snd i)

include h_residue h_y_fst h_y_snd in
/-- The lifted predecessor point has maximal ambient fibre-support dimension for the
successor source module. -/
theorem successorMaximalSupportDimension
    (i : Fin D.toCompleteDevissageOver.last) :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    ambientFiberSupportDimensionAt (D'.stage i.castSucc).Y.hom
        (cokernel (D'.stage i.castSucc).α) (y' i.castSucc) =
      fiberSupportDimension (D'.stage i.castSucc).Y.hom
        (cokernel (D'.stage i.castSucc).α)
        ((D'.stage i.castSucc).Y.hom (y' i.castSucc)) := sorry

include h_residue h_z_fst h_z_snd h_y_fst h_y_snd in
/-- The lifted successor auxiliary point maps to the lifted predecessor model point. -/
theorem successor_i_z (i : Fin D.toCompleteDevissageOver.last) :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).transition i).left
      (z' i.succ) = y' i.castSucc := by
  letI := (D.toCompleteDevissageOver.transitionStep i).locallyOfFiniteType
  letI := (D.toCompleteDevissageOver.transitionStep i).sourceQuasicoherent
  letI := (D.toCompleteDevissageOver.transitionStep i).sourceFiniteType
  have h := stagePointProperties (D.successorStep i)
    (D.successorCompatibility i).Z_eq (D.successorCompatibility i).Y_eq
    (D.successorCompatibility i).i_eq (D.successorCompatibility i).π_eq
    (D.successor_z i) (D.successor_y i)
  change ((Over.pullback g).map (D.toCompleteDevissageOver.transition i)).left
    (z' i.succ) = y' i.castSucc
  apply pullbackMap_point (D.toCompleteDevissageOver.transition i) g s'
    (z' i.succ) (y' i.castSucc)
  · rw [h_z_fst, h_y_fst]
    exact h.1
  · exact h_z_snd i.succ
  · exact h_y_snd i.castSucc

include h_residue h_z_fst h_z_snd h_y_fst h_y_snd in
/-- The lifted successor auxiliary point maps to the lifted successor model point. -/
theorem successor_π_z (i : Fin D.toCompleteDevissageOver.last) :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.succ).π.left
      (z' i.succ) = y' i.succ := by
  letI := (D.toCompleteDevissageOver.transitionStep i).locallyOfFiniteType
  letI := (D.toCompleteDevissageOver.transitionStep i).sourceQuasicoherent
  letI := (D.toCompleteDevissageOver.transitionStep i).sourceFiniteType
  have h := stagePointProperties (D.successorStep i)
    (D.successorCompatibility i).Z_eq (D.successorCompatibility i).Y_eq
    (D.successorCompatibility i).i_eq (D.successorCompatibility i).π_eq
    (D.successor_z i) (D.successor_y i)
  change ((Over.pullback g).map (D.toCompleteDevissageOver.stage i.succ).π).left
    (z' i.succ) = y' i.succ
  apply pullbackMap_point (D.toCompleteDevissageOver.stage i.succ).π g s'
    (z' i.succ) (y' i.succ)
  · rw [h_z_fst, h_y_fst]
    exact h.2.1
  · exact h_z_snd i.succ
  · exact h_y_snd i.succ

include h_residue h_z_fst h_z_snd h_y_fst h_y_snd in
/-- The fibre of a successor finite map over its lifted model point is the lifted
auxiliary point. -/
theorem successorDistinguishedFiber (i : Fin D.toCompleteDevissageOver.last) :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.succ).π.left ⁻¹'
      {y' i.succ} = {z' i.succ} := by
  letI := (D.toCompleteDevissageOver.transitionStep i).locallyOfFiniteType
  letI := (D.toCompleteDevissageOver.transitionStep i).sourceQuasicoherent
  letI := (D.toCompleteDevissageOver.transitionStep i).sourceFiniteType
  have h := stagePointProperties (D.successorStep i)
    (D.successorCompatibility i).Z_eq (D.successorCompatibility i).Y_eq
    (D.successorCompatibility i).i_eq (D.successorCompatibility i).π_eq
    (D.successor_z i) (D.successor_y i)
  exact pullbackMap_fiber (D.toCompleteDevissageOver.stage i.succ).π g s'
    (D.z i.succ) (D.y i.succ) h.2.2.1 (z' i.succ) (y' i.succ)
    (h_z_fst i.succ) (h_z_snd i.succ) (h_y_fst i.succ) (h_y_snd i.succ)

include h_residue h_y_fst h_y_snd in
/-- A lifted successor model point lies over the lifted predecessor model point. -/
theorem successorModelPoint (i : Fin D.toCompleteDevissageOver.last) :
    ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.succ).Y.hom
      (y' i.succ) =
        ((underlyingBaseChange D g s' h_point x' h_x_snd).stage i.castSucc).Y.hom
          (y' i.castSucc) := by
  change pullback.snd (D.toCompleteDevissageOver.stage i.succ).Y.hom g (y' i.succ) =
    pullback.snd (D.toCompleteDevissageOver.stage i.castSucc).Y.hom g (y' i.castSucc)
  rw [h_y_snd, h_y_snd]

include h_residue h_y_fst h_y_snd in
/-- The residue-field extension at a lifted successor model point is purely
transcendental. -/
theorem successorResidueExtension (i : Fin D.toCompleteDevissageOver.last) :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    let h_base : (D'.stage i.succ).Y.hom (y' i.succ) =
        (D'.stage i.castSucc).Y.hom (y' i.castSucc) :=
      successorModelPoint D g s' h_point x' h_x_snd y' h_y_fst h_y_snd i
    ((S'.residueFieldCongr h_base).inv ≫
      (D'.stage i.succ).Y.hom.residueFieldMap (y' i.succ)).hom.IsPurelyTranscendental := sorry

/-- The ambient-point refinement of a canonical successor stage. -/
noncomputable def successorBaseChange
    (i : Fin D.toCompleteDevissageOver.last) :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    @OneStepDevissageAtAmbientPoint S' (D'.stage i.castSucc).Y
      (cokernel (D'.stage i.castSucc).α)
      (D'.transitionStep i).locallyOfFiniteType
      (D'.transitionStep i).sourceQuasicoherent
      (D'.transitionStep i).sourceFiniteType (y' i.castSucc) :=
  let D' := underlyingBaseChange D g s' h_point x' h_x_snd
  @OneStepDevissageAtAmbientPoint.ofDiagram S' (D'.stage i.castSucc).Y
    (cokernel (D'.stage i.castSucc).α)
    (D'.transitionStep i).locallyOfFiniteType
    (D'.transitionStep i).sourceQuasicoherent
    (D'.transitionStep i).sourceFiniteType (y' i.castSucc)
    (successorUnderlying D g s' h_point x' h_x_snd y' h_y_fst h_y_snd i)
    (successorMaximalSupportDimension D g s' h_point x' h_x_snd y' h_y_fst h_y_snd i)
    (z' i.succ) (y' i.succ)
    (successor_i_z D g s' h_point x' h_x_snd z' h_z_fst h_z_snd
      y' h_y_fst h_y_snd i)
    (successor_π_z D g s' h_point x' h_x_snd z' h_z_fst h_z_snd
      y' h_y_fst h_y_snd i)
    (successorDistinguishedFiber D g s' h_point x' h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd i)
    (successorModelPoint D g s' h_point x' h_x_snd y' h_y_fst h_y_snd i)
    (successorResidueExtension D g s' h_point x' h_x_snd y' h_y_fst h_y_snd i)

/-- A successor ambient-point refinement is its corresponding canonical successor
stage. -/
theorem successorCompatibilityProof (i : Fin D.toCompleteDevissageOver.last) :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    @OneStepDevissageAtAmbientPoint.IsStage S' (D'.stage i.castSucc).Y
      (cokernel (D'.stage i.castSucc).α)
      (D'.transitionStep i).locallyOfFiniteType
      (D'.transitionStep i).sourceQuasicoherent
      (D'.transitionStep i).sourceFiniteType (y' i.castSucc)
      (pullback.snd f g x')
      (successorBaseChange D g s' h_point x' h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd i)
      (D'.stage i.succ) (D'.transition i) := by
  let D' := underlyingBaseChange D g s' h_point x' h_x_snd
  letI := (D'.transitionStep i).locallyOfFiniteType
  letI := (D'.transitionStep i).sourceQuasicoherent
  letI := (D'.transitionStep i).sourceFiniteType
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- A successor ambient-point refinement retains its supplied auxiliary point. -/
theorem successorZProof (i : Fin D.toCompleteDevissageOver.last) :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    HEq (@OneStepDevissageAtAmbientPoint.z S' (D'.stage i.castSucc).Y
      (cokernel (D'.stage i.castSucc).α)
      (D'.transitionStep i).locallyOfFiniteType
      (D'.transitionStep i).sourceQuasicoherent
      (D'.transitionStep i).sourceFiniteType (y' i.castSucc)
      (successorBaseChange D g s' h_point x' h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd i)) (z' i.succ) := by
  rfl

/-- A successor ambient-point refinement retains its supplied model point. -/
theorem successorYProof (i : Fin D.toCompleteDevissageOver.last) :
    let D' := underlyingBaseChange D g s' h_point x' h_x_snd
    HEq (@OneStepDevissageAtAmbientPoint.y S' (D'.stage i.castSucc).Y
      (cokernel (D'.stage i.castSucc).α)
      (D'.transitionStep i).locallyOfFiniteType
      (D'.transitionStep i).sourceQuasicoherent
      (D'.transitionStep i).sourceFiniteType (y' i.castSucc)
      (successorBaseChange D g s' h_point x' h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd i)) (y' i.succ) := by
  rfl

/-- Pull a complete dévissage at an ambient point back along an affine pointed morphism
that induces an isomorphism on residue fields. -/
noncomputable def baseChange :
    @CompleteDevissageAtAmbientPoint S' (Limits.pullback f g) (pullback.snd f g)
      (Scheme.Modules.baseChangeModule f g F)
      (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
      (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
      (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x' :=
  let D' := underlyingBaseChange D g s' h_point x' h_x_snd
  CompleteDevissageAtAmbientPoint.ofStages D' z' y'
    (initialBaseChange D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
    (initialCompatibilityProof D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
    (initialZProof D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
    (initialYProof D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
    (fun i ↦ successorBaseChange D g s' h_point x' h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd i)
    (successorCompatibilityProof D g s' h_point x' h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
    (successorZProof D g s' h_point x' h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)
    (successorYProof D g s' h_point x' h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd)

/-- The underlying complete dévissage is the canonical unpointed base change. -/
theorem baseChange_toCompleteDevissageOver :
    (baseChange D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd).toCompleteDevissageOver =
      D.toCompleteDevissageOver.baseChangeCanonical g (pullback.snd f g x')
        (liftedBasePoint_eq g s' h_point x' h_x_snd) := by
  rfl

/-- Every auxiliary point of the transported complete dévissage is its supplied lift. -/
theorem baseChange_z (k : Fin (D.toCompleteDevissageOver.last + 1)) :
    HEq ((baseChange D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd).z k) (z' k) := by
  rfl

/-- Every model point of the transported complete dévissage is its supplied lift. -/
theorem baseChange_y (k : Fin (D.toCompleteDevissageOver.last + 1)) :
    HEq ((baseChange D g s' h_point x' h_x_fst h_x_snd
      z' h_z_fst h_z_snd y' h_y_fst h_y_snd).y k) (y' k) := by
  rfl

/-- The initial ambient-point step of the transported complete dévissage is the constructed
initial refinement. -/
theorem baseChange_initialStep :
    HEq (@CompleteDevissageAtAmbientPoint.initialStep S' (Limits.pullback f g)
      (pullback.snd f g) (Scheme.Modules.baseChangeModule f g F)
      (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
      (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
      (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x'
      (baseChange D g s' h_point x' h_x_fst h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd))
      (initialBaseChange D g s' h_point x' h_x_fst h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd) := by
  rfl

/-- Every successor ambient-point step of the transported complete dévissage is its
constructed successor refinement. -/
theorem baseChange_successorStep (i : Fin D.toCompleteDevissageOver.last) :
    let D' := D.toCompleteDevissageOver.baseChangeCanonical g (pullback.snd f g x')
      (liftedBasePoint_eq g s' h_point x' h_x_snd)
    HEq (@CompleteDevissageAtAmbientPoint.successorStep S' (Limits.pullback f g)
      (pullback.snd f g) (Scheme.Modules.baseChangeModule f g F)
      (@OneStepDevissage.baseChange_locallyOfFiniteType S S' (Over.mk f) g h_f)
      (@OneStepDevissage.baseChangeModule_isQuasicoherent S S' (Over.mk f) F g h_Fqc)
      (@OneStepDevissage.baseChangeModule_isFiniteType S S' (Over.mk f) F g h_Fft) x'
      (baseChange D g s' h_point x' h_x_fst h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd) i)
      (successorBaseChange D g s' h_point x' h_x_snd
        z' h_z_fst h_z_snd y' h_y_fst h_y_snd i) := by
  rfl

end

end AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint
