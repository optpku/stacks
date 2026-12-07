module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Affine
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Kernel
public import ReasLib.RingTheory.Ideal.AssociatedGraded.AdicFinite

/-!
# Associated graded modules of coherent formal modules

This file records the affine-local associated graded description and finite-generation property
of the transition kernels in a coherent formal module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

namespace TransitionKernelDirectSum

abbrev KernelSection {X : Scheme.{u}} {I : X.IdealSheafData}
    (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) :=
  (kernel (F.obj.stepMap n).hom).val.obj (op U.1)

abbrev KernelDirectSum {X : Scheme.{u}} {I : X.IdealSheafData}
    (F : CoherentFormalModules X I)
    (U : X.affineOpens) := DirectSum ℕ (fun n ↦ KernelSection F U n)

noncomputable def kernelInclusion {X : Scheme.{u}} {I : X.IdealSheafData}
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    KernelSection F U n →ₗ[Γ(X, U.1)]
      (F.obj.obj (op (n + 1))).obj.val.obj (op U.1) :=
  ((Limits.kernel.ι (F.obj.stepMap n).hom).val.app (op U.1)).hom

/- The actual transition map between two stages, evaluated on an affine open. -/
noncomputable def stageTransition {X : Scheme.{u}} {I : X.IdealSheafData}
    (F : CoherentFormalModules X I) (U : X.affineOpens)
    {m n : ℕ} (h : n ≤ m) :
    (F.obj.obj (op m)).obj.val.obj (op U.1) →ₗ[Γ(X, U.1)]
      (F.obj.obj (op n)).obj.val.obj (op U.1) :=
  ((F.obj.map (homOfLE h).op).hom.val.app (op U.1)).hom

-- Only multiplicative grading is needed for the external graded algebra. In
-- particular, do not obtain it through the admitted internal-decomposition theorem.
local instance {R : Type u} [CommRing R] (J : Ideal R) :
    SetLike.GradedMonoid (Ideal.AssociatedGraded.grade J) :=
  GradedAlgebra.Quotient.setLikeGradedMonoid
    (ReesAlgebra.Grading.grade J) (Ideal.AssociatedGraded.definingIdeal J)

/-- The external direct-sum presentation of the associated-graded ideal algebra.
Using this presentation requires no choice of an internal homogeneous decomposition. -/
abbrev GradedRing {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :=
  DirectSum ℕ (fun n ↦ Ideal.AssociatedGraded.grade (I.ideal U) n)

/-- Restrict a transition-kernel section using the actual kernel sheaf. -/
def kernelRestrictionMap {X : Scheme.{u}} {I : X.IdealSheafData}
    (F : CoherentFormalModules X I) {U V : X.affineOpens} (i : V.1 ⟶ U.1) (n : ℕ) :
    KernelSection F U n →+ KernelSection F V n :=
  ((kernel (F.obj.stepMap n).hom).val.map i.op).hom.toAddMonoidHom

/-- The restriction on the external direct sum is assembled degree by degree. -/
def kernelDirectSumRestriction {X : Scheme.{u}} {I : X.IdealSheafData}
    (F : CoherentFormalModules X I) {U V : X.affineOpens} (i : V.1 ⟶ U.1) :
    KernelDirectSum F U →+ KernelDirectSum F V :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (fun n ↦ KernelSection F V n) n).comp (kernelRestrictionMap F i n)

@[simp]
theorem kernelDirectSumRestriction_of {X : Scheme.{u}} {I : X.IdealSheafData}
    (F : CoherentFormalModules X I) {U V : X.affineOpens} (i : V.1 ⟶ U.1)
    (n : ℕ) (x : KernelSection F U n) :
    kernelDirectSumRestriction F i (DirectSum.of _ n x) =
      DirectSum.of _ n (kernelRestrictionMap F i n x) := by
  simp [kernelDirectSumRestriction]

/-- Restriction carries the affine section ideal into the target section ideal. -/
theorem gradedRestriction_ideal_le {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (i : V.1 ⟶ U.1) :
    I.ideal U ≤ Ideal.comap (X.presheaf.map i.op).hom (I.ideal V) := by
  rw [← Ideal.map_le_iff_le_comap, I.map_ideal' i.op]

/-- Bundle the degreewise associated-graded restriction as an additive map.
Only membership certificates are used; no internal homogeneous decomposition is inverted. -/
def gradedRestrictionComponent {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (i : V.1 ⟶ U.1) (n : ℕ) :
    Ideal.AssociatedGraded.grade (I.ideal U) n →+
      Ideal.AssociatedGraded.grade (I.ideal V) n where
  toFun := Ideal.AssociatedGraded.mapGrade (I.ideal U) (I.ideal V)
    (X.presheaf.map i.op).hom (gradedRestriction_ideal_le I i) n
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

/-- The degreewise restriction preserves the homogeneous unit. -/
theorem gradedRestrictionComponent_one {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (i : V.1 ⟶ U.1) :
    gradedRestrictionComponent I i 0
        (GradedMonoid.GOne.one (A := fun n ↦ Ideal.AssociatedGraded.grade (I.ideal U) n)) =
      GradedMonoid.GOne.one (A := fun n ↦ Ideal.AssociatedGraded.grade (I.ideal V) n) := by
  apply Subtype.ext
  exact map_one (Ideal.AssociatedGraded.map (X.presheaf.map i.op).hom
    (gradedRestriction_ideal_le I i))

/-- The degreewise restriction preserves homogeneous multiplication. -/
theorem gradedRestrictionComponent_mul {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (i : V.1 ⟶ U.1) {d e : ℕ}
    (x : Ideal.AssociatedGraded.grade (I.ideal U) d)
    (y : Ideal.AssociatedGraded.grade (I.ideal U) e) :
    gradedRestrictionComponent I i (d + e)
        (GradedMonoid.GMul.mul (A := fun n ↦ Ideal.AssociatedGraded.grade (I.ideal U) n) x y) =
      GradedMonoid.GMul.mul (A := fun n ↦ Ideal.AssociatedGraded.grade (I.ideal V) n)
        (gradedRestrictionComponent I i d x)
        (gradedRestrictionComponent I i e y) := by
  apply Subtype.ext
  exact map_mul (Ideal.AssociatedGraded.map (X.presheaf.map i.op).hom
    (gradedRestriction_ideal_le I i)) x.val y.val

/-- The external graded algebra restriction, constructed on homogeneous generators.
The forward quotient-Rees map proves preservation of one and multiplication; its
internal grading equivalence and its inverse are never used to construct this map. -/
def gradedRingRestriction {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (i : V.1 ⟶ U.1) :
    GradedRing I U →+* GradedRing I V :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (fun n ↦ Ideal.AssociatedGraded.grade (I.ideal V) n) n).comp
      (gradedRestrictionComponent I i n))
    (by
      change DirectSum.of _ 0 _ = DirectSum.of _ 0 _
      exact congrArg (DirectSum.of _ 0) (gradedRestrictionComponent_one I i))
    (by
      intro d e x y
      exact (congrArg (DirectSum.of _ (d + e))
        (gradedRestrictionComponent_mul I i x y)).trans
          (DirectSum.of_mul_of _ _).symm)

/-- The external algebra restriction is exactly `mapGrade` on each summand. -/
@[simp]
theorem gradedRingRestriction_of {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.affineOpens} (i : V.1 ⟶ U.1) (n : ℕ)
    (r : Ideal.AssociatedGraded.grade (I.ideal U) n) :
    gradedRingRestriction I i (DirectSum.of _ n r) =
      DirectSum.of _ n (Ideal.AssociatedGraded.mapGrade (I.ideal U) (I.ideal V)
        (X.presheaf.map i.op).hom (gradedRestriction_ideal_le I i) n r) := by
  exact DirectSum.toSemiring_of
    (A := fun n ↦ Ideal.AssociatedGraded.grade (I.ideal U) n) _ _ _ n r

/-- A natural homogeneous action on the actual kernel sheaves. The representative law
is an equality in the *higher* stage: multiply any lift there, rather than comparing
only after projecting back down. It therefore specifies the natural action independently
of a comparison with an auxiliary completed module. Restriction is expressed using the
existing kernel-sheaf restriction maps and the external graded algebra map on all
finite sums, not merely on chosen homogeneous representatives. -/
structure NaturalAction {X : Scheme.{u}} (I : X.IdealSheafData)
    (F : CoherentFormalModules X I) where
  at_affine : ∀ U : X.affineOpens, DirectSum.Gmodule
    (fun n ↦ Ideal.AssociatedGraded.grade (I.ideal U) n)
    (fun n ↦ KernelSection F U n)
  smul_lift : ∀ (U : X.affineOpens) (d n : ℕ)
      (r : Ideal.AssociatedGraded.stage (I.ideal U) Γ(X, U.1) d)
      (x : KernelSection F U n)
      (y : (F.obj.obj (op (d + n + 1))).obj.val.obj (op U.1)),
    stageTransition F U (m := d + n + 1) (n := n + 1) (by omega) y =
      kernelInclusion F U n x →
    kernelInclusion F U (d + n) ((at_affine U).smul
      (Ideal.AssociatedGraded.stageClassLinear (I.ideal U) d r) x) =
      (r : Γ(X, U.1)) • y
  restriction : ∀ (U V : X.affineOpens) (i : V.1 ⟶ U.1)
      (r : GradedRing I U) (x : KernelDirectSum F U),
    letI := at_affine U
    letI := at_affine V
    kernelDirectSumRestriction F i (r • x) =
      gradedRingRestriction I i r • kernelDirectSumRestriction F i x

/-- The representative law computes the action from the implemented higher-stage
lift. In particular, its premise is never vacuous. -/
theorem NaturalAction.smul_affineStageLift {X : Scheme.{u}} {I : X.IdealSheafData}
    {F : CoherentFormalModules X I} (a : NaturalAction I F)
    (U : X.affineOpens) (d n : ℕ)
    (r : Ideal.AssociatedGraded.stage (I.ideal U) Γ(X, U.1) d)
    (x : KernelSection F U n) :
    kernelInclusion F U (d + n) ((a.at_affine U).smul
      (Ideal.AssociatedGraded.stageClassLinear (I.ideal U) d r) x) =
      (r : Γ(X, U.1)) • LimitQuotient.affineStageLift F U
        (d + n + 1) (n + 1) (kernelInclusion F U n x) := by
  apply a.smul_lift
  exact LimitQuotient.affineStageLift_projection F U (by omega) _

/-- The representative formula determines every homogeneous action uniquely.
The surjectivity of the canonical stage-class presentation is used only in this
Prop proof; it is not used to select representatives in a data definition. -/
theorem NaturalAction.smul_unique {X : Scheme.{u}} {I : X.IdealSheafData}
    {F : CoherentFormalModules X I} (a b : NaturalAction I F)
    (U : X.affineOpens) (d n : ℕ)
    (r : Ideal.AssociatedGraded.grade (I.ideal U) d) (x : KernelSection F U n) :
    (a.at_affine U).smul r x = (b.at_affine U).smul r x := by
  obtain ⟨r, rfl⟩ := Ideal.AssociatedGraded.stageClassLinear_surjective (I.ideal U) d r
  apply (ModuleCat.mono_iff_injective
    ((SheafOfModules.evaluation X.ringCatSheaf (op U.1)).map
      (Limits.kernel.ι (F.obj.stepMap (d + n)).hom))).mp inferInstance
  change kernelInclusion F U (d + n) _ = kernelInclusion F U (d + n) _
  rw [a.smul_affineStageLift, b.smul_affineStageLift]

/-- Extend the homogeneous action to finite sums, using Mathlib's external
`DirectSum` module construction. No inverse or decomposition is extracted. -/
@[implicit_reducible]
def moduleOfNaturalAction {X : Scheme.{u}} {I : X.IdealSheafData}
    {F : CoherentFormalModules X I} (a : NaturalAction I F) (U : X.affineOpens) :
    Module (GradedRing I U) (KernelDirectSum F U) := by
  letI := a.at_affine U
  infer_instance

/-- The actual transition-kernel direct sum, with its natural homogeneous action,
is locally finite over the associated-graded ideal algebra. Finiteness is imposed on
that direct sum itself, not on an independently chosen associated-graded model. -/
def IsFiniteType
    {X : Scheme.{u}} (I : X.IdealSheafData) (F : CoherentFormalModules X I) : Prop :=
  (∀ n : ℕ, (kernel (F.obj.stepMap n).hom).IsQuasicoherent) ∧
    ∃ a : NaturalAction I F, ∀ U : X.affineOpens,
      letI := moduleOfNaturalAction a U
      Module.Finite (GradedRing I U) (KernelDirectSum F U)

end TransitionKernelDirectSum

/-- On a Noetherian scheme, the transition kernels of a coherent formal module form a
finite-type graded quasi-coherent module over the associated graded ideal algebra. -/
theorem transitionKernelDirectSum_finite
    {X : Scheme.{u}} [IsNoetherian X] (I : X.IdealSheafData)
    (F : CoherentFormalModules X I) :
    TransitionKernelDirectSum.IsFiniteType I F := sorry

end AlgebraicGeometry.Scheme.CoherentFormalModules
