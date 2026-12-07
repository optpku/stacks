module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ContinuousRepresentation.DualNumber
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.LowDegree
public import ReasLib.RepresentationTheory.Homological.ContCohomology.ExtComparison
public import ReasLib.AlgebraicGeometry.FormalDeformation.ContinuousRepresentation.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.At
public import ReasLib.RepresentationTheory.Homological.ContCohomology.FiniteDimensional
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# Continuous representation deformations over the dual numbers

The framed dual-number extension defines a connecting class in continuous first cohomology.
Invariant endomorphisms act on the trivial lift by the maps `id + εψ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor
open CategoryTheory.Action.ModuleCat
open CategoryTheory.Action.ModuleCat.DiscreteModuleCat
open scoped DualNumber ChangeOfRings

universe u

namespace ContinuousRep

variable (Γ Λ k : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The ordinary linear representation underlying a residue representation. -/
def residueRepresentation (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) : Representation k Γ V :=
  toRepresentation (ofResidue Γ Λ k ρ0 hρ0)

/-- The residue representation is the endomorphism-valued view of its general-linear action. -/
theorem residueRepresentation_eq (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) :
    residueRepresentation Γ Λ k ρ0 hρ0 = toRepresentation (ofResidue Γ Λ k ρ0 hρ0) := rfl

/-- The conjugation action on the endomorphisms of a residue representation. -/
def endRepresentation (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) : Representation k Γ (Module.End k V) :=
  Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
    (residueRepresentation Γ Λ k ρ0 hρ0)

/-- The action on an endomorphism is conjugation by the residue action. -/
theorem endRepresentation_apply (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) (γ : Γ) (ψ : Module.End k V) :
    endRepresentation Γ Λ k ρ0 hρ0 γ ψ =
      residueRepresentation Γ Λ k ρ0 hρ0 γ ∘ₗ ψ ∘ₗ
        residueRepresentation Γ Λ k ρ0 hρ0 γ⁻¹ := rfl

/-- Invariant endomorphisms are precisely the endomorphisms commuting with the action. -/
theorem mem_endRepresentation_invariants_iff
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : Module.End k V) :
    ψ ∈ (endRepresentation Γ Λ k ρ0 hρ0).invariants ↔
      ∀ γ : Γ, ψ ∘ₗ (ρ0 γ).val = (ρ0 γ).val ∘ₗ ψ := by
  change (∀ γ, residueRepresentation Γ Λ k ρ0 hρ0 γ ∘ₗ ψ ∘ₗ
    residueRepresentation Γ Λ k ρ0 hρ0 γ⁻¹ = ψ) ↔ _
  rw [Representation.mem_linHom_invariants_iff_isIntertwining]
  constructor
  · intro h γ
    exact LinearMap.ext (h.isIntertwining γ)
  · intro h
    exact ⟨fun γ v ↦ LinearMap.congr_fun (h γ) v⟩

/-- The conjugation action has open point stabilizers. -/
theorem endDiscreteModule_openStabilizer
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    openStabilizer k Γ
      ((Rep.RepToAction k Γ).obj (Rep.of (endRepresentation Γ Λ k ρ0 hρ0))) := by
  intro ψ
  have h : IsLocallyConstant (fun g : Γ ↦ endRepresentation Γ Λ k ρ0 hρ0 g ψ) := by
    have h := hρ0.comp (fun a : LinearMap.GeneralLinearGroup k V ↦
      a.val.comp (ψ.comp (a⁻¹).val))
    change IsLocallyConstant (fun g : Γ ↦
      (ρ0 g).val.comp (ψ.comp (ρ0 g⁻¹).val))
    simpa only [Function.comp_def, _root_.map_inv] using h
  exact h.isOpen_fiber ψ

/-- The discrete continuous coefficient module of endomorphisms with the conjugation action. -/
def endDiscreteModule (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) : DiscreteModuleCat k Γ :=
  ⟨(Rep.RepToAction k Γ).obj (Rep.of (endRepresentation Γ Λ k ρ0 hρ0)),
    endDiscreteModule_openStabilizer Γ Λ k ρ0 hρ0⟩

/-- The underlying action of the endomorphism coefficient is the conjugation representation. -/
theorem endDiscreteModule_obj (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) :
    (endDiscreteModule Γ Λ k ρ0 hρ0).obj =
      (Rep.RepToAction k Γ).obj (Rep.of (endRepresentation Γ Λ k ρ0 hρ0)) := rfl

/-- The conjugation coefficient of a finite-dimensional representation is finite-dimensional. -/
instance instFiniteDimensionalEndDiscreteModule
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    FiniteDimensional k (endDiscreteModule Γ Λ k ρ0 hρ0).obj.V := by
  change FiniteDimensional k (Module.End k V)
  infer_instance

/-- The linear endomorphism `id + εψ` on the scalar-extended module. -/
def idAddEps (ψ : Module.End k V) :
    Module.End (ArtinianLocalAlgCat.dualNumber Λ k).carrier (trivialModule Λ k V) :=
  let epsilon : (ArtinianLocalAlgCat.dualNumber Λ k).carrier := DualNumber.eps
  LinearMap.id + epsilon • extendEnd Λ k V ψ

/-- The perturbation of the identity is the sum of the identity and the scalar-extended map
multiplied by the dual-number generator. -/
theorem idAddEps_def (ψ : Module.End k V) :
    idAddEps Λ k ψ =
      (let epsilon : (ArtinianLocalAlgCat.dualNumber Λ k).carrier := DualNumber.eps
       LinearMap.id + epsilon • extendEnd Λ k V ψ) := rfl

/-- An invariant endomorphism induces an equivariant perturbation of the identity. -/
theorem idAddEps_equivariant (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants)
    (γ : Γ) (m : trivialModule Λ k V) :
    idAddEps Λ k ψ.val ((trivialRho Γ Λ k ρ0 γ).val m) =
      (trivialRho Γ Λ k ρ0 γ).val (idAddEps Λ k ψ.val m) := by
  sorry

/-- The perturbations `id + εψ` and `id − εψ` are inverse linear maps. -/
theorem idAddEps_comp_neg (ψ : Module.End k V) :
    idAddEps Λ k (-ψ) ∘ₗ idAddEps Λ k ψ = LinearMap.id := by
  sorry

/-- A perturbation of the identity by the dual-number generator induces a base-change
isomorphism over the identity of the coefficient ring. -/
theorem idAddEps_isBaseChange
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : Module.End k V) :
    IsBaseChangeAlong (X := trivialDeformationObj Γ Λ k ρ0 hρ0)
      (Y := trivialDeformationObj Γ Λ k ρ0 hρ0) (𝟙 _)
      (fun m ↦ idAddEps Λ k ψ m)
      (by intro a b; exact (idAddEps Λ k ψ).map_add a b)
      (by intro a m; exact (idAddEps Λ k ψ).map_smul a m) := by
  sorry

private theorem hom_ext {X Y : ContinuousRep Γ Λ k} {f g : X ⟶ Y}
    (hb : f.base = g.base) (hf : f.toFun = g.toFun) : f = g := by
  rcases f with ⟨fb, ff, fa, fs, fe, fi⟩
  rcases g with ⟨gb, gf, ga, gs, ge, gi⟩
  change fb = gb at hb
  cases hb
  change ff = gf at hf
  cases hf
  rfl

/-- The representation automorphism whose forward map is `id + εψ` and whose inverse map
is `id − εψ`. -/
def idAddEpsIso (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    trivialDeformationObj Γ Λ k ρ0 hρ0 ≅ trivialDeformationObj Γ Λ k ρ0 hρ0 where
  hom := Hom.of (𝟙 _)
    (fun m ↦ idAddEps Λ k ψ.val m)
    (by intro a b; exact (idAddEps Λ k ψ.val).map_add a b)
    (by intro a m; exact (idAddEps Λ k ψ.val).map_smul a m)
    (idAddEps_equivariant Γ Λ k ρ0 hρ0 ψ)
    (idAddEps_isBaseChange Γ Λ k ρ0 hρ0 ψ.val)
  inv := Hom.of (𝟙 _)
    (fun m ↦ idAddEps Λ k (-ψ).val m)
    (by intro a b; exact (idAddEps Λ k (-ψ).val).map_add a b)
    (by intro a m; exact (idAddEps Λ k (-ψ).val).map_smul a m)
    (idAddEps_equivariant Γ Λ k ρ0 hρ0 (-ψ))
    (idAddEps_isBaseChange Γ Λ k ρ0 hρ0 (-ψ).val)
  hom_inv_id := by
    apply hom_ext Γ Λ k
    · exact Category.id_comp _
    · funext m
      exact LinearMap.congr_fun (idAddEps_comp_neg Λ k ψ.val) m
  inv_hom_id := by
    apply hom_ext Γ Λ k
    · exact Category.id_comp _
    · funext m
      change idAddEps Λ k ψ.val (idAddEps Λ k (-ψ.val) m) = m
      simpa only [neg_neg, LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun (idAddEps_comp_neg Λ k (-ψ.val)) m

/-- The forward map of the representation automorphism is `id + εψ`. -/
theorem idAddEpsIso_hom (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    (idAddEpsIso Γ Λ k ρ0 hρ0 ψ).hom.toFun = fun m ↦ idAddEps Λ k ψ.val m := rfl

private theorem idAddEpsIso_vertical (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    (forget Γ Λ k).IsHomLift (𝟙 (ArtinianLocalAlgCat.dualNumber Λ k))
      (idAddEpsIso Γ Λ k ρ0 hρ0 ψ).hom := by
  exact IsHomLift.of_fac (forget Γ Λ k) _ _ rfl rfl rfl

/-- An invariant perturbation of the identity fixes the retraction to the residue object. -/
theorem idAddEpsIso_infinitesimal
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    Fiber.isoMk (idAddEpsIso Γ Λ k ρ0 hρ0 ψ)
        (by exact idAddEpsIso_vertical Γ Λ k ρ0 hρ0 ψ) ∈
      infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
        (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0) := by
  sorry

/-- The infinitesimal automorphism associated to an invariant endomorphism by `ψ ↦ id + εψ`. -/
def infAutOfInvariants (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
      (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0) :=
  ⟨Fiber.isoMk (idAddEpsIso Γ Λ k ρ0 hρ0 ψ)
    (by exact idAddEpsIso_vertical Γ Λ k ρ0 hρ0 ψ),
    idAddEpsIso_infinitesimal Γ Λ k ρ0 hρ0 ψ⟩

/-- The underlying module map of the associated infinitesimal automorphism is `id + εψ`. -/
theorem infAutOfInvariants_spec (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    (Fiber.fiberInclusion.map (infAutOfInvariants Γ Λ k ρ0 hρ0 ψ).val.hom).toFun =
      fun m ↦ idAddEps Λ k ψ.val m := rfl

/-- Addition of invariant endomorphisms corresponds to composition of infinitesimal
representation automorphisms. -/
theorem infAutOfInvariants_map_add (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (ψ φ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    infAutOfInvariants Γ Λ k ρ0 hρ0 (ψ + φ) =
      infAutOfInvariants Γ Λ k ρ0 hρ0 ψ * infAutOfInvariants Γ Λ k ρ0 hρ0 φ := by
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of `ε` on the trivial scalar extension: `(a + bε) ⊗ v ↦ b • v`.
This uses the tensor-product universal map, without selecting a preimage. -/
def trivialEpsCoeff : trivialModule Λ k V →+ V := by
  let p : ((ModuleCat.restrictScalars
      (ArtinianLocalAlgCat.residueToDualNumber Λ k).hom.toRingHom).obj
      (ModuleCat.of (DualNumber k) (DualNumber k))) →ₗ[k] k :=
    { toFun := TrivSqZeroExt.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        change ∀ (a : k) (b : DualNumber k),
          ((TrivSqZeroExt.inl a : DualNumber k) * b).snd = a * b.snd
        intro a b
        simp [TrivSqZeroExt.snd_mul] }
  exact (TensorProduct.lift ((LinearMap.lsmul k V).comp p)).toAddMonoidHom

omit [FiniteDimensional k V] in
/-- Computing the coefficient of `ε` on a pure tensor. -/
theorem trivialEpsCoeff_tmul (a : DualNumber k) (v : V) :
    trivialEpsCoeff Λ k (a ⊗ₜ[k,
      (ArtinianLocalAlgCat.residueToDualNumber Λ k).hom.toRingHom] v) = a.snd • v := rfl

/-- The infinitesimal coordinate of `φ` is the coefficient of `ε` in
`φ (1 ⊗ v) − 1 ⊗ v`. -/
def infinitesimalCoefficient (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (φ : infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
      (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0)) (v : V) : V :=
  let f : trivialModule Λ k V → trivialModule Λ k V :=
    (Fiber.fiberInclusion.map φ.val.hom).toFun
  trivialEpsCoeff Λ k (f (trivialIncl Λ k V v) - trivialIncl Λ k V v)

/-- The explicit infinitesimal coordinate is linear, commutes with the residue action,
and characterizes the perturbation `id + εψ`. -/
theorem infinitesimalCoefficient_spec (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (φ : infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
      (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0)) :
    IsLinearMap k (infinitesimalCoefficient Γ Λ k ρ0 hρ0 φ) ∧
      (∀ γ v, infinitesimalCoefficient Γ Λ k ρ0 hρ0 φ ((ρ0 γ).val v) =
        (ρ0 γ).val (infinitesimalCoefficient Γ Λ k ρ0 hρ0 φ v)) ∧
      (∀ ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants,
        (∀ v, infinitesimalCoefficient Γ Λ k ρ0 hρ0 φ v = ψ.val v) ↔
          φ = infAutOfInvariants Γ Λ k ρ0 hρ0 ψ) := by
  sorry

/-- Recover the invariant endomorphism by taking the coefficient of `ε` in `φ − id`. -/
def invariantsOfInfAut (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (φ : infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
      (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0)) :
    (endRepresentation Γ Λ k ρ0 hρ0).invariants :=
  ⟨IsLinearMap.mk' _ (infinitesimalCoefficient_spec Γ Λ k ρ0 hρ0 φ).1,
    (mem_endRepresentation_invariants_iff Γ Λ k ρ0 hρ0 _).2
      (fun γ ↦ LinearMap.ext ((infinitesimalCoefficient_spec Γ Λ k ρ0 hρ0 φ).2.1 γ))⟩

/-- The recovered endomorphism computes by the coefficient formula. -/
theorem invariantsOfInfAut_apply (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (φ : infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
      (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0)) (v : V) :
    (invariantsOfInfAut Γ Λ k ρ0 hρ0 φ).val v =
      infinitesimalCoefficient Γ Λ k ρ0 hρ0 φ v := rfl

/-- Coefficient extraction recovers the original invariant endomorphism. -/
theorem invariantsOfInfAut_infAutOfInvariants (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (ψ : (endRepresentation Γ Λ k ρ0 hρ0).invariants) :
    invariantsOfInfAut Γ Λ k ρ0 hρ0 (infAutOfInvariants Γ Λ k ρ0 hρ0 ψ) = ψ := by
  apply Subtype.ext
  exact LinearMap.ext (((infinitesimalCoefficient_spec Γ Λ k ρ0 hρ0
    (infAutOfInvariants Γ Λ k ρ0 hρ0 ψ)).2.2 ψ).mpr rfl)

/-- An infinitesimal automorphism is reconstructed from its explicit coefficient. -/
theorem infAutOfInvariants_invariantsOfInfAut (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0)
    (φ : infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
      (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0)) :
    infAutOfInvariants Γ Λ k ρ0 hρ0 (invariantsOfInfAut Γ Λ k ρ0 hρ0 φ) = φ :=
  (((infinitesimalCoefficient_spec Γ Λ k ρ0 hρ0 φ).2.2
    (invariantsOfInfAut Γ Λ k ρ0 hρ0 φ)).mp (fun _ ↦ rfl)).symm

/-- Invariant endomorphisms biject with infinitesimal automorphisms via `ψ ↦ id + εψ`. -/
theorem infAutOfInvariants_bijective (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) :
    Function.Bijective (infAutOfInvariants Γ Λ k ρ0 hρ0) := by
  constructor
  · intro ψ χ h
    simpa only [invariantsOfInfAut_infAutOfInvariants] using
      congrArg (invariantsOfInfAut Γ Λ k ρ0 hρ0) h
  · intro φ
    exact ⟨invariantsOfInfAut Γ Λ k ρ0 hρ0 φ,
      infAutOfInvariants_invariantsOfInfAut Γ Λ k ρ0 hρ0 φ⟩


/-- A locally constant additive one-cocycle for the conjugation action on endomorphisms.

The `one` field is kept explicit: it is part of the data used by the dual-number
representation below, rather than being recovered by a choice from the cocycle equation. -/
structure ContinuousOneCocycle
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) where
  toFun : Γ → Module.End k V
  locallyConstant : IsLocallyConstant toFun
  one : toFun 1 = 0
  cocycle : ∀ γ δ, toFun (γ * δ) =
    toFun γ + endRepresentation Γ Λ k ρ0 hρ0 γ (toFun δ)

instance (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) :
    CoeFun (ContinuousOneCocycle Γ Λ k ρ0 hρ0) (fun _ ↦ Γ → Module.End k V) :=
  ⟨ContinuousOneCocycle.toFun⟩

set_option backward.privateInPublic true

private def idAddEpsLinearEquiv (ψ : Module.End k V) :
    trivialModule Λ k V ≃ₗ[(ArtinianLocalAlgCat.dualNumber Λ k).carrier]
      trivialModule Λ k V where
  toFun := idAddEps Λ k ψ
  invFun := idAddEps Λ k (-ψ)
  map_add' := (idAddEps Λ k ψ).map_add
  map_smul' := (idAddEps Λ k ψ).map_smul
  left_inv := by
    intro m
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (idAddEps_comp_neg Λ k ψ) m
  right_inv := by
    intro m
    change idAddEps Λ k ψ (idAddEps Λ k (-ψ) m) = m
    simpa only [neg_neg, LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (idAddEps_comp_neg Λ k (-ψ)) m

private def cocycleLiftValue
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) (γ : Γ) :
    LinearMap.GeneralLinearGroup (ArtinianLocalAlgCat.dualNumber Λ k).carrier
      (trivialModule Λ k V) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    ((LinearMap.GeneralLinearGroup.toLinearEquiv (trivialRho Γ Λ k ρ0 γ)).trans
      (idAddEpsLinearEquiv Λ k (c γ)))

/-- The identity law for the explicit cocycle lift. -/
private theorem cocycleLiftValue_one
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    cocycleLiftValue Γ Λ k ρ0 hρ0 c 1 = 1 := by
  sorry

/-- The multiplication law for the explicit cocycle lift. -/
private theorem cocycleLiftValue_mul
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0)
    (γ δ : Γ) :
    cocycleLiftValue Γ Λ k ρ0 hρ0 c (γ * δ) =
      cocycleLiftValue Γ Λ k ρ0 hρ0 c γ * cocycleLiftValue Γ Λ k ρ0 hρ0 c δ := by
  sorry

private def cocycleLiftRho
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    Γ →* LinearMap.GeneralLinearGroup (ArtinianLocalAlgCat.dualNumber Λ k).carrier
      (trivialModule Λ k V) where
  toFun := cocycleLiftValue Γ Λ k ρ0 hρ0 c
  map_one' := cocycleLiftValue_one Γ Λ k ρ0 hρ0 c
  map_mul' := cocycleLiftValue_mul Γ Λ k ρ0 hρ0 c

/-- The explicit lift is continuous because its value is assembled from the locally constant
cocycle and the given locally constant residue representation. -/
private theorem cocycleLiftRho_continuous
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    IsContinuousDiscrete (cocycleLiftRho Γ Λ k ρ0 hρ0 c) := by
  sorry

private def cocycleLiftObj
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) : ContinuousRep Γ Λ k :=
  of (ArtinianLocalAlgCat.dualNumber Λ k)
    (ModuleCat.of (ArtinianLocalAlgCat.dualNumber Λ k).carrier (trivialModule Λ k V))
    (trivialModule_finiteProjective Λ k)
    (cocycleLiftRho Γ Λ k ρ0 hρ0 c)
    (cocycleLiftRho_continuous Γ Λ k ρ0 hρ0 c)


set_option backward.isDefEq.respectTransparency false in
/-- The residue coefficient on the trivial scalar extension: `(a + bε) ⊗ v ↦ a • v`.
This is the explicit reduction map used to frame a cocycle lift. -/
def trivialResidueCoeff : trivialModule Λ k V →+ V := by
  let p : ((ModuleCat.restrictScalars
      (ArtinianLocalAlgCat.residueToDualNumber Λ k).hom.toRingHom).obj
      (ModuleCat.of (DualNumber k) (DualNumber k))) →ₗ[k] k :=
    { toFun := TrivSqZeroExt.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        change ∀ (a : k) (b : DualNumber k),
          ((TrivSqZeroExt.inl a : DualNumber k) * b).fst = a * b.fst
        intro a b
        simp [TrivSqZeroExt.fst_mul] }
  exact (TensorProduct.lift ((LinearMap.lsmul k V).comp p)).toAddMonoidHom

omit [FiniteDimensional k V] in
/-- Computation of the residue coefficient on a pure tensor. -/
theorem trivialResidueCoeff_tmul (a : DualNumber k) (v : V) :
    trivialResidueCoeff Λ k (a ⊗ₜ[k,
      (ArtinianLocalAlgCat.residueToDualNumber Λ k).hom.toRingHom] v) = a.fst • v := rfl

private theorem trivialResidueCoeff_smul
    (a : (ArtinianLocalAlgCat.dualNumber Λ k).carrier)
    (m : trivialModule Λ k V) :
    trivialResidueCoeff Λ k (a • m) =
      (ArtinianLocalAlgCat.Hom.toRingHom
        (ArtinianLocalAlgCat.dualNumberToResidue Λ k) a) •
        trivialResidueCoeff Λ k m := by
  sorry

private theorem cocycleLiftToResidue_equivariant
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    ∀ (γ : Γ) (m : trivialModule Λ k V),
      trivialResidueCoeff Λ k
          ((cocycleLiftRho Γ Λ k ρ0 hρ0 c γ).val m) =
        (ρ0 γ).val (trivialResidueCoeff Λ k m) := by
  sorry

private theorem cocycleLiftToResidue_isBaseChange
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    IsBaseChangeAlong
      (X := cocycleLiftObj Γ Λ k ρ0 hρ0 c) (Y := ofResidue Γ Λ k ρ0 hρ0)
      (ArtinianLocalAlgCat.dualNumberToResidue Λ k)
      (trivialResidueCoeff Λ k)
      (by intro a b; exact (trivialResidueCoeff Λ k).map_add a b)
      (trivialResidueCoeff_smul Λ k) := by
  sorry

private def cocycleLiftToResidue
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    cocycleLiftObj Γ Λ k ρ0 hρ0 c ⟶ ofResidue Γ Λ k ρ0 hρ0 :=
  Hom.of (ArtinianLocalAlgCat.dualNumberToResidue Λ k)
    (trivialResidueCoeff Λ k)
    (by intro a b; exact (trivialResidueCoeff Λ k).map_add a b)
    (trivialResidueCoeff_smul Λ k)
    (cocycleLiftToResidue_equivariant Γ Λ k ρ0 hρ0 c)
    (cocycleLiftToResidue_isBaseChange Γ Λ k ρ0 hρ0 c)

/-- The dual-number representation obtained from a continuous additive one-cocycle.
The underlying action is the explicit formula
`(1 + ε c(γ)) ρ₀(γ)`; no representative or inverse is selected by choice. -/
def dualNumberLiftOfCocycle
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    (deformationForget Γ Λ k ρ0 hρ0).Fiber
      (ArtinianLocalAlgCat.dualNumber Λ k) :=
  Fiber.mk
    (rfl : (deformationForget Γ Λ k ρ0 hρ0).obj
      (Over.mk (cocycleLiftToResidue Γ Λ k ρ0 hρ0 c)) =
        ArtinianLocalAlgCat.dualNumber Λ k)

/-- The cocycle lift is represented by the explicit framed object used in its definition. -/
theorem dualNumberLiftOfCocycle_obj
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    Fiber.fiberInclusion.obj (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c) =
      Over.mk (cocycleLiftToResidue Γ Λ k ρ0 hρ0 c) := rfl

/-- The cocycle lift has the prescribed residue framing and is continuous.  The remaining
coefficient identities are named propositions so that the H¹ comparison can use them without
burying a data construction in an anonymous proof. -/
theorem dualNumberLiftOfCocycle_framing
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    IsContinuousDiscrete
        (ContinuousRep.ρ
          (Fiber.fiberInclusion.obj
            (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c)).left) ∧
      Function.Surjective
        ((dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c).val.hom.toFun) := by
  constructor
  · exact cocycleLiftRho_continuous Γ Λ k ρ0 hρ0 c
  · intro v
    change V at v
    refine ⟨trivialIncl Λ k V v, ?_⟩
    change (1 : k) • v = v
    exact one_smul k v

-- Module visibility justification: private extension constructions occur in the body of
-- the public connecting class, so Lean must retain their implementations on export.
set_option backward.privateInPublic true

private def liftScalarMap
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    k →+* x.val.left.base.carrier :=
  ((ArtinianLocalAlgCat.residueToDualNumber Λ k) ≫ eqToHom x.property.symm).hom.toRingHom

private def liftModule
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    ModuleCat k :=
  (ModuleCat.restrictScalars (liftScalarMap Γ Λ k ρ0 hρ0 x)).obj x.val.left.module

private def liftScalarEnd
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k })
    (a : x.val.left.base.carrier) :
    Module.End k (liftModule Γ Λ k ρ0 hρ0 x) :=
  ((ModuleCat.restrictScalars (liftScalarMap Γ Λ k ρ0 hρ0 x)).map
    (ModuleCat.ofHom (a • (LinearMap.id : Module.End x.val.left.base.carrier
      x.val.left.module)))).hom

private def liftEps
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    Module.End k (liftModule Γ Λ k ρ0 hρ0 x) :=
  liftScalarEnd Γ Λ k ρ0 hρ0 x
    ((eqToHom x.property.symm : ArtinianLocalAlgCat.dualNumber Λ k ⟶ x.val.left.base).hom
      DualNumber.eps)

private def liftRepresentation
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    Representation k Γ (liftModule Γ Λ k ρ0 hρ0 x) :=
  ((Rep.ActionToRep k Γ).obj
    (((ModuleCat.restrictScalars (liftScalarMap Γ Λ k ρ0 hρ0 x)).mapAction Γ).obj
      ((Rep.RepToAction x.val.left.base.carrier Γ).obj
        (Rep.of (toRepresentation x.val.left))))).ρ

private def residueScalarMap
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    x.val.left.base.carrier →+* k := x.val.hom.base.hom.toRingHom

private def liftFraming
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    liftModule Γ Λ k ρ0 hρ0 x → V := x.val.hom.toFun

private theorem dualNumberReduction_laws
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    (∀ (a : k) (m : liftModule Γ Λ k ρ0 hρ0 x),
      liftFraming Γ Λ k ρ0 hρ0 x (a • m) = a • liftFraming Γ Λ k ρ0 hρ0 x m) ∧
    (∀ (r : x.val.left.base.carrier) (a : k) (m : liftModule Γ Λ k ρ0 hρ0 x),
      (residueScalarMap Γ Λ k ρ0 hρ0 x r * a) • liftEps Γ Λ k ρ0 hρ0 x m =
        a • liftEps Γ Λ k ρ0 hρ0 x (liftScalarEnd Γ Λ k ρ0 hρ0 x r m)) ∧
    Function.Surjective (liftFraming Γ Λ k ρ0 hρ0 x) := by
  sorry

private def dualNumberReduction
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    liftModule Γ Λ k ρ0 hρ0 x →ₗ[k] V where
  toFun := liftFraming Γ Λ k ρ0 hρ0 x
  map_add' := by intro a b; exact x.val.hom.map_add a b
  map_smul' := (dualNumberReduction_laws Γ Λ k ρ0 hρ0 x).1

private def residueBaseChange
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    ModuleCat k :=
  (ModuleCat.extendScalars (residueScalarMap Γ Λ k ρ0 hρ0 x)).obj x.val.left.module

private def residueBaseChangeIso
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    residueBaseChange Γ Λ k ρ0 hρ0 x ≅ ModuleCat.of k V :=
  @asIso (ModuleCat k) _ _ _
    (inducedAlong x.val.hom.base x.val.hom.toFun x.val.hom.map_add x.val.hom.map_smul)
    x.val.hom.isBaseChange

private def epsilonPair
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    k →+ x.val.left.module →+ liftModule Γ Λ k ρ0 hρ0 x where
  toFun a :=
    { toFun := fun m ↦ a • liftEps Γ Λ k ρ0 hρ0 x m
      map_zero' := by
        exact (congrArg (fun m : liftModule Γ Λ k ρ0 hρ0 x ↦ a • m)
          (liftEps Γ Λ k ρ0 hρ0 x).map_zero).trans (smul_zero a)
      map_add' := by
        intro m n
        exact (congrArg (fun v : liftModule Γ Λ k ρ0 hρ0 x ↦ a • v)
          ((liftEps Γ Λ k ρ0 hρ0 x).map_add m n)).trans (smul_add a _ _) }
  map_zero' := by ext m; exact zero_smul k _
  map_add' := by intro a b; ext m; exact add_smul a b _

private def epsilonDescendAdd
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    residueBaseChange Γ Λ k ρ0 hρ0 x →+ liftModule Γ Λ k ρ0 hρ0 x :=
  TensorProduct.liftAddHom (R := x.val.left.base.carrier)
    (M := (ModuleCat.restrictScalars (residueScalarMap Γ Λ k ρ0 hρ0 x)).obj (ModuleCat.of k k))
    (epsilonPair Γ Λ k ρ0 hρ0 x)
    (by intro r a m; exact (dualNumberReduction_laws Γ Λ k ρ0 hρ0 x).2.1 r a m)

private def epsilonDescend
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    residueBaseChange Γ Λ k ρ0 hρ0 x →ₗ[k] liftModule Γ Λ k ρ0 hρ0 x where
  toFun := epsilonDescendAdd Γ Λ k ρ0 hρ0 x
  map_add' := (epsilonDescendAdd Γ Λ k ρ0 hρ0 x).map_add
  map_smul' a t := by
    induction t using TensorProduct.induction_on with
    | zero =>
      have hzero : a • (0 : residueBaseChange Γ Λ k ρ0 hρ0 x) = 0 := smul_zero a
      have hleft := (congrArg (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) hzero).trans
        (epsilonDescendAdd Γ Λ k ρ0 hρ0 x).map_zero
      have hright := (congrArg (fun m : liftModule Γ Λ k ρ0 hρ0 x ↦ a • m)
        (epsilonDescendAdd Γ Λ k ρ0 hρ0 x).map_zero).trans (smul_zero a)
      exact hleft.trans hright.symm
    | tmul b m =>
      change k at b
      change (a * b) • liftEps Γ Λ k ρ0 hρ0 x m =
        a • (b • liftEps Γ Λ k ρ0 hρ0 x m)
      exact mul_smul a b _
    | add t t' ht ht' =>
      change residueBaseChange Γ Λ k ρ0 hρ0 x at t t'
      have hsum : a • ((t : residueBaseChange Γ Λ k ρ0 hρ0 x) + t') = a • t + a • t' :=
        smul_add a t t'
      calc
        (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) (a • (t + t')) =
            (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) (a • t) +
              (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) (a • t') :=
          (congrArg (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) hsum).trans
            ((epsilonDescendAdd Γ Λ k ρ0 hρ0 x).map_add _ _)
        _ = a • (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) t +
              a • (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) t' := congrArg₂ (· + ·) ht ht'
        _ = a • (epsilonDescendAdd Γ Λ k ρ0 hρ0 x) (t + t') :=
          (smul_add a _ _).symm.trans
            (congrArg (fun m : liftModule Γ Λ k ρ0 hρ0 x ↦ a • m)
              ((epsilonDescendAdd Γ Λ k ρ0 hρ0 x).map_add t t').symm)

private def dualNumberKernelIncl
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    V →ₗ[k] liftModule Γ Λ k ρ0 hρ0 x :=
  (epsilonDescend Γ Λ k ρ0 hρ0 x).comp (residueBaseChangeIso Γ Λ k ρ0 hρ0 x).inv.hom

/-- The framing followed by the kernel inclusion recovers multiplication by `ε`.
This is a computation with the specified base-change isomorphism, independent of
exactness of the dual-number extension. -/
private theorem dualNumberKernelIncl_reduction
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k })
    (m : liftModule Γ Λ k ρ0 hρ0 x) :
    dualNumberKernelIncl Γ Λ k ρ0 hρ0 x
      (dualNumberReduction Γ Λ k ρ0 hρ0 x m) = liftEps Γ Λ k ρ0 hρ0 x m := by
  let e := residueBaseChangeIso Γ Λ k ρ0 hρ0 x
  let t : residueBaseChange Γ Λ k ρ0 hρ0 x :=
    (1 : k) ⊗ₜ[x.val.left.base.carrier, residueScalarMap Γ Λ k ρ0 hρ0 x] m
  have ht : e.hom.hom t = dualNumberReduction Γ Λ k ρ0 hρ0 x m := by
    have h := ((ModuleCat.extendRestrictScalarsAdj
      (residueScalarMap Γ Λ k ρ0 hρ0 x)).homEquiv x.val.left.module
        (ModuleCat.of k V)).apply_symm_apply
      (restrictAlong x.val.hom.base x.val.hom.toFun
        x.val.hom.map_add x.val.hom.map_smul)
    exact congrArg (fun f ↦ f.hom m) h
  have hi : e.inv.hom (e.hom.hom t) = t :=
    congrArg (fun f : residueBaseChange Γ Λ k ρ0 hρ0 x ⟶
      residueBaseChange Γ Λ k ρ0 hρ0 x ↦ f.hom t) e.hom_inv_id
  change (epsilonDescend Γ Λ k ρ0 hρ0 x)
    (e.inv.hom (dualNumberReduction Γ Λ k ρ0 hρ0 x m)) = _
  rw [← ht, hi]
  change (1 : k) • liftEps Γ Λ k ρ0 hρ0 x m = _
  exact one_smul k _

/-- A map commuting with both fixed endpoints also commutes with multiplication
by `ε`. This is the scalar compatibility needed to reconstruct a dual-number map
from an isomorphism of extensions. -/
private theorem liftEps_naturality_of_fixed_ends
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x y : { z : Over (ofResidue Γ Λ k ρ0 hρ0) // z.left.base = ArtinianLocalAlgCat.dualNumber Λ k })
    (f : liftModule Γ Λ k ρ0 hρ0 x →ₗ[k] liftModule Γ Λ k ρ0 hρ0 y)
    (hι : f.comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 y)
    (hα : (dualNumberReduction Γ Λ k ρ0 hρ0 y).comp f =
      dualNumberReduction Γ Λ k ρ0 hρ0 x) :
    f.comp (liftEps Γ Λ k ρ0 hρ0 x) = (liftEps Γ Λ k ρ0 hρ0 y).comp f := by
  ext m
  change f (liftEps Γ Λ k ρ0 hρ0 x m) = liftEps Γ Λ k ρ0 hρ0 y (f m)
  rw [← dualNumberKernelIncl_reduction Γ Λ k ρ0 hρ0 x m,
    ← dualNumberKernelIncl_reduction Γ Λ k ρ0 hρ0 y (f m)]
  exact (LinearMap.congr_fun hι (dualNumberReduction Γ Λ k ρ0 hρ0 x m)).trans
    (congrArg (dualNumberKernelIncl Γ Λ k ρ0 hρ0 y)
      (LinearMap.congr_fun hα m).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Fixing both ends forces compatibility with every dual-number scalar, since
`a + bε` acts as the sum of the residue action and `b` times the ε action. -/
private theorem liftScalarEnd_naturality_of_fixed_ends
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x y : { z : Over (ofResidue Γ Λ k ρ0 hρ0) // z.left.base = ArtinianLocalAlgCat.dualNumber Λ k })
    (f : liftModule Γ Λ k ρ0 hρ0 x →ₗ[k] liftModule Γ Λ k ρ0 hρ0 y)
    (hι : f.comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 y)
    (hα : (dualNumberReduction Γ Λ k ρ0 hρ0 y).comp f =
      dualNumberReduction Γ Λ k ρ0 hρ0 x)
    (a : DualNumber k) (m : liftModule Γ Λ k ρ0 hρ0 x) :
    f (liftScalarEnd Γ Λ k ρ0 hρ0 x
      ((eqToHom x.property.symm).hom a) m) =
    liftScalarEnd Γ Λ k ρ0 hρ0 y
      ((eqToHom y.property.symm).hom a) (f m) := by
  have hx (z : { z : Over (ofResidue Γ Λ k ρ0 hρ0) //
      z.left.base = ArtinianLocalAlgCat.dualNumber Λ k })
      (n : liftModule Γ Λ k ρ0 hρ0 z) :
      liftScalarEnd Γ Λ k ρ0 hρ0 z ((eqToHom z.property.symm).hom a) n =
        a.fst • n + a.snd • liftEps Γ Λ k ρ0 hρ0 z n := by
    have ha : a = TrivSqZeroExt.inl a.fst +
        TrivSqZeroExt.inl a.snd * (DualNumber.eps : DualNumber k) := by
      rw [DualNumber.eps, TrivSqZeroExt.inl_mul_inr]
      simpa using (TrivSqZeroExt.inl_fst_add_inr_snd_eq a).symm
    change z.val.left.module at n
    change ((eqToHom z.property.symm).hom a) • n = _
    conv_lhs => rw [ha, _root_.map_add, _root_.map_mul, add_smul, mul_smul]
    rfl
  rw [hx x m, hx y (f m), _root_.map_add, _root_.map_smul, _root_.map_smul]
  congr 1
  exact congrArg (fun n ↦ a.snd • n)
    (LinearMap.congr_fun (liftEps_naturality_of_fixed_ends Γ Λ k ρ0 hρ0 x y f hι hα) m)

private theorem dualNumberKernelIncl_laws
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    Function.Injective (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) ∧
    (dualNumberReduction Γ Λ k ρ0 hρ0 x).comp
      (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) = 0 ∧
    LinearMap.range (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) =
      LinearMap.ker (dualNumberReduction Γ Λ k ρ0 hρ0 x) := by
  sorry

private theorem dualNumberHomCoefficients_openStabilizer
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    openStabilizer k Γ ((Rep.RepToAction k Γ).obj
      (Rep.of (Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
        (liftRepresentation Γ Λ k ρ0 hρ0 x)))) := by
  intro f
  let r : LinearMap.GeneralLinearGroup x.val.left.base.carrier x.val.left.module →
      Module.End k (liftModule Γ Λ k ρ0 hρ0 x) := fun a ↦
    ((ModuleCat.restrictScalars (liftScalarMap Γ Λ k ρ0 hρ0 x)).map
      (ModuleCat.ofHom a.val)).hom
  have h := (x.val.left.continuous_ρ.prodMk hρ0).comp
    (fun a ↦ (r a.1).comp (f.comp (a.2⁻¹).val))
  have h' : IsLocallyConstant (fun g : Γ ↦
      Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
        (liftRepresentation Γ Λ k ρ0 hρ0 x) g f) := by
    change IsLocallyConstant (fun g : Γ ↦
      (r (x.val.left.ρ g)).comp (f.comp (ρ0 g⁻¹).val))
    simpa only [Function.comp_def, _root_.map_inv] using h
  exact h'.isOpen_fiber f

private def dualNumberHomCoefficients
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    DiscreteModuleCat k Γ :=
  ⟨(Rep.RepToAction k Γ).obj
    (Rep.of (Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
      (liftRepresentation Γ Λ k ρ0 hρ0 x))),
    dualNumberHomCoefficients_openStabilizer Γ Λ k ρ0 hρ0 x⟩

private theorem dualNumberHomMaps_equivariant
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    (∀ (γ : Γ) (f : Module.End k V),
      Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
        (liftRepresentation Γ Λ k ρ0 hρ0 x) γ
          ((dualNumberKernelIncl Γ Λ k ρ0 hρ0 x).comp f) =
      (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x).comp
        (endRepresentation Γ Λ k ρ0 hρ0 γ f)) ∧
    (∀ (γ : Γ) (f : V →ₗ[k] liftModule Γ Λ k ρ0 hρ0 x),
      endRepresentation Γ Λ k ρ0 hρ0 γ
        ((dualNumberReduction Γ Λ k ρ0 hρ0 x).comp f) =
      (dualNumberReduction Γ Λ k ρ0 hρ0 x).comp
        (Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
          (liftRepresentation Γ Λ k ρ0 hρ0 x) γ f)) := by
  sorry

private def dualNumberHomIncl
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    endDiscreteModule Γ Λ k ρ0 hρ0 ⟶ dualNumberHomCoefficients Γ Λ k ρ0 hρ0 x :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom
        { toFun := fun f ↦ (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x).comp f
          map_add' := by intro f g; exact LinearMap.comp_add _ _ _
          map_smul' := by intro a f; exact LinearMap.comp_smul _ _ _ }
      comm := by
        intro γ
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        exact ((dualNumberHomMaps_equivariant Γ Λ k ρ0 hρ0 x).1 γ f).symm }

private def dualNumberHomReduction
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    dualNumberHomCoefficients Γ Λ k ρ0 hρ0 x ⟶ endDiscreteModule Γ Λ k ρ0 hρ0 :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom
        { toFun := fun f ↦ (dualNumberReduction Γ Λ k ρ0 hρ0 x).comp f
          map_add' := by intro f g; exact LinearMap.comp_add _ _ _
          map_smul' := by intro a f; exact LinearMap.comp_smul _ _ _ }
      comm := by
        intro γ
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        exact ((dualNumberHomMaps_equivariant Γ Λ k ρ0 hρ0 x).2 γ f).symm }

private def dualNumberHomComplex
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    ShortComplex (DiscreteModuleCat k Γ) :=
  ShortComplex.mk (dualNumberHomIncl Γ Λ k ρ0 hρ0 x)
    (dualNumberHomReduction Γ Λ k ρ0 hρ0 x) (by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      change (dualNumberReduction Γ Λ k ρ0 hρ0 x).comp
        ((dualNumberKernelIncl Γ Λ k ρ0 hρ0 x).comp f) = 0
      rw [← LinearMap.comp_assoc, (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 x).2.1]
      exact LinearMap.zero_comp _)

private theorem dualNumberHomShortExact
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) // y.left.base = ArtinianLocalAlgCat.dualNumber Λ k }) :
    (dualNumberHomComplex Γ Λ k ρ0 hρ0 x).ShortExact := by
  sorry

private def identityCoefficient
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    trivialCoefficient k Γ ⟶ endDiscreteModule Γ Λ k ρ0 hρ0 :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom
        { toFun := fun a ↦ a • (LinearMap.id : Module.End k V)
          map_add' := fun a b ↦ add_smul a b _
          map_smul' := fun a b ↦ mul_smul a b _ }
      comm := by
        intro γ
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change k at a
        change a • (LinearMap.id : Module.End k V) =
          endRepresentation Γ Λ k ρ0 hρ0 γ (a • LinearMap.id)
        rw [(endRepresentation Γ Λ k ρ0 hρ0 γ).map_smul]
        congr 1
        change LinearMap.id = residueRepresentation Γ Λ k ρ0 hρ0 γ ∘ₗ
          LinearMap.id ∘ₗ residueRepresentation Γ Λ k ρ0 hρ0 γ⁻¹
        change (1 : Module.End k V) =
          (residueRepresentation Γ Λ k ρ0 hρ0 γ) *
            (residueRepresentation Γ Λ k ρ0 hρ0 γ⁻¹)
        rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one] }

-- Module visibility justification: the public connecting class uses private constructions
-- of its framed extension; their implementation names are excluded from the public API.
set_option backward.privateInPublic true in
/-- The connecting class of the identity for the endomorphism sequence obtained from a framed
representation over the dual numbers. -/
def tangentClassOfLift
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k)) :
    cohomologyObject k Γ 1 (endDiscreteModule Γ Λ k ρ0 hρ0) :=
  (Abelian.Ext.mk₀ (identityCoefficient Γ Λ k ρ0 hρ0)).comp
    (dualNumberHomShortExact Γ Λ k ρ0 hρ0 x).extClass (zero_add 1)

set_option backward.privateInPublic false

/-- Isomorphic framed representations over the dual numbers determine the same connecting
class of the identity. -/
theorem tangentClassOfLift_iso
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    {x y : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k)}
    (e : x ≅ y) :
    tangentClassOfLift Γ Λ k ρ0 hρ0 x = tangentClassOfLift Γ Λ k ρ0 hρ0 y := by
  sorry

/-- The connecting-class map from the canonical deformation tangent space to continuous first
cohomology with conjugation coefficients. -/
def tangentToH1
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0) →
      cohomologyObject k Γ 1 (endDiscreteModule Γ Λ k ρ0 hρ0) :=
  Quotient.lift (tangentClassOfLift Γ Λ k ρ0 hρ0)
    (by intro x y h; obtain ⟨e⟩ := h; exact tangentClassOfLift_iso Γ Λ k ρ0 hρ0 e)

/-- The cocycle lift is sent by the connecting-class map to the class extracted from its
framed dual-number object. -/
theorem dualNumberLiftOfCocycle_tangentClass
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    tangentToH1 Γ Λ k ρ0 hρ0
        (tangentSpaceAt.mk (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
          (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c)) =
      tangentClassOfLift Γ Λ k ρ0 hρ0
        (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c) := rfl

/-- The connecting-class map respects the canonical tangent-space vector-space operations. -/
theorem tangentToH1_isLinearMap
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    IsLinearMap k (tangentToH1 Γ Λ k ρ0 hρ0) := by
  sorry

/-- View a general continuous cocycle with conjugation coefficients as the cocycle used
by the explicit dual-number lift. -/
def conjugationCocycle
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousH1.cocycles (endDiscreteModule Γ Λ k ρ0 hρ0)) :
    ContinuousOneCocycle Γ Λ k ρ0 hρ0 where
  toFun := c.val
  locallyConstant := c.val.isLocallyConstant
  one := ContinuousH1.cocycle_one _ c
  cocycle := c.property

set_option backward.isDefEq.respectTransparency false in
/-- The tensor section `v ↦ 1 ⊗ v` of the explicit cocycle lift. -/
private def cocycleSection
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) :
    V →ₗ[k] liftModule Γ Λ k ρ0 hρ0 (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c) where
  toFun := trivialIncl Λ k V
  map_add' := by intro v w; exact TensorProduct.tmul_add _ _ _
  map_smul' := by
    intro a v
    exact ((ModuleCat.extendRestrictScalarsAdj
      (ArtinianLocalAlgCat.residueToDualNumber Λ k).hom.toRingHom).unit.app
      (ModuleCat.of k V)).hom.map_smul a v

private theorem cocycleSection_reduction
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) (v : V) :
    dualNumberReduction Γ Λ k ρ0 hρ0 (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c)
      (cocycleSection Γ Λ k ρ0 hρ0 c v) = v := by
  change (1 : k) • v = v
  exact one_smul k v

private theorem cocycleSection_kernelIncl
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) (v : V) :
    dualNumberKernelIncl Γ Λ k ρ0 hρ0 (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c) v =
      liftEps Γ Λ k ρ0 hρ0 (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c)
        (cocycleSection Γ Λ k ρ0 hρ0 c v) := by
  have h := dualNumberKernelIncl_reduction Γ Λ k ρ0 hρ0
    (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c) (cocycleSection Γ Λ k ρ0 hρ0 c v)
  simpa only [cocycleSection_reduction] using h

private theorem cocycleSection_action
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousOneCocycle Γ Λ k ρ0 hρ0) (γ : Γ) :
    Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
      (liftRepresentation Γ Λ k ρ0 hρ0 (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c)) γ
      (cocycleSection Γ Λ k ρ0 hρ0 c) =
      cocycleSection Γ Λ k ρ0 hρ0 c +
        (dualNumberKernelIncl Γ Λ k ρ0 hρ0 (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c)).comp
          (c γ) := by
  ext v
  change idAddEps Λ k (c γ)
      ((trivialRho Γ Λ k ρ0 γ).val
        (trivialIncl Λ k V ((ρ0 γ⁻¹).val v))) =
    cocycleSection Γ Λ k ρ0 hρ0 c v +
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c) (c γ v)
  rw [← trivialPushforward_equivariant Γ Λ k ρ0 hρ0]
  have hρ : (ρ0 γ).val ((ρ0 γ⁻¹).val v) = v := by
    change ((ρ0 γ) * (ρ0 γ⁻¹)).val v = v
    rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
    rfl
  rw [hρ, cocycleSection_kernelIncl Γ Λ k ρ0 hρ0 c]
  simp only [idAddEps, LinearMap.add_apply, LinearMap.id_apply]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The map of extensions is computed by `(f,a) ↦ εs ∘ f + a • s`, where
`s(v) = 1 ⊗ v`. The proved identity `εs = ι` gives the fixed kernel component;
the quotient component is `identityCoefficient`. Its values use no inverse map. -/
private def cocycleExtensionToHom
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousH1.cocycles (endDiscreteModule Γ Λ k ρ0 hρ0)) :
    ContinuousH1.extensionModule (endDiscreteModule Γ Λ k ρ0 hρ0) c ⟶
      dualNumberHomCoefficients Γ Λ k ρ0 hρ0
        (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c)) :=
  let x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) //
      y.left.base = ArtinianLocalAlgCat.dualNumber Λ k } :=
    dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c)
  let s := cocycleSection Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c)
  let i := (liftEps Γ Λ k ρ0 hρ0 x).comp s
  have hi : i = dualNumberKernelIncl Γ Λ k ρ0 hρ0 x := by
    ext v
    exact (cocycleSection_kernelIncl Γ Λ k ρ0 hρ0
      (conjugationCocycle Γ Λ k ρ0 hρ0 c) v).symm
  let F : (Module.End k V × k) →ₗ[k] (V →ₗ[k] liftModule Γ Λ k ρ0 hρ0 x) :=
    { toFun := fun p ↦ i.comp p.1 + p.2 • s
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, add_smul]
        abel
      map_smul' := by
        intro a p
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul,
          smul_add, smul_smul, smul_eq_mul, RingHom.id_apply] }
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom F
      comm := by
        intro γ
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        change Module.End k V × k at p
        change i.comp (endRepresentation Γ Λ k ρ0 hρ0 γ p.1 +
            p.2 • (conjugationCocycle Γ Λ k ρ0 hρ0 c γ)) + p.2 • s =
          Representation.linHom (residueRepresentation Γ Λ k ρ0 hρ0)
            (liftRepresentation Γ Λ k ρ0 hρ0 x) γ (i.comp p.1 + p.2 • s)
        rw [hi, _root_.map_add, _root_.map_smul,
          (dualNumberHomMaps_equivariant Γ Λ k ρ0 hρ0 x).1 γ p.1,
          cocycleSection_action Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c)]
        simp only [LinearMap.comp_add, LinearMap.comp_smul, smul_add]
        abel }

set_option backward.isDefEq.respectTransparency false in
/-- The connecting class of the explicit dual-number lift agrees with the extension-class
comparison for continuous cocycles. -/
theorem tangentClass_conjugationCocycle
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (c : ContinuousH1.cocycles (endDiscreteModule Γ Λ k ρ0 hρ0)) :
    tangentToH1 Γ Λ k ρ0 hρ0
        (tangentSpaceAt.mk (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
          (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0
            (conjugationCocycle Γ Λ k ρ0 hρ0 c))) =
      ContinuousH1.extensionClass (endDiscreteModule Γ Λ k ρ0 hρ0) c := by
  let x : { y : Over (ofResidue Γ Λ k ρ0 hρ0) //
      y.left.base = ArtinianLocalAlgCat.dualNumber Λ k } :=
    dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c)
  let φ : ContinuousH1.extensionComplex (endDiscreteModule Γ Λ k ρ0 hρ0) c ⟶
      dualNumberHomComplex Γ Λ k ρ0 hρ0 x :=
    { τ₁ := 𝟙 _
      τ₂ := cocycleExtensionToHom Γ Λ k ρ0 hρ0 c
      τ₃ := identityCoefficient Γ Λ k ρ0 hρ0
      comm₁₂ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change Module.End k V at f
        change (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x).comp f =
          ((liftEps Γ Λ k ρ0 hρ0 x).comp
            (cocycleSection Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c))).comp f +
            (0 : k) • cocycleSection Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c)
        rw [zero_smul, add_zero]
        ext v
        exact cocycleSection_kernelIncl Γ Λ k ρ0 hρ0
          (conjugationCocycle Γ Λ k ρ0 hρ0 c) (f v)
      comm₂₃ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        change Module.End k V × k at p
        apply LinearMap.ext
        intro v
        change dualNumberReduction Γ Λ k ρ0 hρ0 x
            (liftEps Γ Λ k ρ0 hρ0 x
                (cocycleSection Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c) (p.1 v)) +
              p.2 • cocycleSection Γ Λ k ρ0 hρ0 (conjugationCocycle Γ Λ k ρ0 hρ0 c) v) =
          p.2 • v
        rw [← cocycleSection_kernelIncl Γ Λ k ρ0 hρ0
            (conjugationCocycle Γ Λ k ρ0 hρ0 c) (p.1 v),
          _root_.map_add, _root_.map_smul,
          show dualNumberReduction Γ Λ k ρ0 hρ0 x
            (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x (p.1 v)) = 0 from
              LinearMap.congr_fun (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 x).2.1 (p.1 v),
          cocycleSection_reduction, zero_add] }
  have h := ShortComplex.ShortExact.extClass_naturality
    (ContinuousH1.extension_shortExact (endDiscreteModule Γ Λ k ρ0 hρ0) c)
    (dualNumberHomShortExact Γ Λ k ρ0 hρ0 x) φ
  change (ContinuousH1.extensionClass (endDiscreteModule Γ Λ k ρ0 hρ0) c).comp
    (Abelian.Ext.mk₀ (𝟙 (endDiscreteModule Γ Λ k ρ0 hρ0))) (add_zero 1) =
      (Abelian.Ext.mk₀ (identityCoefficient Γ Λ k ρ0 hρ0)).comp
        (dualNumberHomShortExact Γ Λ k ρ0 hρ0 x).extClass (zero_add 1) at h
  rw [Abelian.Ext.comp_mk₀_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- A framed lift has a linear section whose continuous action-difference
cocycle represents precisely its specified connecting class. -/
private theorem exists_section_cocycle
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k)) :
    ∃ (c : ContinuousH1.cocycles (endDiscreteModule Γ Λ k ρ0 hρ0))
      (s : V →ₗ[k] liftModule Γ Λ k ρ0 hρ0 x),
      (dualNumberReduction Γ Λ k ρ0 hρ0 x).comp s = LinearMap.id ∧
      (∀ g v, liftRepresentation Γ Λ k ρ0 hρ0 x g (s v) =
        dualNumberKernelIncl Γ Λ k ρ0 hρ0 x
          (((conjugationCocycle Γ Λ k ρ0 hρ0 c).toFun g) (residueRepresentation Γ Λ k ρ0 hρ0 g v)) +
        s (residueRepresentation Γ Λ k ρ0 hρ0 g v)) ∧
      ContinuousH1.extensionClass (endDiscreteModule Γ Λ k ρ0 hρ0) c =
        tangentClassOfLift Γ Λ k ρ0 hρ0 x := by
  obtain ⟨c, s, hs, hc, hclass⟩ := ContinuousH1.exists_cocycle_of_invariant_lift
    (endDiscreteModule Γ Λ k ρ0 hρ0)
    (dualNumberHomCoefficients Γ Λ k ρ0 hρ0 x)
    (endDiscreteModule Γ Λ k ρ0 hρ0)
    (dualNumberHomIncl Γ Λ k ρ0 hρ0 x)
    (dualNumberHomReduction Γ Λ k ρ0 hρ0 x)
    (dualNumberHomComplex Γ Λ k ρ0 hρ0 x).zero
    (dualNumberHomShortExact Γ Λ k ρ0 hρ0 x)
    (identityCoefficient Γ Λ k ρ0 hρ0)
  change V →ₗ[k] liftModule Γ Λ k ρ0 hρ0 x at s
  change (dualNumberReduction Γ Λ k ρ0 hρ0 x).comp s =
    (1 : k) • (LinearMap.id : Module.End k V) at hs
  refine ⟨c, s, ?_, ?_, hclass⟩
  · simpa only [one_smul] using hs
  · intro g v
    have h := LinearMap.congr_fun (hc g)
      (residueRepresentation Γ Λ k ρ0 hρ0 g v)
    change dualNumberKernelIncl Γ Λ k ρ0 hρ0 x
        (((conjugationCocycle Γ Λ k ρ0 hρ0 c).toFun g) (residueRepresentation Γ Λ k ρ0 hρ0 g v)) =
      liftRepresentation Γ Λ k ρ0 hρ0 x g
        (s (residueRepresentation Γ Λ k ρ0 hρ0 g⁻¹
          (residueRepresentation Γ Λ k ρ0 hρ0 g v))) -
        s (residueRepresentation Γ Λ k ρ0 hρ0 g v) at h
    rw [Representation.inv_self_apply] at h
    exact (eq_sub_iff_add_eq.mp h).symm

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the identity connecting classes detects the original self-extension,
with its two endpoints fixed. The section adjustment uses the actual coboundary sign. -/
private theorem exists_fixedEnds_equiv_of_tangentClass_eq
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x y : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k))
    (h : tangentClassOfLift Γ Λ k ρ0 hρ0 x = tangentClassOfLift Γ Λ k ρ0 hρ0 y) :
    ∃ e : liftModule Γ Λ k ρ0 hρ0 x ≃ₗ[k] liftModule Γ Λ k ρ0 hρ0 y,
      e.toLinearMap.comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) =
        dualNumberKernelIncl Γ Λ k ρ0 hρ0 y ∧
      (dualNumberReduction Γ Λ k ρ0 hρ0 y).comp e.toLinearMap =
        dualNumberReduction Γ Λ k ρ0 hρ0 x ∧
      ∀ g, e.toLinearMap.comp (liftRepresentation Γ Λ k ρ0 hρ0 x g) =
        (liftRepresentation Γ Λ k ρ0 hρ0 y g).comp e.toLinearMap := by
  obtain ⟨c, s, hs, hc, hcx⟩ := exists_section_cocycle Γ Λ k ρ0 hρ0 x
  obtain ⟨d, t, ht, hd, hdy⟩ := exists_section_cocycle Γ Λ k ρ0 hρ0 y
  let M := endDiscreteModule Γ Λ k ρ0 hρ0
  have hcd : ContinuousH1.classMap M c = ContinuousH1.classMap M d :=
    ContinuousH1.comparison_injective M (hcx.trans (h.trans hdy.symm))
  obtain ⟨m, hm⟩ := (ContinuousH1.classMap_eq_iff M c d).mp hcd
  change Module.End k V at m
  have hiG (z : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k))
      (g : Γ) :
      (liftRepresentation Γ Λ k ρ0 hρ0 z g).comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 z) =
        (dualNumberKernelIncl Γ Λ k ρ0 hρ0 z).comp (residueRepresentation Γ Λ k ρ0 hρ0 g) := by
    have hid : endRepresentation Γ Λ k ρ0 hρ0 g LinearMap.id = LinearMap.id := by
      ext v
      change residueRepresentation Γ Λ k ρ0 hρ0 g
        (residueRepresentation Γ Λ k ρ0 hρ0 g⁻¹ v) = v
      exact Representation.self_inv_apply _ g v
    have hh := (dualNumberHomMaps_equivariant Γ Λ k ρ0 hρ0 z).1 g LinearMap.id
    rw [hid, LinearMap.comp_id] at hh
    ext v
    have hv := LinearMap.congr_fun hh (residueRepresentation Γ Λ k ρ0 hρ0 g v)
    change liftRepresentation Γ Λ k ρ0 hρ0 z g
      (dualNumberKernelIncl Γ Λ k ρ0 hρ0 z
        (residueRepresentation Γ Λ k ρ0 hρ0 g⁻¹
          (residueRepresentation Γ Λ k ρ0 hρ0 g v))) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 z
        (residueRepresentation Γ Λ k ρ0 hρ0 g v) at hv
    rw [Representation.inv_self_apply] at hv
    exact hv
  let t' := t + (dualNumberKernelIncl Γ Λ k ρ0 hρ0 y).comp m
  have ht' : (dualNumberReduction Γ Λ k ρ0 hρ0 y).comp t' = LinearMap.id := by
    dsimp only [t']
    rw [LinearMap.comp_add, ← LinearMap.comp_assoc,
      (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 y).2.1, LinearMap.zero_comp, add_zero, ht]
  have hd' (g : Γ) (v : V) : liftRepresentation Γ Λ k ρ0 hρ0 y g (t' v) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 y
        (((conjugationCocycle Γ Λ k ρ0 hρ0 c).toFun g) (residueRepresentation Γ Λ k ρ0 hρ0 g v)) +
      t' (residueRepresentation Γ Λ k ρ0 hρ0 g v) := by
    have hm' := LinearMap.congr_fun (congrArg (fun a ↦ a.val g) hm)
      (residueRepresentation Γ Λ k ρ0 hρ0 g v)
    change residueRepresentation Γ Λ k ρ0 hρ0 g
        (m (residueRepresentation Γ Λ k ρ0 hρ0 g⁻¹
          (residueRepresentation Γ Λ k ρ0 hρ0 g v))) -
        m (residueRepresentation Γ Λ k ρ0 hρ0 g v) =
      ((conjugationCocycle Γ Λ k ρ0 hρ0 c).toFun g) (residueRepresentation Γ Λ k ρ0 hρ0 g v) -
        ((conjugationCocycle Γ Λ k ρ0 hρ0 d).toFun g) (residueRepresentation Γ Λ k ρ0 hρ0 g v) at hm'
    rw [Representation.inv_self_apply] at hm'
    have hm'' := congrArg (dualNumberKernelIncl Γ Λ k ρ0 hρ0 y) hm'
    rw [_root_.map_sub, _root_.map_sub] at hm''
    change liftRepresentation Γ Λ k ρ0 hρ0 y g
      (t v + dualNumberKernelIncl Γ Λ k ρ0 hρ0 y (m v)) = _
    rw [_root_.map_add, hd, show liftRepresentation Γ Λ k ρ0 hρ0 y g
        (dualNumberKernelIncl Γ Λ k ρ0 hρ0 y (m v)) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 y
        (residueRepresentation Γ Λ k ρ0 hρ0 g (m v)) from LinearMap.congr_fun (hiG y g) (m v)]
    change _ = dualNumberKernelIncl Γ Λ k ρ0 hρ0 y
      (((conjugationCocycle Γ Λ k ρ0 hρ0 c).toFun g) (residueRepresentation Γ Λ k ρ0 hρ0 g v)) +
      (t (residueRepresentation Γ Λ k ρ0 hρ0 g v) +
        dualNumberKernelIncl Γ Λ k ρ0 hρ0 y (m (residueRepresentation Γ Λ k ρ0 hρ0 g v)))
    have hz := sub_eq_sub_iff_add_eq_add.mp hm''
    simpa only [add_assoc, add_left_comm, add_comm] using
      congrArg (fun a ↦ a + t (residueRepresentation Γ Λ k ρ0 hρ0 g v)) hz
  exact ContinuousH1.exists_fixedEnds_equiv_of_compatible_sections
    (residueRepresentation Γ Λ k ρ0 hρ0)
    (liftRepresentation Γ Λ k ρ0 hρ0 x) (liftRepresentation Γ Λ k ρ0 hρ0 y)
    (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) (dualNumberReduction Γ Λ k ρ0 hρ0 x)
    (dualNumberKernelIncl Γ Λ k ρ0 hρ0 y) (dualNumberReduction Γ Λ k ρ0 hρ0 y)
    (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 x).1
    (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 y).1
    (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 x).2.1
    (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 y).2.1
    (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 x).2.2
    (dualNumberKernelIncl_laws Γ Λ k ρ0 hρ0 y).2.2
    s t' hs ht' (hiG x) (hiG y)
    (fun g ↦ ((conjugationCocycle Γ Λ k ρ0 hρ0 c).toFun g).comp (residueRepresentation Γ Λ k ρ0 hρ0 g)) hc hd'

set_option backward.isDefEq.respectTransparency false in
/-- A bijective semilinear map over a transported identity has invertible base change. -/
private theorem baseChange_of_bijective
    {Γ Λ k : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]
    {X Y : ContinuousRep Γ Λ k} (h : X.base = Y.base)
    (f : X.module → Y.module)
    (ha : ∀ a b, f (a + b) = f a + f b)
    (hs : ∀ (a : X.base.carrier) m, f (a • m) = (eqToHom h).hom a • f m)
    (hf : Function.Bijective f) :
    ContinuousRep.IsBaseChangeAlong (eqToHom h) f ha hs := by
  rcases X with ⟨A, M, hM, ρ, hρ⟩
  rcases Y with ⟨B, N, hN, τ, hτ⟩
  change A = B at h
  subst B
  let l : M →ₗ[A.carrier] N :=
    { toFun := f
      map_add' := ha
      map_smul' := hs }
  haveI : IsIso (ModuleCat.ofHom l) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hf
  change IsIso (((ModuleCat.extendRestrictScalarsAdj (RingHom.id A.carrier)).homEquiv M N).symm
    (ModuleCat.ofHom l))
  have heq : ((ModuleCat.extendRestrictScalarsAdj (RingHom.id A.carrier)).homEquiv M N).symm
      (ModuleCat.ofHom l) = (ModuleCat.extendScalarsId A.carrier).hom.app M ≫ ModuleCat.ofHom l := by
    apply ((ModuleCat.extendRestrictScalarsAdj (RingHom.id A.carrier)).homEquiv M N).injective
    rw [Equiv.apply_symm_apply]
    apply ModuleCat.hom_ext
    ext m
    change l m = l ((ModuleCat.extendScalarsId A.carrier).hom.app M ((1 : A.carrier) ⊗ₜ m))
    rw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  rw [heq]
  infer_instance


set_option backward.isDefEq.respectTransparency false in
/-- Transport the scalar compatibility back to the stored coefficient rings. -/
private theorem lift_map_smul_of_fixed_ends
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x y : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k))
    (f : liftModule Γ Λ k ρ0 hρ0 x →ₗ[k] liftModule Γ Λ k ρ0 hρ0 y)
    (hι : f.comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 y)
    (hα : (dualNumberReduction Γ Λ k ρ0 hρ0 y).comp f =
      dualNumberReduction Γ Λ k ρ0 hρ0 x)
    (a : x.val.left.base.carrier) (m : x.val.left.module) :
    f (a • m) = liftScalarEnd Γ Λ k ρ0 hρ0 y
      ((eqToHom (x.property.trans y.property.symm)).hom a) (f m) := by
  let b := (eqToHom x.property).hom a
  have hx : (eqToHom x.property.symm).hom b = a := by
    change (eqToHom x.property ≫ eqToHom x.property.symm).hom a = a
    rw [eqToHom_trans]
    rfl
  have hy : (eqToHom y.property.symm).hom b =
      (eqToHom (x.property.trans y.property.symm)).hom a := by
    change (eqToHom x.property ≫ eqToHom y.property.symm).hom a = _
    rw [eqToHom_trans]
  have h := liftScalarEnd_naturality_of_fixed_ends Γ Λ k ρ0 hρ0 x y f hι hα b m
  change f (liftScalarEnd Γ Λ k ρ0 hρ0 x ((eqToHom x.property.symm).hom b) m) =
    liftScalarEnd Γ Λ k ρ0 hρ0 y ((eqToHom y.property.symm).hom b) (f m) at h
  rw [hx, hy] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Package the given fixed-endpoint equivalence as the actual semilinear map;
the base arrow is the transported identity and base change is proved bijective. -/
private def fixedEndsHom
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x y : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k))
    (e : liftModule Γ Λ k ρ0 hρ0 x ≃ₗ[k] liftModule Γ Λ k ρ0 hρ0 y)
    (hι : e.toLinearMap.comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 y)
    (hα : (dualNumberReduction Γ Λ k ρ0 hρ0 y).comp e.toLinearMap =
      dualNumberReduction Γ Λ k ρ0 hρ0 x)
    (hG : ∀ g, e.toLinearMap.comp (liftRepresentation Γ Λ k ρ0 hρ0 x g) =
      (liftRepresentation Γ Λ k ρ0 hρ0 y g).comp e.toLinearMap) :
    x.val.left ⟶ y.val.left :=
  Hom.of (eqToHom (x.property.trans y.property.symm)) e
    e.map_add (lift_map_smul_of_fixed_ends Γ Λ k ρ0 hρ0 x y e.toLinearMap hι hα)
    (fun g m ↦ LinearMap.congr_fun (hG g) m)
    (baseChange_of_bijective (x.property.trans y.property.symm) e e.map_add
      (lift_map_smul_of_fixed_ends Γ Λ k ρ0 hρ0 x y e.toLinearMap hι hα) e.bijective)

/-- Every base map to the residue object is the specified residue map. -/
private theorem residue_base_unique {A : ArtinianLocalAlgCat Λ k}
    (f g : A ⟶ ArtinianLocalAlgCat.residue Λ k) : f = g := by
  have h (t : A ⟶ ArtinianLocalAlgCat.residue Λ k) (a : A.carrier) :
      t.hom a = ArtinianLocalAlgCat.toResidueHom A a := by
    have ht := congrArg (fun t ↦ t (IsLocalRing.residue A.carrier a)) t.residue_compat
    exact ht
  have hh : f.hom = g.hom := AlgHom.ext (fun a ↦ (h f a).trans (h g a).symm)
  rcases f with ⟨f, hf, hfr⟩
  rcases g with ⟨g, hg, hgr⟩
  change f = g at hh
  cases hh
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A fixed-endpoint equivariant equivalence gives an isomorphism in the original
framed deformation fiber. The inverse is the supplied linear inverse. -/
private theorem nonempty_fiberIso_of_fixed_ends
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x y : (deformationForget Γ Λ k ρ0 hρ0).Fiber (ArtinianLocalAlgCat.dualNumber Λ k))
    (e : liftModule Γ Λ k ρ0 hρ0 x ≃ₗ[k] liftModule Γ Λ k ρ0 hρ0 y)
    (hι : e.toLinearMap.comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 x) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 y)
    (hα : (dualNumberReduction Γ Λ k ρ0 hρ0 y).comp e.toLinearMap =
      dualNumberReduction Γ Λ k ρ0 hρ0 x)
    (hG : ∀ g, e.toLinearMap.comp (liftRepresentation Γ Λ k ρ0 hρ0 x g) =
      (liftRepresentation Γ Λ k ρ0 hρ0 y g).comp e.toLinearMap) : Nonempty (x ≅ y) := by
  have hι' : e.symm.toLinearMap.comp (dualNumberKernelIncl Γ Λ k ρ0 hρ0 y) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 x := by
    ext v
    change e.symm (dualNumberKernelIncl Γ Λ k ρ0 hρ0 y v) =
      dualNumberKernelIncl Γ Λ k ρ0 hρ0 x v
    apply e.injective
    rw [e.apply_symm_apply]
    exact (LinearMap.congr_fun hι v).symm
  have hα' : (dualNumberReduction Γ Λ k ρ0 hρ0 x).comp e.symm.toLinearMap =
      dualNumberReduction Γ Λ k ρ0 hρ0 y := by
    ext m
    have h := LinearMap.congr_fun hα (e.symm m)
    change dualNumberReduction Γ Λ k ρ0 hρ0 y (e (e.symm m)) =
      dualNumberReduction Γ Λ k ρ0 hρ0 x (e.symm m) at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hG' (g : Γ) : e.symm.toLinearMap.comp (liftRepresentation Γ Λ k ρ0 hρ0 y g) =
      (liftRepresentation Γ Λ k ρ0 hρ0 x g).comp e.symm.toLinearMap := by
    ext m
    apply e.injective
    have h := LinearMap.congr_fun (hG g) (e.symm m)
    change e (liftRepresentation Γ Λ k ρ0 hρ0 x g (e.symm m)) =
      liftRepresentation Γ Λ k ρ0 hρ0 y g (e (e.symm m)) at h
    rw [e.apply_symm_apply] at h
    exact (e.apply_symm_apply _).trans h.symm
  let f := fixedEndsHom Γ Λ k ρ0 hρ0 x y e hι hα hG
  let g := fixedEndsHom Γ Λ k ρ0 hρ0 y x e.symm hι' hα' hG'
  let E : x.val.left ≅ y.val.left :=
    { hom := f
      inv := g
      hom_inv_id := by
        apply hom_ext Γ Λ k
        · change eqToHom (x.property.trans y.property.symm) ≫
            eqToHom (y.property.trans x.property.symm) = 𝟙 _
          simp
        · funext m
          exact e.symm_apply_apply m
      inv_hom_id := by
        apply hom_ext Γ Λ k
        · change eqToHom (y.property.trans x.property.symm) ≫
            eqToHom (x.property.trans y.property.symm) = 𝟙 _
          simp
        · funext m
          exact e.apply_symm_apply m }
  have hw : E.hom ≫ y.val.hom = x.val.hom := by
    apply hom_ext Γ Λ k
    · exact residue_base_unique Λ k _ _
    · funext m
      exact LinearMap.congr_fun hα m
  let O : x.val ≅ y.val := Over.isoMk E hw
  have hv : (deformationForget Γ Λ k ρ0 hρ0).IsHomLift
      (𝟙 (ArtinianLocalAlgCat.dualNumber Λ k)) O.hom := by
    apply IsHomLift.of_fac' _ _ _ x.property y.property
    change eqToHom (x.property.trans y.property.symm) =
      eqToHom x.property ≫ 𝟙 _ ≫ eqToHom y.property.symm
    simp
  exact ⟨Fiber.isoMk O hv⟩

/-- Equality of connecting classes detects isomorphism of framed dual-number lifts. -/
theorem tangentToH1_injective
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    Function.Injective (tangentToH1 Γ Λ k ρ0 hρ0) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  change tangentClassOfLift Γ Λ k ρ0 hρ0 x = tangentClassOfLift Γ Λ k ρ0 hρ0 y at h
  obtain ⟨e, hι, hα, hG⟩ := exists_fixedEnds_equiv_of_tangentClass_eq Γ Λ k ρ0 hρ0 x y h
  exact Quotient.sound (nonempty_fiberIso_of_fixed_ends Γ Λ k ρ0 hρ0 x y e hι hα hG)

/-- Descend the explicit cocycle lift to cocycles modulo coboundaries. No cocycle
representative is selected: the map is defined by quotient elimination. -/
def tangentOfCocycleClass
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    ContinuousH1.Quotient (endDiscreteModule Γ Λ k ρ0 hρ0) →
      tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0) :=
  Quotient.lift
    (fun c ↦ tangentSpaceAt.mk (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
      (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0
        (conjugationCocycle Γ Λ k ρ0 hρ0 c))) (by
      intro c d h
      apply tangentToH1_injective Γ Λ k ρ0 hρ0
      rw [tangentClass_conjugationCocycle, tangentClass_conjugationCocycle]
      have heq : ContinuousH1.classMap (endDiscreteModule Γ Λ k ρ0 hρ0) c =
          ContinuousH1.classMap (endDiscreteModule Γ Λ k ρ0 hρ0) d := Quotient.sound h
      exact congrArg (ContinuousH1.comparison (endDiscreteModule Γ Λ k ρ0 hρ0)) heq)

/-- The connecting-class map of a descended cocycle lift is the canonical H¹ comparison. -/
theorem tangentToH1_tangentOfCocycleClass
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (q : ContinuousH1.Quotient (endDiscreteModule Γ Λ k ρ0 hρ0)) :
    tangentToH1 Γ Λ k ρ0 hρ0 (tangentOfCocycleClass Γ Λ k ρ0 hρ0 q) =
      ContinuousH1.equivCohomology (endDiscreteModule Γ Λ k ρ0 hρ0) q := by
  refine Quotient.inductionOn q ?_
  intro c
  exact tangentClass_conjugationCocycle Γ Λ k ρ0 hρ0 c

/-- The inverse H¹-to-tangent map: use the unique inverse of the canonical cocycle
comparison, then descend the explicit dual-number lift. -/
def h1ToTangent
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    cohomologyObject k Γ 1 (endDiscreteModule Γ Λ k ρ0 hρ0) →
      tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0) :=
  tangentOfCocycleClass Γ Λ k ρ0 hρ0 ∘
    (ContinuousH1.equivCohomology (endDiscreteModule Γ Λ k ρ0 hρ0)).symm

/-- The explicit H¹-to-tangent map is a right inverse of the connecting class. -/
theorem tangentToH1_h1ToTangent
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (z : cohomologyObject k Γ 1 (endDiscreteModule Γ Λ k ρ0 hρ0)) :
    tangentToH1 Γ Λ k ρ0 hρ0 (h1ToTangent Γ Λ k ρ0 hρ0 z) = z := by
  rw [h1ToTangent, Function.comp_apply, tangentToH1_tangentOfCocycleClass]
  exact LinearEquiv.apply_symm_apply _ z

/-- The explicit H¹-to-tangent map is a left inverse of the connecting class. -/
theorem h1ToTangent_tangentToH1
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (x : tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)) :
    h1ToTangent Γ Λ k ρ0 hρ0 (tangentToH1 Γ Λ k ρ0 hρ0 x) = x := by
  apply tangentToH1_injective Γ Λ k ρ0 hρ0
  exact tangentToH1_h1ToTangent Γ Λ k ρ0 hρ0 _

/-- The cocycle-to-lift classification statement, using the specified continuous
cocycle comparison and explicit lift, rather than choosing an inverse of this assertion. -/
theorem tangentToH1_bijective_via_cocycle
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    Function.Injective (tangentToH1 Γ Λ k ρ0 hρ0) ∧
      (∀ z : cohomologyObject k Γ 1 (endDiscreteModule Γ Λ k ρ0 hρ0),
        ∃ c : ContinuousOneCocycle Γ Λ k ρ0 hρ0,
          tangentToH1 Γ Λ k ρ0 hρ0
              (tangentSpaceAt.mk (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
                (dualNumberLiftOfCocycle Γ Λ k ρ0 hρ0 c)) = z) := by
  refine ⟨tangentToH1_injective Γ Λ k ρ0 hρ0, ?_⟩
  intro z
  obtain ⟨c, hc⟩ := ContinuousH1.classMap_surjective
    (endDiscreteModule Γ Λ k ρ0 hρ0)
    ((ContinuousH1.equivCohomology (endDiscreteModule Γ Λ k ρ0 hρ0)).symm z)
  refine ⟨conjugationCocycle Γ Λ k ρ0 hρ0 c, ?_⟩
  rw [tangentClass_conjugationCocycle]
  change ContinuousH1.equivCohomology (endDiscreteModule Γ Λ k ρ0 hρ0)
    (ContinuousH1.classMap (endDiscreteModule Γ Λ k ρ0 hρ0) c) = z
  rw [hc]
  exact LinearEquiv.apply_symm_apply _ z

/-- Connecting classes classify framed dual-number representation deformations up to
isomorphism. -/
theorem tangentToH1_bijective
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    Function.Bijective (tangentToH1 Γ Λ k ρ0 hρ0) :=
  ⟨tangentToH1_injective Γ Λ k ρ0 hρ0,
    fun z ↦ ⟨h1ToTangent Γ Λ k ρ0 hρ0 z, tangentToH1_h1ToTangent Γ Λ k ρ0 hρ0 z⟩⟩

/-- The canonical linear equivalence between the representation deformation tangent space and
continuous first cohomology of the conjugation representation. Its inverse is the descended
explicit cocycle lift, using the canonical continuous H¹ comparison. -/
def tangentEquivH1
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0) ≃ₗ[k]
      cohomologyObject k Γ 1 (endDiscreteModule Γ Λ k ρ0 hρ0) where
  toFun := tangentToH1 Γ Λ k ρ0 hρ0
  invFun := h1ToTangent Γ Λ k ρ0 hρ0
  left_inv := h1ToTangent_tangentToH1 Γ Λ k ρ0 hρ0
  right_inv := tangentToH1_h1ToTangent Γ Λ k ρ0 hρ0
  map_add' := (tangentToH1_isLinearMap Γ Λ k ρ0 hρ0).map_add
  map_smul' := (tangentToH1_isLinearMap Γ Λ k ρ0 hρ0).map_smul


/-- Infinitesimal automorphisms of the trivial dual-number representation, viewed additively. -/
abbrev infinitesimalSpace
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :=
  Additive (infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
    (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0))

/-- The additive coordinate map from invariant endomorphisms to infinitesimal automorphisms. -/
def invariantsToInfinitesimal
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    (endRepresentation Γ Λ k ρ0 hρ0).invariants →+
      infinitesimalSpace Γ Λ k ρ0 hρ0 :=
  AddMonoidHom.mk' (fun ψ ↦ Additive.ofMul (infAutOfInvariants Γ Λ k ρ0 hρ0 ψ))
    (infAutOfInvariants_map_add Γ Λ k ρ0 hρ0)

/-- The additive equivalence between invariant endomorphisms and infinitesimal automorphisms. -/
def invariantsInfinitesimalAddEquiv
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    (endRepresentation Γ Λ k ρ0 hρ0).invariants ≃+
      infinitesimalSpace Γ Λ k ρ0 hρ0 :=
  { toFun := invariantsToInfinitesimal Γ Λ k ρ0 hρ0
    invFun := fun φ ↦ invariantsOfInfAut Γ Λ k ρ0 hρ0 φ.toMul
    left_inv := invariantsOfInfAut_infAutOfInvariants Γ Λ k ρ0 hρ0
    right_inv := fun φ ↦ congrArg Additive.ofMul
      (infAutOfInvariants_invariantsOfInfAut Γ Λ k ρ0 hρ0 φ.toMul)
    map_add' := (invariantsToInfinitesimal Γ Λ k ρ0 hρ0).map_add }

/-- Infinitesimal representation automorphisms commute under composition. -/
instance instAddCommGroupInfinitesimalSpace
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    AddCommGroup (infinitesimalSpace Γ Λ k ρ0 hρ0) :=
  { (inferInstance : AddGroup (infinitesimalSpace Γ Λ k ρ0 hρ0)) with
    add_comm := fun a b ↦ by
      apply (invariantsInfinitesimalAddEquiv Γ Λ k ρ0 hρ0).symm.injective
      rw [_root_.map_add, _root_.map_add, add_comm] }

/-- Scalar multiplication on infinitesimal automorphisms is induced by their invariant
endomorphism coordinates and preserves the composition-defined addition. -/
instance instModuleInfinitesimalSpace
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    Module k (infinitesimalSpace Γ Λ k ρ0 hρ0) :=
  (invariantsInfinitesimalAddEquiv Γ Λ k ρ0 hρ0).symm.module k

/-- The invariant-endomorphism coordinates of infinitesimal automorphisms form a linear
equivalence. -/
def invariantsEquivInfinitesimal
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    (endRepresentation Γ Λ k ρ0 hρ0).invariants ≃ₗ[k]
      infinitesimalSpace Γ Λ k ρ0 hρ0 :=
  ((invariantsInfinitesimalAddEquiv Γ Λ k ρ0 hρ0).symm.linearEquiv k).symm

/-- The map from continuous degree-zero cohomology to actual infinitesimal automorphisms is
induced by evaluation at the unit followed by `ψ ↦ id + εψ`. -/
def h0ToInfAut
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    cohomologyObject k Γ 0 (endDiscreteModule Γ Λ k ρ0 hρ0) →
      infinitesimalAutomorphismsAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)
        (trivialDeformation Γ Λ k ρ0 hρ0) (trivialPushforward Γ Λ k ρ0 hρ0) :=
  (infAutOfInvariants Γ Λ k ρ0 hρ0) ∘
    h0EquivInvariants (endDiscreteModule Γ Λ k ρ0 hρ0)

/-- Continuous degree-zero cohomology is linearly equivalent to the additive infinitesimal
representation automorphism space. -/
def h0EquivInfinitesimal
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    cohomologyObject k Γ 0 (endDiscreteModule Γ Λ k ρ0 hρ0) ≃ₗ[k]
      infinitesimalSpace Γ Λ k ρ0 hρ0 :=
  (h0EquivInvariants (endDiscreteModule Γ Λ k ρ0 hρ0)).trans
    (invariantsEquivInfinitesimal Γ Λ k ρ0 hρ0)

/-- Infinitesimal automorphisms of a finite-dimensional continuous representation form a
finite-dimensional vector space. -/
instance instFiniteDimensionalInfinitesimalSpace
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    FiniteDimensional k (infinitesimalSpace Γ Λ k ρ0 hρ0) :=
  (invariantsEquivInfinitesimal Γ Λ k ρ0 hρ0).finiteDimensional

/-- The tangent space of a finite-dimensional continuous representation is finite-dimensional
when the topological group is topologically finitely generated. -/
theorem finiteDimensional_tangentSpaceAt
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    (hΓ : TopologicalGroup.IsFinitelyGenerated Γ) :
    FiniteDimensional k (tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)) := by
  exact @LinearEquiv.finiteDimensional k _ _ _ _ _ _ _
    (tangentEquivH1 Γ Λ k ρ0 hρ0).symm
    (CategoryTheory.Action.ModuleCat.DiscreteModuleCat.finiteDimensional_h1
      (endDiscreteModule Γ Λ k ρ0 hρ0) hΓ)

/-- Topological finite generation supplies canonical finite dimensionality of the actual
representation deformation tangent space. -/
instance instFiniteDimensionalTangentSpaceAt
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0)
    [Fact (TopologicalGroup.IsFinitelyGenerated Γ)] :
    FiniteDimensional k (tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0)) :=
  finiteDimensional_tangentSpaceAt Γ Λ k ρ0 hρ0 Fact.out

/-- The canonical connecting-class and infinitesimal-automorphism maps classify dual-number
representation deformations. The infinitesimal space is finite-dimensional, and the tangent
space is finite-dimensional for topologically finitely generated groups. -/
theorem tangent_infinitesimal_comparison
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    Function.Bijective (tangentToH1 Γ Λ k ρ0 hρ0) ∧
    Function.Bijective (h0ToInfAut Γ Λ k ρ0 hρ0) ∧
    FiniteDimensional k (infinitesimalSpace Γ Λ k ρ0 hρ0) ∧
    (TopologicalGroup.IsFinitelyGenerated Γ →
      FiniteDimensional k (tangentSpaceAt (forget Γ Λ k) (residueObj Γ Λ k ρ0 hρ0))) :=
  ⟨tangentToH1_bijective Γ Λ k ρ0 hρ0,
    (infAutOfInvariants_bijective Γ Λ k ρ0 hρ0).comp
      (h0EquivInvariants (endDiscreteModule Γ Λ k ρ0 hρ0)).bijective,
    inferInstance, finiteDimensional_tangentSpaceAt Γ Λ k ρ0 hρ0⟩

end ContinuousRep
