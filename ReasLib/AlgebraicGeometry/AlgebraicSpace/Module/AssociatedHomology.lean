module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift.Functor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback.Universe
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise

/-!
# Homology of pulled-back quasi-coherent short complexes

Termwise pullback to the big étale and fppf ringed sites gives homology
sheaves as cokernels of the canonical maps into kernels. These sheaves
are compared by direct image and have zero positive cohomology on affine objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Fppf
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AssociatedModule

variable {S : Scheme.{u}}

/-- Lift a short complex of small-site modules to the module universe of the big sites. -/
def carrierLiftShortComplex {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    ShortComplex (RingedSite.ModuleCat.{u + 1} (ringedSite X)) := by
  letI : (RingedSite.Module.carrierLiftFunctor (ringedSite X)).Additive :=
    RingedSite.Module.carrierLiftFunctor_additive _
  exact K.map (RingedSite.Module.carrierLiftFunctor (ringedSite X))

/-- `π_X^*` of a 3-term complex of `𝒪_X`-modules, as a short complex on
`(Spaces/X)_étale`. -/
def etalePullbackShortComplex {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    ShortComplex (RingedSite.ModuleCat.{u + 1} (Etale.Atlas.overEtaleRingedSite X)) :=
  ((Etale.Atlas.etalePiRingedHom X).modulePullback.{u + 1}).mapShortComplex.obj
    (carrierLiftShortComplex K)

/-- The first term of `etalePullbackShortComplex K` is `π_X^* K.X₁`. -/
theorem etalePullbackShortComplex_X₁ {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X)) :
    (etalePullbackShortComplex K).X₁ =
      (Etale.Atlas.etalePiRingedHom X).modulePullback.{u + 1}.obj
        (RingedSite.Module.carrierLift (ringedSite X) K.X₁) :=
  rfl

/-- The middle term of `etalePullbackShortComplex K` is `π_X^* K.X₂`. -/
theorem etalePullbackShortComplex_X₂ {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X)) :
    (etalePullbackShortComplex K).X₂ =
      (Etale.Atlas.etalePiRingedHom X).modulePullback.{u + 1}.obj
        (RingedSite.Module.carrierLift (ringedSite X) K.X₂) :=
  rfl

/-- The last term of `etalePullbackShortComplex K` is `π_X^* K.X₃`. -/
theorem etalePullbackShortComplex_X₃ {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X)) :
    (etalePullbackShortComplex K).X₃ =
      (Etale.Atlas.etalePiRingedHom X).modulePullback.{u + 1}.obj
        (RingedSite.Module.carrierLift (ringedSite X) K.X₃) :=
  rfl

/-- `a_X^*` of a 3-term complex of `𝒪_X`-modules, as a short complex on
`(Spaces/X)_fppf`. -/
def fppfPullbackShortComplex {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    ShortComplex (RingedSite.ModuleCat.{u + 1} (overFppfRingedSite X)) :=
  ((aRingedHom X).modulePullback.{u + 1}).mapShortComplex.obj
    (carrierLiftShortComplex K)

/-- The first term of `fppfPullbackShortComplex K` is `a_X^* K.X₁`. -/
theorem fppfPullbackShortComplex_X₁ {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X)) :
    (fppfPullbackShortComplex K).X₁ =
      (aRingedHom X).modulePullback.{u + 1}.obj
        (RingedSite.Module.carrierLift (ringedSite X) K.X₁) :=
  rfl

/-- The middle term of `fppfPullbackShortComplex K` is `a_X^* K.X₂`. -/
theorem fppfPullbackShortComplex_X₂ {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X)) :
    (fppfPullbackShortComplex K).X₂ =
      (aRingedHom X).modulePullback.{u + 1}.obj
        (RingedSite.Module.carrierLift (ringedSite X) K.X₂) :=
  rfl

/-- The last term of `fppfPullbackShortComplex K` is `a_X^* K.X₃`. -/
theorem fppfPullbackShortComplex_X₃ {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X)) :
    (fppfPullbackShortComplex K).X₃ =
      (aRingedHom X).modulePullback.{u + 1}.obj
        (RingedSite.Module.carrierLift (ringedSite X) K.X₃) :=
  rfl

/-- Homology sheaf of `π_X^* K` on `(Spaces/X)_étale`, as
`ker(π_X^* K.X₂ ⟶ π_X^* K.X₃) / im(π_X^* K.X₁ ⟶ π_X^* K.X₂)`. -/
def etaleHomology {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    RingedSite.ModuleCat.{u + 1} (Etale.Atlas.overEtaleRingedSite X) :=
  cokernel
    (kernel.lift (etalePullbackShortComplex K).g (etalePullbackShortComplex K).f
      (etalePullbackShortComplex K).zero)

/-- `etaleHomology K` is the cokernel of the canonical map from `π_X^* K.X₁`
into `ker(π_X^* K.X₂ ⟶ π_X^* K.X₃)`. -/
theorem etaleHomology_eq {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    etaleHomology K =
      cokernel
        (kernel.lift (etalePullbackShortComplex K).g (etalePullbackShortComplex K).f
          (etalePullbackShortComplex K).zero) :=
  rfl

/-- Homology sheaf of `a_X^* K` on `(Spaces/X)_fppf`, as
`ker(a_X^* K.X₂ ⟶ a_X^* K.X₃) / im(a_X^* K.X₁ ⟶ a_X^* K.X₂)`. -/
def fppfHomology {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    RingedSite.ModuleCat.{u + 1} (overFppfRingedSite X) :=
  cokernel
    (kernel.lift (fppfPullbackShortComplex K).g (fppfPullbackShortComplex K).f
      (fppfPullbackShortComplex K).zero)

/-- `fppfHomology K` is the cokernel of the canonical map from `a_X^* K.X₁`
into `ker(a_X^* K.X₂ ⟶ a_X^* K.X₃)`. -/
theorem fppfHomology_eq {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    fppfHomology K =
      cokernel
        (kernel.lift (fppfPullbackShortComplex K).g (fppfPullbackShortComplex K).f
          (fppfPullbackShortComplex K).zero) :=
  rfl

/-- Underlying abelian sheaf of the étale homology sheaf in the big-site module universe. -/
def etaleHomologyAb {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    Sheaf (Etale.Atlas.overEtaleRingedSite X).siteTopology AddCommGrpCat.{u + 1} :=
  (SheafOfModules.toSheaf (Etale.Atlas.overEtaleRingedSite X).structureSheaf).obj
    (etaleHomology K)

/-- `etaleHomologyAb K` is `toSheaf` of `etaleHomology K`. -/
theorem etaleHomologyAb_eq {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    etaleHomologyAb K =
      (SheafOfModules.toSheaf (Etale.Atlas.overEtaleRingedSite X).structureSheaf).obj
        (etaleHomology K) :=
  rfl

/-- Underlying abelian sheaf of the fppf homology sheaf in the big-site module universe. -/
def fppfHomologyAb {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    Sheaf (overFppfRingedSite X).siteTopology AddCommGrpCat.{u + 1} :=
  (SheafOfModules.toSheaf (overFppfRingedSite X).structureSheaf).obj
    (fppfHomology K)

/-- `fppfHomologyAb K` is `toSheaf` of `fppfHomology K`. -/
theorem fppfHomologyAb_eq {X : AlgebraicSpace S} (K : ShortComplex (Modules X)) :
    fppfHomologyAb K =
      (SheafOfModules.toSheaf (overFppfRingedSite X).structureSheaf).obj
        (fppfHomology K) :=
  rfl

section HomologyComparison

set_option backward.isDefEq.respectTransparency false

variable (X : AlgebraicSpace S)

/-- The identity-on-presheaves direct image preserves finite limits, as can be
checked after forgetting to the common category of module presheaves. -/
theorem epsilonPushforward_preservesFiniteLimits :
    PreservesFiniteLimits (epsilonRingedHom X).modulePushforward.{u + 1} := by
  constructor
  intro J _ _
  letI : PreservesLimitsOfShape J
      ((epsilonRingedHom X).modulePushforward.{u + 1} ⋙
        SheafOfModules.forget (Etale.Atlas.overEtaleRingedSite X).structureSheaf) := by
    change PreservesLimitsOfShape J
      (SheafOfModules.forget (overFppfRingedSite X).structureSheaf)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (epsilonRingedHom X).modulePushforward.{u + 1}
    (SheafOfModules.forget (Etale.Atlas.overEtaleRingedSite X).structureSheaf)

local instance etaleHighRightAdjoint (X : AlgebraicSpace S) :
    ((Etale.Atlas.etalePiRingedHom X).modulePushforward.{u + 1}).IsRightAdjoint := by
  infer_instance

local instance fppfHighRightAdjoint (X : AlgebraicSpace S) :
    ((aRingedHom X).modulePushforward.{u + 1}).IsRightAdjoint := by
  infer_instance

/-- The mate `π_X^* ⟶ ε_{X,*} a_X^*` of the direct-image composition
identification, formed from the unit for `a_X` and the counit for `π_X`. -/
def etaleFppfPullbackComparison :
    (Etale.Atlas.etalePiRingedHom X).modulePullback.{u + 1} ⟶
      (aRingedHom X).modulePullback.{u + 1} ⋙ (epsilonRingedHom X).modulePushforward.{u + 1} :=
  Functor.whiskerRight (modulePullbackPushforwardAdjunction (aRingedHom X)).unit
      (Etale.Atlas.etalePiRingedHom X).modulePullback.{u + 1} ≫
    Functor.whiskerLeft (aRingedHom X).modulePullback.{u + 1}
      (Functor.whiskerRight (modulePushforwardCompIso (epsilonRingedHom X)
        (Etale.Atlas.etalePiRingedHom X)).inv
          (Etale.Atlas.etalePiRingedHom X).modulePullback.{u + 1}) ≫
    Functor.whiskerLeft
      ((aRingedHom X).modulePullback.{u + 1} ⋙ (epsilonRingedHom X).modulePushforward.{u + 1})
      (modulePullbackPushforwardAdjunction (Etale.Atlas.etalePiRingedHom X)).counit

variable {X}

/-- Termwise canonical comparison of the two pulled-back short complexes. -/
def etaleFppfShortComplexComparison (K : ShortComplex (Modules X)) :
    etalePullbackShortComplex K ⟶
      (fppfPullbackShortComplex K).map (epsilonRingedHom X).modulePushforward.{u + 1} :=
  (carrierLiftShortComplex K).mapNatTrans (etaleFppfPullbackComparison X)

variable (K : ShortComplex (Modules X))

/-- The map on cycles induced by the termwise comparison and the kernel
universal property, using preservation of kernels by `ε_{X,*}`. -/
def etaleFppfCyclesComparison :
    kernel (etalePullbackShortComplex K).g ⟶
      (epsilonRingedHom X).modulePushforward.{u + 1}.obj
        (kernel (fppfPullbackShortComplex K).g) := by
  letI : PreservesFiniteLimits (epsilonRingedHom X).modulePushforward.{u + 1} :=
    epsilonPushforward_preservesFiniteLimits X
  exact (KernelFork.mapIsLimit _ (kernelIsKernel (fppfPullbackShortComplex K).g)
      (epsilonRingedHom X).modulePushforward.{u + 1}).lift
    (KernelFork.ofι (kernel.ι (etalePullbackShortComplex K).g ≫ (etaleFppfShortComplexComparison K).τ₂)
      (by
        have comm : (etaleFppfShortComplexComparison K).τ₂ ≫
            (epsilonRingedHom X).modulePushforward.{u + 1}.map (fppfPullbackShortComplex K).g =
            (etalePullbackShortComplex K).g ≫ (etaleFppfShortComplexComparison K).τ₃ :=
          (etaleFppfShortComplexComparison K).comm₂₃
        rw [Category.assoc, comm, ← Category.assoc, kernel.condition, zero_comp]))

/-- The cycles comparison commutes with the inclusions into the middle terms. -/
@[reassoc (attr := simp)]
theorem etaleFppfCyclesComparison_ι :
    etaleFppfCyclesComparison K ≫ (epsilonRingedHom X).modulePushforward.{u + 1}.map
      (kernel.ι (fppfPullbackShortComplex K).g) =
    kernel.ι (etalePullbackShortComplex K).g ≫ (etaleFppfShortComplexComparison K).τ₂ := by
  unfold etaleFppfCyclesComparison
  exact Fork.IsLimit.lift_ι _

/-- The cycles comparison takes boundaries to boundaries. -/
theorem etaleFppfCyclesComparison_f :
    kernel.lift (etalePullbackShortComplex K).g
        (etalePullbackShortComplex K).f (etalePullbackShortComplex K).zero ≫ etaleFppfCyclesComparison K =
      (etaleFppfShortComplexComparison K).τ₁ ≫ (epsilonRingedHom X).modulePushforward.{u + 1}.map
        (kernel.lift (fppfPullbackShortComplex K).g
          (fppfPullbackShortComplex K).f (fppfPullbackShortComplex K).zero) := by
  letI : PreservesFiniteLimits (epsilonRingedHom X).modulePushforward.{u + 1} :=
    epsilonPushforward_preservesFiniteLimits X
  apply Fork.IsLimit.hom_ext
    (KernelFork.mapIsLimit _ (kernelIsKernel (fppfPullbackShortComplex K).g)
      (epsilonRingedHom X).modulePushforward.{u + 1})
  change _ ≫ (epsilonRingedHom X).modulePushforward.{u + 1}.map (kernel.ι _) =
    _ ≫ (epsilonRingedHom X).modulePushforward.{u + 1}.map (kernel.ι _)
  simp only [Category.assoc, etaleFppfCyclesComparison_ι, kernel.lift_ι_assoc,
    ← Functor.map_comp, kernel.lift_ι]
  exact (etaleFppfShortComplexComparison K).comm₁₂.symm

/-- The canonical map `H_étale ⟶ ε_{X,*} H_fppf`. It descends the map on
cycles to cokernels; its construction does not use the comparison's invertibility. -/
def etaleHomologyComparison : etaleHomology K ⟶
    (epsilonRingedHom X).modulePushforward.{u + 1}.obj (fppfHomology K) :=
  cokernel.desc _
    (etaleFppfCyclesComparison K ≫ (epsilonRingedHom X).modulePushforward.{u + 1}.map (cokernel.π _))
    (by rw [← Category.assoc, etaleFppfCyclesComparison_f, Category.assoc,
      ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero])

/-- The homology comparison is characterized by its composite with the
étale cokernel projection. -/
@[reassoc (attr := simp)]
theorem etaleHomologyComparison_π :
    cokernel.π (kernel.lift (etalePullbackShortComplex K).g
        (etalePullbackShortComplex K).f (etalePullbackShortComplex K).zero) ≫
      etaleHomologyComparison K =
    etaleFppfCyclesComparison K ≫ (epsilonRingedHom X).modulePushforward.{u + 1}.map (cokernel.π _) :=
  cokernel.π_desc _ _ _

end HomologyComparison

/-- The canonical comparison `H_étale ⟶ ε_{X,*} H_fppf` is invertible for a
short complex of quasi-coherent modules. -/
theorem etaleHomology_pushforward {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X))
    [K.X₁.IsQuasicoherent] [K.X₂.IsQuasicoherent] [K.X₃.IsQuasicoherent] :
    IsIso (etaleHomologyComparison K) :=
  sorry

/-- Positive étale cohomology of the étale homology sheaf vanishes on every
affine object of `(Spaces/X)_étale`. -/
theorem etaleHomology_cohomology_isZero {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X))
    [K.X₁.IsQuasicoherent] [K.X₂.IsQuasicoherent] [K.X₃.IsQuasicoherent]
    (U : Over X) [AlgebraicSpace.IsAffine U.left] (p : ℕ) :
    IsZero
      ((Sheaf.cohomologyOverObjectFunctor.{u + 1, 0}
          (Etale.Atlas.overEtaleRingedSite X).siteTopology U (p + 1)).obj
        (etaleHomologyAb K)) :=
  sorry

/-- Positive fppf cohomology of the fppf homology sheaf vanishes on every
affine object of `(Spaces/X)_étale`. -/
theorem fppfHomology_cohomology_isZero {X : AlgebraicSpace S}
    (K : ShortComplex (Modules X))
    [K.X₁.IsQuasicoherent] [K.X₂.IsQuasicoherent] [K.X₃.IsQuasicoherent]
    (U : Over X) [AlgebraicSpace.IsAffine U.left] (p : ℕ) :
    IsZero
      ((Sheaf.cohomologyOverObjectFunctor.{u + 1, 0}
          (overFppfRingedSite X).siteTopology U (p + 1)).obj
        (fppfHomologyAb K)) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.AssociatedModule

end

end
