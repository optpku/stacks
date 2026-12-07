module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.Field
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.RelativeEulerCharacteristic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import Mathlib.Algebra.Homology.EulerCharacteristic

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/-- The canonical change of small étale presentation preserves coherent modules. -/
instance toSmallEtaleModules_isCoherent {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) [F.IsCoherent] :
    ((toSmallEtaleModules X).obj F).IsCoherent := sorry

end AlgebraicGeometry.AlgebraicSpace.Modules

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

variable {k : Type u} [Field k]

/-- Each cohomology group of a coherent module on an algebraic space proper over a field is
finite dimensional over that field. -/
instance cohomologyFiniteDimensional (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    [Proper (SchemeRealization.toBase X)] (F : Modules X) [F.IsCoherent]
    (degree : ℕ) :
    FiniteDimensional k (cohomology F degree) := sorry

/-- The cohomology of a coherent module on a proper algebraic space vanishes in all
sufficiently large degrees. -/
theorem cohomology_eventually_subsingleton (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    [Proper (SchemeRealization.toBase X)] (F : Modules X) [F.IsCoherent] :
    ∃ bound : ℕ, ∀ degree : ℕ, bound ≤ degree → Subsingleton (cohomology F degree) := sorry

/-- The Euler characteristic of a coherent module on an algebraic space proper over a field
is the signed finite sum of its cohomology dimensions over that field. -/
def eulerCharacteristic (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    [Proper (SchemeRealization.toBase X)] (F : Modules X) [F.IsCoherent] : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℕ)
    (fun degree : ℕ ↦ ModuleCat.of k (cohomology F degree))

set_option backward.isDefEq.respectTransparency false in
/-- The Euler characteristic equals the alternating sum of the dimensions of small étale
cohomology over the base field. -/
theorem eulerCharacteristic_def (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    [Proper (SchemeRealization.toBase X)] (F : Modules X) [F.IsCoherent] :
    eulerCharacteristic X F =
      ∑ᶠ degree : ℕ,
        ((degree : ℤ).negOnePow : ℤ) * (Module.finrank k (cohomology F degree) : ℤ) := by
  simp [eulerCharacteristic, GradedObject.eulerChar, ComplexShape.χ,
    Int.coe_negOnePow_natCast, Units.val_pow_eq_pow_val]

/-- A bound beyond which cohomology vanishes computes the Euler characteristic by the
alternating sum over the degrees strictly below that bound. -/
theorem eulerCharacteristic_eq_sum_range (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    [Proper (SchemeRealization.toBase X)] (F : Modules X) [F.IsCoherent]
    (bound : ℕ)
    (h_vanishing : ∀ degree : ℕ, bound ≤ degree → Subsingleton (cohomology F degree)) :
    eulerCharacteristic X F =
      ∑ degree ∈ Finset.range bound,
        ((degree : ℤ).negOnePow : ℤ) * (Module.finrank k (cohomology F degree) : ℤ) := by
  rw [eulerCharacteristic_def]
  apply finsum_eq_sum_of_support_subset
  intro degree hdegree
  apply Finset.mem_range.mpr
  by_contra h
  haveI := h_vanishing degree (Nat.le_of_not_gt h)
  have hz : Module.finrank k (cohomology F degree) = 0 :=
    Module.finrank_zero_of_subsingleton
  exact hdegree (by simp [hz])

-- Match the structures used by the relative higher-direct-image definition.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/-- Changing from the presentation site to the canonical small étale site does not
change the dimensions of cohomology over the base field. Coherence of the transported
module is supplied by `Modules.toSmallEtaleModules_isCoherent`. -/
theorem finrank_cohomology_toSmallEtaleModules
    (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    [Proper (SchemeRealization.toBase X)] [Abelian X.Modules]
    [Abelian (ofOver (Over.mk (𝟙 (Spec (CommRingCat.of k))))).Modules]
    [HasInjectiveResolutions X.Modules] (F : X.Modules) [F.IsCoherent] (degree : ℕ) :
    Module.finrank k (cohomology ((AlgebraicSpace.Modules.toSmallEtaleModules X).obj F)
      degree) =
      AlgebraicSpace.cohomologyFinrank (𝟙 (Spec (CommRingCat.of k)))
        (SchemeRealization.toBase X) F degree := sorry

/-- The small étale Euler characteristic agrees, after canonical module transport,
with the relative Euler characteristic specialized to the structure map to the field. -/
theorem eulerCharacteristic_toSmallEtaleModules
    (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    [Proper (SchemeRealization.toBase X)] [Abelian X.Modules]
    [Abelian (ofOver (Over.mk (𝟙 (Spec (CommRingCat.of k))))).Modules]
    [HasInjectiveResolutions X.Modules] (F : X.Modules) [F.IsCoherent] :
    eulerCharacteristic X ((AlgebraicSpace.Modules.toSmallEtaleModules X).obj F) =
      AlgebraicSpace.eulerCharacteristic (𝟙 (Spec (CommRingCat.of k)))
        (SchemeRealization.toBase X) F := by
  rw [eulerCharacteristic_def, AlgebraicSpace.eulerCharacteristic_def]
  congr 1
  funext degree
  rw [finrank_cohomology_toSmallEtaleModules]

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules
