module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommRepresentationDuality
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.Single

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u

namespace NoncommDualResolution
variable (R G : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Actual dual terms AND reversed differentials, with compact right coefficients. -/
def chain {M : DiscreteModuleCat R G} (I : InjectiveResolution M) :
    ChainComplex (NoncommCompactRepresentation.Cat Rᵐᵒᵖ G) ℕ where
  X n := NoncommRepresentationDuality.dual R G (I.cocomplex.X n)
  d i j := NoncommRepresentationDuality.dualMap R G (I.cocomplex.d j i)
  shape := by
    letI := (NoncommRepresentationDuality.equivalence R G).isEquivalence_functor
    intro i j hij
    change (NoncommRepresentationDuality.equivalence R G).functor.map
      (I.cocomplex.d j i).op = 0
    rw [I.cocomplex.shape j i hij, Limits.op_zero, Functor.map_zero]
  d_comp_d' := by
    letI := (NoncommRepresentationDuality.equivalence R G).isEquivalence_functor
    intro i j k hij hjk
    change (NoncommRepresentationDuality.equivalence R G).functor.map
        (I.cocomplex.d j i).op ≫
      (NoncommRepresentationDuality.equivalence R G).functor.map
        (I.cocomplex.d k j).op = 0
    rw [← Functor.map_comp, ← op_comp, I.cocomplex.d_comp_d,
      Limits.op_zero, Functor.map_zero]

/-- Dual of the specified degree-zero resolution inclusion. -/
def augmentation {M : DiscreteModuleCat R G} (I : InjectiveResolution M) :
    chain R G I ⟶ (ChainComplex.single₀ _).obj (NoncommRepresentationDuality.dual R G M) :=
  (ChainComplex.toSingle₀Equiv (chain R G I) _).symm
    ⟨NoncommRepresentationDuality.dualMap R G (I.ι.f 0), by
      letI := (NoncommRepresentationDuality.equivalence R G).isEquivalence_functor
      change (NoncommRepresentationDuality.equivalence R G).functor.map
          (I.cocomplex.d 0 1).op ≫
        (NoncommRepresentationDuality.equivalence R G).functor.map (I.ι.f 0).op = 0
      rw [← Functor.map_comp, ← op_comp, I.ι_f_zero_comp_complex_d,
        Limits.op_zero, Functor.map_zero]⟩

/-- Exactness of continuous character duality applies to this augmentation. -/
theorem augmentation_quasiIso {M : DiscreteModuleCat R G} (I : InjectiveResolution M) :
    QuasiIso (augmentation R G I) := by
  let F := (NoncommRepresentationDuality.equivalence R G).functor
  letI : F.IsEquivalence :=
    (NoncommRepresentationDuality.equivalence R G).isEquivalence_functor
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨I.exact₀.op.map F, ?_⟩
      · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by rfl) (by rfl)
      · change Epi (F.map (I.ι.f 0).op)
        infer_instance
    · change (chain R G I).d 0 0 = 0
      exact (chain R G I).shape 0 0 (by simp)
    · rfl
    · rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n
        (by simp) (by simp)]
      exact (I.exact_succ n).op.map F
    · apply ChainComplex.exactAt_succ_single_obj

/-- Projectivity belongs to the compact ambient category, not finite modules. -/
def dualProjectiveResolution {M : DiscreteModuleCat R G} (I : InjectiveResolution M) :
    ProjectiveResolution (NoncommRepresentationDuality.dual R G M) where
  complex := chain R G I
  projective n := NoncommRepresentationDuality.dual_projective R G (I.cocomplex.X n)
  π := augmentation R G I
  quasiIso := augmentation_quasiIso R G I

/-- For any compact input, use ONLY its continuous bidual evaluation to attach
the actual dual complex to that input. -/
def compactResolution (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ G)
    (I : InjectiveResolution (NoncommRepresentationDuality.inverseDiscrete R G M)) :
    ProjectiveResolution M where
  complex := (dualProjectiveResolution R G I).complex
  projective := (dualProjectiveResolution R G I).projective
  π := (dualProjectiveResolution R G I).π ≫
    (ChainComplex.single₀ _).map (NoncommRepresentationDuality.compactEvaluationIso R G M).inv
  quasiIso := by
    change QuasiIso ((dualProjectiveResolution R G I).π ≫
      (ChainComplex.single₀ _).map (NoncommRepresentationDuality.compactEvaluationIso R G M).inv)
    infer_instance

/-- The ambient resolution uses the Baer/cofree/open-stabilizer functorial embedding
and iterated cokernels. It does not select a resolution or an injective presentation
from `HasInjectiveResolution` or `EnoughInjectives`. -/
noncomputable def functorialInjectiveResolution
    (M : DiscreteModuleCat R G) : InjectiveResolution M :=
  @HasFunctorialInjectives.resolution (DiscreteModuleCat R G) _ _
    (DiscreteModuleCat.hasFunctorialInjectives R G) M

/-- The ambient injective resolution gives a specified compact projective resolution. -/
def chosen (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ G) : ProjectiveResolution M :=
  compactResolution R G M
    (functorialInjectiveResolution R G
      (NoncommRepresentationDuality.inverseDiscrete R G M))

/-- Every term is the character dual of the specified arithmetic injective term. -/
theorem chosen_complex_X (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ G) (n : ℕ) :
    (chosen R G M).complex.X n = NoncommRepresentationDuality.dual R G
      ((functorialInjectiveResolution R G
        (NoncommRepresentationDuality.inverseDiscrete R G M)).cocomplex.X n) := rfl

/-- Differentials are exactly the character precomposition maps, with degrees reversed. -/
theorem chosen_complex_d (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ G) (i j : ℕ) :
    (chosen R G M).complex.d i j = NoncommRepresentationDuality.dualMap R G
      ((functorialInjectiveResolution R G
        (NoncommRepresentationDuality.inverseDiscrete R G M)).cocomplex.d j i) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation is the dual inclusion followed by the fixed bidual evaluation inverse. -/
theorem chosen_π_f_zero (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ G) :
    (chosen R G M).π.f 0 = NoncommRepresentationDuality.dualMap R G
      ((functorialInjectiveResolution R G
        (NoncommRepresentationDuality.inverseDiscrete R G M)).ι.f 0) ≫
      (NoncommRepresentationDuality.compactEvaluationIso R G M).inv := by
  simp [chosen, compactResolution, dualProjectiveResolution, augmentation]

/-- Projective resolutions exist in the corrected compact category. -/
instance compact_hasProjectiveResolutions :
    HasProjectiveResolutions (NoncommCompactRepresentation.Cat Rᵐᵒᵖ G) where
  out M := ⟨⟨chosen R G M⟩⟩

end NoncommDualResolution
