module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCoinvariants
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CharacterHomologyEvaluation
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.LinearAlgebra.LeftExact

@[expose] public section

open CategoryTheory CategoryTheory.Action.ModuleCat

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The compact chain obtained by actually dualizing an ambient injective
resolution, before taking any coinvariants or homology. -/
def dualChain {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) :
    ChainComplex (Cat Λ G) ℕ where
  X n := dual Λ G (I.cocomplex.X n)
  d i j := dualMap Λ G (I.cocomplex.d j i)
  shape := by
    intro i j hij
    change (equivalence Λ G).functor.map (I.cocomplex.d j i).op = 0
    rw [I.cocomplex.shape j i hij, Limits.op_zero, Functor.map_zero]
  d_comp_d' := by
    intro i j k hij hjk
    change (equivalence Λ G).functor.map (I.cocomplex.d j i).op ≫
      (equivalence Λ G).functor.map (I.cocomplex.d k j).op = 0
    rw [← Functor.map_comp, ← op_comp, I.cocomplex.d_comp_d, Limits.op_zero, Functor.map_zero]

/-- The augmentation is the character dual of M→I⁰. -/
def dualAugmentation {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) :
    dualChain Λ G I ⟶ (ChainComplex.single₀ (Cat Λ G)).obj (dual Λ G M) :=
  (ChainComplex.toSingle₀Equiv (dualChain Λ G I) (dual Λ G M)).symm
    ⟨dualMap Λ G (I.ι.f 0), by
      change (equivalence Λ G).functor.map (I.cocomplex.d 0 1).op ≫
        (equivalence Λ G).functor.map (I.ι.f 0).op = 0
      rw [← Functor.map_comp, ← op_comp, I.ι_f_zero_comp_complex_d,
        Limits.op_zero, Functor.map_zero]⟩

theorem dualAugmentation_quasiIso {M : DiscreteModuleCat Λ G}
    (I : InjectiveResolution M) : QuasiIso (dualAugmentation Λ G I) := by
  let F := (equivalence Λ G).functor
  letI : F.IsEquivalence := (equivalence Λ G).isEquivalence_functor
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
        ⟨I.exact₀.op.map F, ?_⟩
      · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by rfl) (by rfl)
      · change Epi (F.map (I.ι.f 0).op)
        infer_instance
    · change (dualChain Λ G I).d 0 0 = 0
      exact (dualChain Λ G I).shape 0 0 (by simp)
    · rfl
    · rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n
        (by simp) (by simp)]
      exact (I.exact_succ n).op.map F
    · apply ChainComplex.exactAt_succ_single_obj

/-- The projective resolution is the specified dual complex and augmentation.
Projectivity follows from the actual compact/discrete anti-equivalence. -/
def dualProjectiveResolution {M : DiscreteModuleCat Λ G}
    (I : InjectiveResolution M) : ProjectiveResolution (dual Λ G M) where
  complex := dualChain Λ G I
  projective n := dual_projective Λ G (I.cocomplex.X n)
  π := dualAugmentation Λ G I
  quasiIso := dualAugmentation_quasiIso Λ G I

/-- For any compact input, transport the augmentation by its SPECIFIED
continuous double-dual evaluation inverse. The chain terms remain unchanged. -/
def compactProjectiveResolution (M : Cat Λ G)
    (I : InjectiveResolution (continuousDual Λ G M)) : ProjectiveResolution M where
  complex := (dualProjectiveResolution Λ G I).complex
  projective := (dualProjectiveResolution Λ G I).projective
  π := (dualProjectiveResolution Λ G I).π ≫
    (ChainComplex.single₀ (Cat Λ G)).map (compactEvaluationIso Λ G M).inv
  quasiIso := by
    change QuasiIso ((dualProjectiveResolution Λ G I).π ≫
      (ChainComplex.single₀ (Cat Λ G)).map (compactEvaluationIso Λ G M).inv)
    infer_instance

/-- Continuous coinvariants applied termwise: each term is the actual closed
relation quotient of the compact character module. -/
def coinvariantChain {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) :
    ChainComplex (CompactModule Λ) ℕ :=
  ((coinvariantsFunctor Λ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (dualChain Λ G I)

/-- Homology is taken from the compact quotient chain, not defined to be a dual
cohomology object. -/
def homology {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) (i : ℕ) :
    CompactModule Λ := (coinvariantChain Λ G I).homology i

/-- Character dual of the actual invariants cocomplex, with reversed maps. -/
def dualInvariantsChain {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) :
    ChainComplex (CompactModule Λ) ℕ where
  X n := CompactModule.ofCharacter Λ ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).obj (I.cocomplex.X n))
  d i j := CompactModule.dualMap Λ ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).map (I.cocomplex.d j i))
  shape := by
    intro i j hij
    rw [I.cocomplex.shape j i hij, Functor.map_zero]
    apply ContinuousLinearMap.ext
    intro χ
    apply CharacterModule.ext
    intro x
    exact map_zero (show CharacterModule
      ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).obj
        (I.cocomplex.X i)) from χ)
  d_comp_d' := by
    intro i j k hij hjk
    apply ContinuousLinearMap.ext
    intro χ
    apply CharacterModule.ext
    intro x
    change (show CharacterModule
      ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).obj
        (I.cocomplex.X i)) from χ)
      (((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).map
      (I.cocomplex.d j i))
        (((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).map
          (I.cocomplex.d k j)) x)) = 0
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, I.cocomplex.d_comp_d,
      Functor.map_zero]
    exact map_zero (show CharacterModule
      ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).obj
        (I.cocomplex.X i)) from χ)

/-- Naturality of the quotient/restriction map supplies the actual chain comparison. -/
def coinvariantChainComparison {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) :
    coinvariantChain Λ G I ≅ dualInvariantsChain Λ G I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ coinvariantsDualInvariantsIso Λ G (I.cocomplex.X n)) (by
      intro i j hij
      apply ContinuousLinearMap.ext
      intro χ
      refine Submodule.Quotient.induction_on
        (relations Λ G (dual Λ G (I.cocomplex.X i))) χ ?_
      intro ψ
      apply CharacterModule.ext
      intro m
      rfl)

omit [Finite Λ] in
/-- Algebraic character duality preserves exact pairs. A character vanishing
on the first image descends to the second image and extends from that submodule
because the character target is an injective abelian group. -/
theorem characterDual_exact (S : ShortComplex (ModuleCat.{u} Λ)) (hS : S.Exact) :
    (CharacterHomologyEvaluation.dualShort S).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro χ hχ
  let f := S.f.hom.toAddMonoidHom.toIntLinearMap
  let g := S.g.hom.toAddMonoidHom.toIntLinearMap
  have hex : Function.Exact f g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS
  have hex' : Function.Exact f g.rangeRestrict := by
    intro x
    constructor
    · intro hx
      exact (hex x).1 (congrArg Subtype.val hx)
    · intro hx
      apply Subtype.ext
      exact (hex x).2 hx
  have hsurj : Function.Surjective g.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hχf : χ.toIntLinearMap.comp f = 0 := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun ψ : CharacterModule S.X₁ ↦ ψ x) hχ
  obtain ⟨ψ, hψ⟩ :=
    ((LinearMap.exact_lcomp_of_exact_of_surjective (AddCircle (1 : ℚ)) hex' hsurj)
      χ.toIntLinearMap).1 hχf
  obtain ⟨θ, hθ⟩ := CharacterModule.dual_surjective_of_injective
    (LinearMap.range g).subtype (Submodule.injective_subtype _) ψ.toAddMonoidHom
  refine ⟨θ, ?_⟩
  apply CharacterModule.ext
  intro x
  have hθx := congrArg (fun η : CharacterModule (LinearMap.range g) ↦
    η (g.rangeRestrict x)) hθ
  exact hθx.trans (congrArg (fun η : S.X₂ →ₗ[ℤ] AddCircle (1 : ℚ) ↦ η x) hψ)

omit G [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The character equivalence reduces exactness of compact coefficients to
algebraic character exactness; its specified counit returns the original maps. -/
theorem compactForget_map_exact (S : ShortComplex (CompactModule Λ)) (hS : S.Exact) :
    (S.map (CompactModule.forget Λ)).Exact := by
  let E := CompactModule.characterEquivalence Λ
  letI := E.isEquivalence_functor
  letI := E.isEquivalence_inverse
  have hT := (hS.map E.inverse).unop
  have hdual := characterDual_exact Λ ((S.map E.inverse).unop) hT
  change (((S.map E.inverse).map E.functor).map (CompactModule.forget Λ)).Exact at hdual
  exact ShortComplex.exact_of_iso
    ((CompactModule.forget Λ).mapShortComplex.mapIso (S.mapNatIso E.counitIso)) hdual

/-- Forgetting compact topology preserves homology. -/
instance compactForget_preservesHomology :
    (CompactModule.forget Λ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (compactForget_map_exact Λ)

/-- The explicit comparison on underlying modules: quotient/restriction on
the chain, exact forgetting, evaluation on cycles, then the canonical ambient
injective-resolution comparison. -/
def homologyCharacterIso {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) (i : ℕ) :
    (CompactModule.forget Λ).obj (homology Λ G I i) ≅
      ModuleCat.of Λ (CharacterModule ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.derivedCohomologyFunctor Λ G i).obj M)) :=
  (CompactModule.forget Λ).mapIso
      (HomologicalComplex.homologyMapIso (coinvariantChainComparison Λ G I) i) ≪≫
    (((dualInvariantsChain Λ G I).sc i).mapHomologyIso (CompactModule.forget Λ)).symm ≪≫
    (CharacterHomologyEvaluation.evaluationEquiv
      ((((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.fixedPointsFunctor Λ G).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).sc i)).toModuleIso ≪≫
    (CharacterModule.congr (CategoryTheory.Action.ModuleCat.DiscreteModuleCat.derivedCohomologyResolutionIso Λ G M I i).toLinearEquiv.symm).toModuleIso

/-- The compact projective resolution is built by successive functorial injective
embeddings and cokernels, then dualized using the actual evaluation inverse. -/
def chosenProjectiveResolution (M : Cat Λ G) : ProjectiveResolution M :=
  compactProjectiveResolution Λ G M
    (HasFunctorialInjectives.resolution (continuousDual Λ G M))

/-- The degree-zero projective term is the dual of the specified injective target. -/
@[simp]
theorem chosenProjectiveResolution_complex_X_zero (M : Cat Λ G) :
    (chosenProjectiveResolution Λ G M).complex.X 0 =
      dual Λ G (HasFunctorialInjectives.obj (continuousDual Λ G M)) := by
  exact congrArg (dual Λ G)
    (HasFunctorialInjectives.resolution_X_zero (continuousDual Λ G M))

/-- The next term embeds the cokernel of the specified degree-zero inclusion. -/
@[simp]
theorem chosenProjectiveResolution_complex_X_one (M : Cat Λ G) :
    (chosenProjectiveResolution Λ G M).complex.X 1 =
      dual Λ G (HasFunctorialInjectives.obj
        (Limits.cokernel (HasFunctorialInjectives.ι.app (continuousDual Λ G M)))) := by
  exact congrArg (dual Λ G)
    (HasFunctorialInjectives.resolution_X_one (continuousDual Λ G M))

/-- The first boundary dualizes the cokernel projection followed by its injective embedding. -/
@[simp]
theorem chosenProjectiveResolution_complex_d_one_zero (M : Cat Λ G) :
    (chosenProjectiveResolution Λ G M).complex.d 1 0 =
      dualMap Λ G
        (Limits.cokernel.π (HasFunctorialInjectives.ι.app (continuousDual Λ G M)) ≫
          HasFunctorialInjectives.ι.app
            (Limits.cokernel (HasFunctorialInjectives.ι.app (continuousDual Λ G M)))) := by
  change dualMap Λ G
    ((HasFunctorialInjectives.resolution (continuousDual Λ G M)).cocomplex.d 0 1) = _
  rw [HasFunctorialInjectives.resolution_d_zero_one]
  rfl

/-- The augmentation is the dual inclusion followed by the specified evaluation inverse. -/
@[simp]
theorem chosenProjectiveResolution_π_f_zero (M : Cat Λ G) :
    (chosenProjectiveResolution Λ G M).π.f 0 =
      dualMap Λ G (HasFunctorialInjectives.ι.app (continuousDual Λ G M)) ≫
        (compactEvaluationIso Λ G M).inv := by
  simp only [chosenProjectiveResolution, compactProjectiveResolution,
    dualProjectiveResolution, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
    dualAugmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero,
    HasFunctorialInjectives.resolution_ι_f_zero]
  rfl

instance : HasProjectiveResolutions (Cat Λ G) where
  out M := ⟨⟨chosenProjectiveResolution Λ G M⟩⟩

/-- Continuous homology is the left derived functor of ACTUAL closed
coinvariants on the compact category. -/
def continuousHomology (i : ℕ) : Cat Λ G ⥤ CompactModule Λ :=
  (coinvariantsFunctor Λ G).leftDerived i

/-- The compact derived functor is compared through its specified resolution,
not equated by definition with dual cohomology. -/
def derivedHomologyCharacterIso {M : DiscreteModuleCat Λ G}
    (I : InjectiveResolution M) (i : ℕ) :
    (CompactModule.forget Λ).obj ((continuousHomology Λ G i).obj (dual Λ G M)) ≅
      ModuleCat.of Λ (CharacterModule ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.derivedCohomologyFunctor Λ G i).obj M)) :=
  (CompactModule.forget Λ).mapIso
      ((dualProjectiveResolution Λ G I).isoLeftDerivedObj (coinvariantsFunctor Λ G) i) ≪≫
    homologyCharacterIso Λ G I i

end CompactRepresentation
