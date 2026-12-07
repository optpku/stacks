module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeDualizing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Representable
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.TorIndependence.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward.Relative

/-! # Base change of relative dualizing complexes -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Proper f] [Flat f] [FinitePresentation f]
    (sq : IsPullback g' f' f g) (C : RelativeDualizingComplex f)

/-- The native cell-model base-change map agrees with the canonical derived mate
used by the perfect-pushforward base-change theorem. -/
theorem baseChangeMap_eq_perfectBaseChange :
    ModuleDerived.baseChangeMap g' f' f g sq C.complex =
      ((DerivedBaseChange.map (derivedPullbackPushforwardAdjunction f)
          (derivedPullbackPushforwardAdjunction f')
          (DerivedQCoh.cohomologyBaseChangeCartesianIso sq)).app C.complex) := sorry

/-- The native derived base-change map is invertible on a relative dualizing complex
for a proper, flat morphism of finite presentation. -/
theorem baseChangeMap_isIso :
    IsIso (ModuleDerived.baseChangeMap g' f' f g sq C.complex) := by
  rw [baseChangeMap_eq_perfectBaseChange g' f' f g sq C]
  exact ModuleDerived.pushforwardDerived_baseChange_isIso_of_isPerfectRelativeTo
    g' f' f g sq C.complex C.isPerfect

/-- The canonical derived base-change isomorphism on a relative dualizing complex. -/
noncomputable def baseChangeIso :
    (ModuleDerived.pullback g).obj ((moduleDerivedPushforward f).obj C.complex) ≅
      (moduleDerivedPushforward f').obj ((ModuleDerived.pullback g').obj C.complex) :=
  @asIso _ _ _ _ (ModuleDerived.baseChangeMap g' f' f g sq C.complex)
    (baseChangeMap_isIso g' f' f g sq C)

/-- The forward map of the base-change isomorphism is the native derived comparison. -/
theorem baseChangeIso_hom :
    (baseChangeIso g' f' f g sq C).hom =
      ModuleDerived.baseChangeMap g' f' f g sq C.complex := rfl

/-- The base-changed trace is the inverse canonical comparison followed by the
derived pullback of the original trace. -/
noncomputable def baseChangeTrace :
    (moduleDerivedPushforward f').obj ((ModuleDerived.pullback g').obj C.complex) ⟶
      structureSheafDerived Y' :=
  (baseChangeIso g' f' f g sq C).inv ≫ pulledTrace f g C.trace

/-- The native base-change comparison intertwines the base-changed trace and the
derived pullback of the original trace. -/
theorem baseChangeTrace_spec :
    ModuleDerived.baseChangeMap g' f' f g sq C.complex ≫
        baseChangeTrace g' f' f g sq C = pulledTrace f g C.trace := sorry

/-- The derived pullback of a relative dualizing complex is perfect relative to
the base-changed morphism. -/
theorem baseChange_isPerfect :
    @IsPerfectRelativeTo _ _ _ f' (Flat.of_isPullback sq inferInstance)
      (LocallyOfFinitePresentation.of_isPullback sq inferInstance)
      ((ModuleDerived.pullback g').obj C.complex) := sorry

/-- The derived pullback complex and its canonical base-changed trace satisfy
the trace-compatible affine base-change condition. -/
theorem baseChange_affineBaseChange :
    affineBaseChangeCondition f' ((ModuleDerived.pullback g').obj C.complex)
      (baseChangeTrace g' f' f g sq C) := sorry

/-- Cartesian base change carries a relative dualizing complex to the relative
dualizing complex with derived pullback complex and canonical base-changed trace. -/
noncomputable def baseChange :=
  @RelativeDualizingComplex.of _ _ _ f'
    (Proper.of_isPullback sq inferInstance) (Flat.of_isPullback sq inferInstance)
    (FinitePresentation.of_isPullback sq inferInstance)
    ((ModuleDerived.pullback g').obj C.complex) (baseChangeTrace g' f' f g sq C)
    (baseChange_isPerfect g' f' f g sq C) (baseChange_affineBaseChange g' f' f g sq C)

/-- The complex of a base-changed relative dualizing complex is the derived
pullback of the original complex. -/
theorem baseChange_complex :
    let C' := baseChange g' f' f g sq C
    @C'.complex = (ModuleDerived.pullback g').obj C.complex := rfl

/-- The trace of a base-changed relative dualizing complex is the canonical
base-changed trace. -/
theorem baseChange_trace :
    let C' := baseChange g' f' f g sq C
    @C'.trace = baseChangeTrace g' f' f g sq C := rfl

/-- A base-changed relative dualizing complex is relatively perfect and its
trace satisfies the affine base-change condition. -/
theorem baseChange_spec :
    let C' := baseChange g' f' f g sq C
    @IsPerfectRelativeTo _ _ _ f' (Flat.of_isPullback sq inferInstance)
      (LocallyOfFinitePresentation.of_isPullback sq inferInstance)
      @C'.complex ∧ affineBaseChangeCondition f' (@C'.complex) (@C'.trace) :=
  ⟨baseChange_isPerfect g' f' f g sq C, baseChange_affineBaseChange g' f' f g sq C⟩

/-- On an affine scheme base, a represented relative dualizing complex agrees
with the scheme-theoretic value of a supplied right adjoint on the structure
sheaf under the `ε*` comparison. Together with cartesian base change, this is
the scheme comparison used in the discussion preceding Stacks 0E6P.

The right adjoint and its adjunction are actual input data; this theorem does
not select adjoints, comparison isomorphisms, or an inverse equivalence. -/
theorem schemeComparison_of_affine {S : Scheme.{u}} {X0 Y0 : Over S}
    (f0 : X0 ⟶ Y0) [Proper (ofOverMap f0)] [Flat (ofOverMap f0)]
    [FinitePresentation (ofOverMap f0)] [AlgebraicGeometry.IsAffine Y0.left]
    (C : RelativeDualizingComplex (ofOverMap f0))
    (a : Scheme.DerivedQCoh Y0.left ⥤ Scheme.DerivedQCoh X0.left)
    (adj : Scheme.DerivedQCoh.pushforwardCohomologyIn f0.left ⊣ a) :
    isEpsilonStarPullback X0 C.complex
      (Scheme.DerivedQCoh.relativeDualizingComplex f0.left a adj) :=
  sorry

/-- The computed right-derived scheme realization is the scheme relative
dualizing complex. The isomorphism is asserted in Prop; its existence is never
used to choose the realization, which was already constructed by direct image. -/
theorem schemeRealization_isRelativeDualizing {S : Scheme.{u}} {X0 Y0 : Over S}
    (f0 : X0 ⟶ Y0) [Proper (ofOverMap f0)] [Flat (ofOverMap f0)]
    [FinitePresentation (ofOverMap f0)] [AlgebraicGeometry.IsAffine Y0.left]
    (C : RelativeDualizingComplex (ofOverMap f0))
    (a : Scheme.DerivedQCoh Y0.left ⥤ Scheme.DerivedQCoh X0.left)
    (adj : Scheme.DerivedQCoh.pushforwardCohomologyIn f0.left ⊣ a) :
    IsIsomorphic
      ((qcohScheme X0).obj ⟨C.complex,
        PseudoCoherent.derivedQuasiCoherentModuleProperty C.isPerfect.1⟩)
      (Scheme.DerivedQCoh.relativeDualizingComplex f0.left a adj) := by
  obtain ⟨α⟩ := qcohScheme_isEpsilonStarPullback X0
    ⟨C.complex, PseudoCoherent.derivedQuasiCoherentModuleProperty C.isPerfect.1⟩
  obtain ⟨β⟩ := schemeComparison_of_affine f0 C a adj
  obtain ⟨e, _⟩ := epsilonStarComparison_unique X0 α β
  exact ⟨e⟩

end AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex
