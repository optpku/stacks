module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Characterizations of perfect derived modules on ringed spaces

The public statements use the native ringed-space predicates and the tensor product over the
structure sheaf. Derivability of this fixed tensor is supplied for the spaces whose Tor
predicates appear in each statement.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

/-- A specified lower bound for a strictly perfect model on the slice over an open.
The model and its comparison are part of the usual perfectness predicate. -/
def strictlyPerfectLowerBoundOn
    (K : _root_.CochainComplex X.Modules ℤ) (V : TopologicalSpace.Opens X) (a : ℤ) : Prop :=
  ∃ (P : _root_.CochainComplex (SheafOfModules (X.ringCatSheaf.over V)) ℤ)
    (α : P ⟶ (SheafOfModules.CochainComplex.localizedRestrictionComplex V).obj K),
    SheafOfModules.CochainComplex.IsStrictlyPerfect P ∧ QuasiIso α ∧ P.IsStrictlyGE a

theorem strictlyPerfectLowerBoundOn.mono
    {K : _root_.CochainComplex X.Modules ℤ} {V : TopologicalSpace.Opens X}
    {a b : ℤ} (h : strictlyPerfectLowerBoundOn K V b) (hab : a ≤ b) :
    strictlyPerfectLowerBoundOn K V a := by
  obtain ⟨P, α, hP, hα, hbound⟩ := h
  letI := hbound
  exact ⟨P, α, hP, hα, P.isStrictlyGE_of_ge a b hab⟩

/-- Compactness makes the lower bounds in the actual local perfect models uniform.
Bounds are extracted by unfolding strict perfectness, rather than by selecting a
Tor-amplitude interval from a separate existence theorem. This includes the empty space. -/
theorem exists_uniform_strictlyPerfectLowerBound [CompactSpace X]
    (K : _root_.CochainComplex X.Modules ℤ) (hK : RingedSpace.CochainComplex.IsPerfect K) :
    ∃ a : ℤ, ∀ x : X, ∃ V : TopologicalSpace.Opens X,
      x ∈ V ∧ strictlyPerfectLowerBoundOn K V a := by
  classical
  obtain ⟨T, hT⟩ := hK (⊤ : TopologicalSpace.Opens X)
  have hmodel : ∀ I : T.Arrow, ∃ a : ℤ, strictlyPerfectLowerBoundOn K I.Y a := by
    intro I
    obtain ⟨P, α, hP, hα⟩ := hT I
    obtain ⟨a, ha⟩ := hP.1.1
    exact ⟨a, P, α, hP, hα, ha⟩
  choose bounds hbounds using hmodel
  have hcover : (Set.univ : Set X) ⊆ ⋃ I : T.Arrow, (I.Y : Set X) := by
    intro x _
    obtain ⟨V, f, hf, hx⟩ := T.2 x (by trivial)
    exact Set.mem_iUnion.mpr ⟨⟨V, f, hf⟩, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun I : T.Arrow => (I.Y : Set X)) (fun I => I.Y.isOpen) hcover
  let t := s.image bounds ∪ {0}
  have ht : t.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  refine ⟨t.min' ht, ?_⟩
  intro x
  obtain ⟨I, hI, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  refine ⟨I.Y, hx, (hbounds I).mono ?_⟩
  exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨I, hI, rfl⟩))

/-- Local strictly perfect models supported in degrees at least `a` give the
same lower bound for the fixed derived tensor product. This is a property of the
supplied models; it does not select a model or a bound. -/
theorem hasTorAmplitudeGE_of_strictlyPerfectLowerBound
    [DerivedCategory.DerivedTensor.Right.Has (C := X.Modules)]
    (K : _root_.CochainComplex X.Modules ℤ) (a : ℤ)
    (hK : ∀ x : X, ∃ V : TopologicalSpace.Opens X,
      x ∈ V ∧ strictlyPerfectLowerBoundOn K V a) :
    RingedSpace.HasTorAmplitudeGE (DerivedCategory.Q.obj K) a := sorry

/-- On a compact ringed space, perfectness supplies a uniform lower Tor bound.
The representative is eliminated from the defining proposition; no representative
or comparison is selected as new data. -/
theorem IsPerfect.exists_torAmplitudeGE_of_compactSpace [CompactSpace X]
    [DerivedCategory.DerivedTensor.Right.Has (C := X.Modules)]
    {E : ModuleDerived X} (hE : IsPerfect E) :
    ∃ a : ℤ, RingedSpace.HasTorAmplitudeGE E a := by
  obtain ⟨K, e, hK⟩ := hE
  obtain ⟨a, ha⟩ := exists_uniform_strictlyPerfectLowerBound K hK
  exact ⟨a, (RingedSpace.torAmplitudeGE a).prop_of_iso e.symm
    (hasTorAmplitudeGE_of_strictlyPerfectLowerBound K a ha)⟩

/-- A bounded complex of finite free module sheaves gives a perfect derived
object. No assertion is made about arbitrary representatives of that object. -/
theorem isPerfect_Q_obj_of_boundedFiniteFree
    (K : _root_.CochainComplex X.Modules ℤ)
    (hK : SheafOfModules.CochainComplex.IsBoundedFiniteFree K) :
    IsPerfect (DerivedCategory.Q.obj K) := by
  have hfree : ∀ i, SheafOfModules.IsFiniteFree (K.X i) := hK.2
  obtain ⟨a, hge⟩ := hK.1.1
  obtain ⟨b, hle⟩ := hK.1.2
  letI := hge
  letI := hle
  apply isPerfect_of_isOpenCover (U := fun _ : Unit => (⊤ : TopologicalSpace.Opens X))
    (TopologicalSpace.IsOpenCover.mk (by simp))
  intro i
  apply (Perfect.modelOn_iff _ _).2
  refine ⟨(RingedSpace.moduleRestrictionComplexToOpen X ⊤).obj K,
    RingedSpace.moduleRestrictionToOpenDerivedFactors X ⊤ K, ?_⟩
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
    ⟨a, b, inferInstance, inferInstance⟩
  intro n
  letI := hfree n
  let g := RingedSpace.opensRingedSiteHom (X.ofRestrict
    (⊤ : TopologicalSpace.Opens X).isOpenEmbedding)
  letI : g.base.Final := CategoryTheory.final_of_representablyFlat g.base
  change SheafOfModules.finiteFreeRetractModuleProperty _ (g.modulePullback.obj (K.X n))
  exact SheafOfModules.finiteFreeRetractModuleProperty_of_isFiniteFree _

/-- Lemma 20.49.4: if `E` has Tor-amplitude in a nonempty interval `[a, b]` and is
`(a - 1)`-pseudo-coherent, then `E` is perfect. -/
@[stacks 08CP]
theorem isPerfect_of_hasTorAmplitudeIn_of_isMPseudoCoherent
    [CategoryTheory.DerivedCategory.DerivedTensor.Right.Has (C := Modules X)]
    (E : ModuleDerived X) (a b : ℤ) (hab : a ≤ b)
    (hamp : RingedSpace.HasTorAmplitudeIn E a b)
    (hpc : IsMPseudoCoherent E (a - 1)) :
    IsPerfect E := sorry

/-- A perfect derived module is pseudo-coherent. -/
theorem IsPerfect.isPseudoCoherent
    {E : ModuleDerived X} (hE : IsPerfect E) :
    IsPseudoCoherent E := sorry

section LocalTorCharacterization

variable [∀ U : TopologicalSpace.Opens X.carrier,
  CategoryTheory.DerivedCategory.DerivedTensor.Right.Has
    (C := Modules (X.restrict U.isOpenEmbedding))]

/-- Lemma 20.49.5: a derived `𝒪_X`-module is perfect exactly when it is pseudo-coherent
and locally has finite Tor dimension. -/
@[stacks 08CQ]
theorem isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension
    (E : ModuleDerived X) :
    IsPerfect E ↔ IsPseudoCoherent E ∧ LocallyHasFiniteTorDimension E := sorry

/-- A perfect derived module is pseudo-coherent and locally has finite Tor dimension. -/
theorem IsPerfect.isPseudoCoherent_and_locallyHasFiniteTorDimension
    {E : ModuleDerived X} (hE : IsPerfect E) :
    IsPseudoCoherent E ∧ LocallyHasFiniteTorDimension E := sorry

/-- A perfect derived module locally has finite Tor dimension. -/
theorem IsPerfect.locallyHasFiniteTorDimension
    {E : ModuleDerived X} (hE : IsPerfect E) :
    LocallyHasFiniteTorDimension E := sorry

/-- A pseudo-coherent derived module of locally finite Tor dimension is perfect. -/
theorem IsPseudoCoherent.isPerfect_of_locallyHasFiniteTorDimension
    {E : ModuleDerived X} (hpc : IsPseudoCoherent E)
    (htor : LocallyHasFiniteTorDimension E) :
    IsPerfect E := sorry

end LocalTorCharacterization

end AlgebraicGeometry.RingedSpace.ModuleDerived
