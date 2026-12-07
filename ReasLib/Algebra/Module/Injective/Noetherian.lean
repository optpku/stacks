module

public import ReasLib.Algebra.Module.Injective.Indecomposable
public import ReasLib.Algebra.Module.Injective.Prime
public import ReasLib.Algebra.Module.Injective.Torsion
public import ReasLib.RingTheory.Module.SectionsWithSupport
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

universe u v

/-- Ideal-power torsion elements are sections supported on the zero locus of the ideal. -/
theorem Module.primaryComponent_le_sectionsWithSupport
    (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (I : Ideal R) :
    I.primaryComponent M ≤ Module.sectionsWithSupport
      (PrimeSpectrum.zeroLocus (I : Set R)) M := by
  intro m hm p hp r hr
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I m).mp hm
  apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
  apply hp
  change r ^ n ∈ (R ∙ m : Submodule R M).annihilator
  rw [Submodule.mem_annihilator_span_singleton]
  rw [Submodule.mem_torsionBySet_iff] at hn
  exact hn ⟨_, Ideal.pow_mem_pow hr n⟩

/-- Over a Noetherian ring, injectivity of all ideal-power torsion submodules implies
injectivity of sections with any prescribed support.  Baer's criterion reduces a map from
an ideal to its finite image, whose annihilator defines a closed subset of that support.
The ideal-torsion hypothesis is explicit so that this step does not hide the remaining
proof obligation for ideal-power torsion. -/
theorem Module.Injective.sectionsWithSupport_of_primaryComponent
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (E : Type v) [AddCommGroup E] [Module R E] [Small.{v} R]
    (hprimary : ∀ I : Ideal R, Module.Injective R (I.primaryComponent E))
    (T : Set (PrimeSpectrum R)) :
    Module.Injective R (Module.sectionsWithSupport T E) := by
  apply Module.Baer.injective
  intro I g
  let f : I →ₗ[R] E := (Module.sectionsWithSupport T E).subtype.comp g
  let N := LinearMap.range f
  have hN : N ≤ Module.sectionsWithSupport T E := by
    rintro _ ⟨x, rfl⟩
    exact (g x).property
  have hsupport : Module.support R N ⊆ T :=
    (Module.support_subset_of_injective (Submodule.inclusion hN)
      (Submodule.inclusion_injective hN)).trans
        (Module.support_sectionsWithSupport_subset T E)
  let J := Module.annihilator R N
  have hJ : PrimeSpectrum.zeroLocus (J : Set R) ⊆ T := by
    rw [← Module.support_eq_zeroLocus (R := R) (M := N)]
    exact hsupport
  let f' : I →ₗ[R] J.primaryComponent E := f.codRestrict _ (by
    intro x
    apply (Ideal.primaryComponent_mem E J (f x)).mpr
    refine ⟨1, ?_⟩
    rw [Submodule.mem_torsionBySet_iff]
    intro r
    have hrJ : (r : R) ∈ J := by simpa using r.property
    have hzero := (Module.mem_annihilator.mp hrJ) (⟨f x, ⟨x, rfl⟩⟩ : N)
    exact congrArg Subtype.val hzero)
  obtain ⟨k, hk⟩ := Module.Baer.of_injective (hprimary J) I f'
  have hJT : J.primaryComponent E ≤ Module.sectionsWithSupport T E := by
    intro x hx
    exact (Module.primaryComponent_le_sectionsWithSupport R E J hx).trans hJ
  refine ⟨(Submodule.inclusion hJT).comp k, ?_⟩
  intro x hx
  apply Subtype.ext
  change (k x : E) = (f' ⟨x, hx⟩ : E)
  exact congrArg Subtype.val (hk x hx)

/-- Sections of an injective module over a Noetherian ring are injective.
No stability condition on the support is needed for this module-level assertion.
This uses the library's ideal-power torsion injectivity theorem. -/
theorem Module.Injective.sectionsWithSupport
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (E : Type v) [AddCommGroup E] [Module R E] [Module.Injective R E] [Small.{v} R]
    (T : Set (PrimeSpectrum R)) :
    Module.Injective R (Module.sectionsWithSupport T E) :=
  Module.Injective.sectionsWithSupport_of_primaryComponent R E
    (fun _ => inferInstance) T

/-- Every injective module over a commutative Noetherian ring is an internal direct sum
of injective indecomposable submodules. -/
theorem Module.Injective.exists_indecomposable_decomposition
    (R : Type u) (E : Type v) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup E] [Module R E] [Module.Injective R E] :
    ∃ (ι : Type v) (summand : ι → Submodule R E),
      iSupIndep summand ∧ iSup summand = ⊤ ∧
        ∀ i, Module.Injective R (summand i) ∧
          CategoryTheory.Indecomposable (ModuleCat.of R (summand i)) := sorry

/-- Every indecomposable injective module over a commutative Noetherian ring is an
injective hull of the residue field at some prime ideal. -/
theorem Module.exists_isInjectiveHull_residueField_of_indecomposable
    (R : Type u) (E : Type v) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hE : CategoryTheory.Indecomposable (ModuleCat.of R E)) :
    ∃ (p : Ideal R) (_ : p.IsPrime) (i : p.ResidueField →ₗ[R] E),
      i.IsInjectiveHull := sorry
