module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Module.FinitePresentation.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of pseudo-coherent derived modules

The highest potentially nonzero homology objects of an `m`-pseudo-coherent derived module are
finite, with finite presentation one degree above the approximation bound.  The canonical API is
stated using the derived t-structure; cochain-complex companions preserve the explicit vanishing
form used in source calculations.

@stack 064S
-/

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.CochainComplex

/-- A surjection onto a projective module splits; its kernel is a finite projective
direct summand when its source is finite projective. The splitting is used only in this
proof, and comes from the proved projective lifting property. -/
private theorem finite_projective_ker_of_surjective
    {R : Type u} [Ring R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] [Module.Projective R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Module.Finite R (LinearMap.ker f) ∧ Module.Projective R (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f (LinearMap.id : N →ₗ[R] N) hf
  let p : M →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - s.comp f).codRestrict _ (by
      intro x
      change f (x - s (f x)) = 0
      simp only [map_sub]
      rw [show f (s (f x)) = f x from DFunLike.congr_fun hs (f x)]
      exact sub_self _)
  have hp : p.comp (LinearMap.ker f).subtype = LinearMap.id := by
    ext x
    change (x : M) - s (f x) = x
    rw [x.property, map_zero, sub_zero]
  have hps : Function.Surjective p := by
    intro x
    exact ⟨x, DFunLike.congr_fun hp x⟩
  exact ⟨Module.Finite.of_surjective p hps,
    Module.Projective.of_split (LinearMap.ker f).subtype p hp⟩

/-- Descending through an exact upper tail of a bounded-above finite-free complex
shows that its cycles at the cutoff are finite projective. No Noetherian hypothesis is used. -/
theorem finite_projective_cycles_of_exact_above
    {R : Type u} [Ring R] (E : CochainComplex (ModuleCat R) ℤ)
    (hE : E.IsTermwiseFiniteFree) (b m : ℤ) [E.IsStrictlyLE b]
    (hvanish : ∀ i : ℤ, m < i → IsZero (E.homology i)) :
    Module.Finite R (LinearMap.ker (E.d m (m + 1)).hom) ∧
      Module.Projective R (LinearMap.ker (E.d m (m + 1)).hom) := by
  letI := hE
  have hzero (i : ℤ) (hi : b < i) :
      Module.Finite R (LinearMap.ker (E.d i (i + 1)).hom) ∧
        Module.Projective R (LinearMap.ker (E.d i (i + 1)).hom) := by
    letI := ModuleCat.subsingleton_of_isZero (E.isZero_of_isStrictlyLE b i hi)
    exact ⟨inferInstance, inferInstance⟩
  by_cases hmb : m ≤ b + 1
  · have h : ∀ i, i ≤ b + 1 → m ≤ i →
        Module.Finite R (LinearMap.ker (E.d i (i + 1)).hom) ∧
          Module.Projective R (LinearMap.ker (E.d i (i + 1)).hom) := by
      apply Int.leInductionDown
      · intro _
        exact hzero (b + 1) (by omega)
      · intro i hi ih hmi
        haveI := (ih (by omega)).1
        haveI := (ih (by omega)).2
        have he : (E.sc' (i - 1) i (i + 1)).Exact :=
          (E.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).mp
            ((E.exactAt_iff_isZero_homology i).mpr (hvanish i (by omega)))
        have hf := (E.sc' (i - 1) i (i + 1)).exact_iff_surjective_moduleCatToCycles.mp he
        have hk := finite_projective_ker_of_surjective (R := R)
          (M := (E.X (i - 1) : Type _)) (N := LinearMap.ker (E.d i (i + 1)).hom)
          (E.sc' (i - 1) i (i + 1)).moduleCatToCycles hf
        have heq : LinearMap.ker (E.sc' (i - 1) i (i + 1)).moduleCatToCycles =
            LinearMap.ker (E.d (i - 1) i).hom :=
          LinearMap.ker_codRestrict _ _ _
        rw [heq] at hk
        exact Eq.mpr (congrArg (fun j =>
          Module.Finite R (LinearMap.ker (E.d (i - 1) j).hom) ∧
            Module.Projective R (LinearMap.ker (E.d (i - 1) j).hom))
          (show i - 1 + 1 = i by omega)) hk
    exact h m hmb le_rfl
  · exact hzero m (by omega)

/-- The top cohomology of a bounded-above finite-free complex with an exact upper
tail is finite: it is the quotient of its finite module of cycles. -/
theorem finite_homology_of_exact_above
    {R : Type u} [Ring R] (E : CochainComplex (ModuleCat R) ℤ)
    (hE : E.IsTermwiseFiniteFree) (b m : ℤ) [E.IsStrictlyLE b]
    (hvanish : ∀ i : ℤ, m < i → IsZero (E.homology i)) :
    Module.Finite R (E.homology m) := by
  haveI : Module.Finite R (LinearMap.ker (E.d m (m + 1)).hom) :=
    (finite_projective_cycles_of_exact_above E hE b m hvanish).1
  haveI : Module.Finite R (E.sc m).moduleCatLeftHomologyData.K := by
    dsimp only [ShortComplex.moduleCatLeftHomologyData, ModuleCat.carrier, ModuleCat.of]
    change Module.Finite R (LinearMap.ker (E.d m ((ComplexShape.up ℤ).next m)).hom)
    exact Eq.mpr (congrArg (fun j => Module.Finite R (LinearMap.ker (E.d m j).hom))
      ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)))
      (inferInstance : Module.Finite R (LinearMap.ker (E.d m (m + 1)).hom))
  haveI : Module.Finite R (E.cycles m) :=
    Module.Finite.equiv (E.sc m).moduleCatCyclesIso.symm.toLinearEquiv
  exact Module.Finite.of_surjective (E.homologyπ m).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- One degree above the cutoff, finite presentation follows from the explicit
finite presentation of the homology quotient by the incoming differential. -/
theorem finitePresentation_homology_of_exact_above
    {R : Type u} [Ring R] (E : CochainComplex (ModuleCat R) ℤ)
    (hE : E.IsTermwiseFiniteFree) (b m : ℤ) [E.IsStrictlyLE b]
    (hvanish : ∀ i : ℤ, m < i → IsZero (E.homology i)) :
    Module.FinitePresentation R (E.homology m) := by
  letI := hE
  have hc := finite_projective_cycles_of_exact_above E hE b m hvanish
  haveI : Module.Finite R (LinearMap.ker (E.d m (m + 1)).hom) := hc.1
  haveI : Module.Projective R (LinearMap.ker (E.d m (m + 1)).hom) := hc.2
  haveI : Module.FinitePresentation R (E.sc m).moduleCatLeftHomologyData.K := by
    dsimp only [ShortComplex.moduleCatLeftHomologyData, ModuleCat.carrier, ModuleCat.of]
    change Module.FinitePresentation R (LinearMap.ker (E.d m ((ComplexShape.up ℤ).next m)).hom)
    exact Eq.mpr (congrArg (fun j =>
      Module.FinitePresentation R (LinearMap.ker (E.d m j).hom))
      ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)))
      (Module.finitePresentation_of_projective R (LinearMap.ker (E.d m (m + 1)).hom))
  haveI : Module.FinitePresentation R (LinearMap.ker (E.sc m).g.hom) := by
    change Module.FinitePresentation R (E.sc m).moduleCatLeftHomologyData.K
    infer_instance
  haveI : Module.FinitePresentation R (E.sc m).moduleCatLeftHomologyData.H := by
    apply Module.finitePresentation_of_surjective
      (LinearMap.range (E.sc m).moduleCatToCycles).mkQ
      (Submodule.mkQ_surjective _)
    rw [Submodule.ker_mkQ]
    letI : Module.Finite R (E.sc m).X₁ := by
      change Module.Finite R (E.X ((ComplexShape.up ℤ).prev m))
      infer_instance
    exact Submodule.fg_range _
  exact Module.FinitePresentation.of_equiv
    (E.sc m).moduleCatHomologyIso.symm.toLinearEquiv

end CategoryTheory.CochainComplex

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type u} [Ring R]
variable {K : DerivedCategory (ModuleCat R)} {m : ℤ}

/-- Lemma 15.65.3 (1): the top homology of an `m`-pseudo-coherent object in `D(R)_{≤ m}` is
finite. -/
@[stacks 064S "(1)"]
theorem topHomology_finite (hK : K.IsMPseudoCoherent m) (hLE : K.IsLE m) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat R) m).obj K) := by
  obtain ⟨E, ⟨a, b, ha, hb⟩, hE, α, hiso, hepi⟩ := hK
  letI := hb
  have hvanish (i : ℤ) (hi : m < i) : IsZero (E.homology i) := by
    letI : IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α) := hiso i hi
    exact ((DerivedCategory.isLE_iff K m).mp hLE i hi).of_iso
      (((DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app E).symm ≪≫
        asIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α))
  haveI : Module.Finite R (E.homology m) :=
    CochainComplex.finite_homology_of_exact_above E hE b m hvanish
  haveI : Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat R) m).obj (DerivedCategory.Q.obj E)) :=
    Module.Finite.equiv (M := E.homology m)
      ((DerivedCategory.homologyFunctorFactors (ModuleCat R) m).app E).symm.toLinearEquiv
  letI := hepi
  exact Module.Finite.of_surjective
    ((DerivedCategory.homologyFunctor (ModuleCat R) m).map α).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- Lemma 15.65.3 (2): degree `m + 1` homology of an `m`-pseudo-coherent object in
`D(R)_{≤ m + 1}` is finitely presented. -/
@[stacks 064S "(2)"]
theorem nextHomology_finitePresentation
    (hK : K.IsMPseudoCoherent m) (hLE : K.IsLE (m + 1)) :
    Module.FinitePresentation R
      ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).obj K) := by
  obtain ⟨E, ⟨a, b, ha, hb⟩, hE, α, hiso, hepi⟩ := hK
  letI := hb
  have hvanish (i : ℤ) (hi : m + 1 < i) : IsZero (E.homology i) := by
    letI : IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α) :=
      hiso i (by omega)
    exact ((DerivedCategory.isLE_iff K (m + 1)).mp hLE i hi).of_iso
      (((DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app E).symm ≪≫
        asIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α))
  haveI : Module.FinitePresentation R (E.homology (m + 1)) :=
    CochainComplex.finitePresentation_homology_of_exact_above E hE b (m + 1) hvanish
  letI : IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).map α) :=
    hiso (m + 1) (by omega)
  exact Module.FinitePresentation.of_equiv (M := E.homology (m + 1))
    ((((DerivedCategory.homologyFunctorFactors (ModuleCat R) (m + 1)).app E).symm ≪≫
      asIso ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).map α)).toLinearEquiv)

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.CochainComplex.IsMPseudoCoherent

variable {R : Type u} [Ring R]
variable {K : CochainComplex (ModuleCat R) ℤ} {m : ℤ}

/-- The top cochain homology is finite when all homology above the pseudo-coherence bound
vanishes. -/
@[stacks 064S "(1), cochain form"]
theorem topHomology_finite (hK : K.IsMPseudoCoherent m)
    (hvanish : ∀ i : ℤ, m < i → IsZero (K.homology i)) :
    Module.Finite R (K.homology m) := by
  have hLE : (DerivedCategory.Q.obj K).IsLE m := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact (hvanish i hi).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app K)
  haveI : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat R) m).obj
      (DerivedCategory.Q.obj K)) :=
    DerivedCategory.IsMPseudoCoherent.topHomology_finite hK hLE
  exact Module.Finite.equiv (M := ((DerivedCategory.homologyFunctor (ModuleCat R) m).obj
      (DerivedCategory.Q.obj K)))
    ((DerivedCategory.homologyFunctorFactors (ModuleCat R) m).app K).toLinearEquiv

/-- The next cochain homology is finitely presented when all homology above that degree
vanishes. -/
@[stacks 064S "(2), cochain form"]
theorem nextHomology_finitePresentation (hK : K.IsMPseudoCoherent m)
    (hvanish : ∀ i : ℤ, m + 1 < i → IsZero (K.homology i)) :
    Module.FinitePresentation R (K.homology (m + 1)) := by
  have hLE : (DerivedCategory.Q.obj K).IsLE (m + 1) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact (hvanish i hi).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app K)
  haveI : Module.FinitePresentation R
      ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).obj
        (DerivedCategory.Q.obj K)) :=
    DerivedCategory.IsMPseudoCoherent.nextHomology_finitePresentation hK hLE
  exact Module.FinitePresentation.of_equiv (M := ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).obj
      (DerivedCategory.Q.obj K)))
    ((DerivedCategory.homologyFunctorFactors (ModuleCat R) (m + 1)).app K).toLinearEquiv

end CategoryTheory.CochainComplex.IsMPseudoCoherent

namespace CategoryTheory.CochainComplex.IsPseudoCoherent

/-- Top homology of a pseudo-coherent complex is finite.  This uses the finite-free
model already supplied by pseudo-coherence, without an additional model-existence axiom. -/
theorem topHomology_finite {R : Type u} [Ring R]
    {K : CochainComplex (ModuleCat R) ℤ} (hK : K.IsPseudoCoherent) (m : ℤ)
    (hvanish : ∀ i : ℤ, m < i → IsZero (K.homology i)) :
    Module.Finite R (K.homology m) := by
  obtain ⟨E, ⟨b, hb⟩, hE, α, hα⟩ := hK
  letI := hb
  letI := hα
  let e (i : ℤ) : E.homology i ≅ K.homology i :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app E).symm ≪≫
      asIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app K
  haveI : Module.Finite R (E.homology m) :=
    finite_homology_of_exact_above E hE b m (fun i hi => (hvanish i hi).of_iso (e i))
  exact Module.Finite.equiv (e m).toLinearEquiv

end CategoryTheory.CochainComplex.IsPseudoCoherent
