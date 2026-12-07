module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable

@[expose] public section

/-!
# Injective Resolutions of Cochain Complexes

This module defines injective resolutions at the cochain-complex level: a quasi-isomorphism
from a given cochain complex to a bounded-below complex of injective objects.

This is distinct from Mathlib's `InjectiveResolution` (which is for objects of abelian
categories). Here the source is already a cochain complex.  The property-neutral bounded-below
replacement layer is in `BoundedBelowReplacement`.

## Main definitions

* `CochainComplex.InjectivePlus` — bounded-below cochain complexes of injective objects.
* `CochainComplex.InjectiveResolution` — a quasi-iso from `K` to a bounded-below injective
  complex.

## Main results

* `CochainComplex.Plus.TermsIn.instIsKInjective` — a bounded-below complex of injectives
  is K-injective.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- The bounded-below cochain complexes whose terms are injective objects. -/
@[stacks 013I "bounded-below complexes of injective objects"]
abbrev InjectivePlus (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] :=
  CochainComplex.Plus.TermsIn (isInjective 𝒜)

namespace InjectivePlus

/-- The canonical inclusion of bounded-below termwise-injective cochain
complexes into all cochain complexes. -/
@[stacks 013I "inclusion of bounded-below injective complexes"]
abbrev ι (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] :
    InjectivePlus 𝒜 ⥤ CochainComplex 𝒜 ℤ :=
  Plus.TermsIn.ι (isInjective 𝒜)

end InjectivePlus

namespace Plus.TermsIn

/-- A bounded-below cochain complex of injective objects is K-injective. -/
@[stacks 013R]
instance instIsKInjective (I : Plus.TermsIn (isInjective 𝒜)) :
    CochainComplex.IsKInjective (I : CochainComplex 𝒜 ℤ) := by
  obtain ⟨a, ha⟩ := I.exists_bound
  exact @isKInjective_of_injective 𝒜 _ _ (I : CochainComplex 𝒜 ℤ) a ha
    (fun n ↦ I.term_mem n)

end Plus.TermsIn

/-- An injective resolution of a cochain complex is Mathlib's right resolution along the
inclusion of bounded-below termwise-injective complexes and quasi-isomorphisms. -/
@[stacks 013I "bounded-below injective right resolution"]
abbrev InjectiveResolution (K : CochainComplex 𝒜 ℤ) :=
  Plus.TermsIn.QuasiIsoTo (isInjective 𝒜) K

namespace InjectiveResolution

/-- Construct an injective resolution from an explicit bounded-below injective complex and
quasi-isomorphism. -/
def mk {K : CochainComplex 𝒜 ℤ} (I : InjectivePlus 𝒜)
    (f : K ⟶ (I : CochainComplex 𝒜 ℤ)) (hf : QuasiIso f) : InjectiveResolution K :=
  Plus.TermsIn.QuasiIsoTo.mk I f hf

/-- The bounded-below injective model underlying an injective resolution. -/
abbrev model {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) : InjectivePlus 𝒜 :=
  Plus.TermsIn.QuasiIsoTo.model I

/-- The cochain complex underlying an injective resolution. -/
abbrev complex {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    CochainComplex 𝒜 ℤ :=
  Plus.TermsIn.QuasiIsoTo.complex I

/-- The resolving complex in an injective resolution is K-injective. -/
@[stacks 013R "injective resolutions are K-injective"]
instance instIsKInjective {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    IsKInjective I.complex :=
  Plus.TermsIn.instIsKInjective I.model

/-- Forgetting the bundled injective model gives the resolving cochain complex. -/
theorem model_coe {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    (I.model : CochainComplex 𝒜 ℤ) = I.complex := rfl

/-- The comparison map from the original complex to its injective model. -/
abbrev ι {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    K ⟶ I.complex :=
  Plus.TermsIn.QuasiIsoTo.comparison I

/-- The comparison map of an injective resolution is a quasi-isomorphism. -/
theorem quasiIso {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    QuasiIso I.ι := by
  exact Plus.TermsIn.QuasiIsoTo.comparison_quasiIso I

attribute [instance] InjectiveResolution.quasiIso

/-- The morphism of bounded-below injective models underlying a resolution morphism. -/
abbrev modelHom {K : CochainComplex 𝒜 ℤ} {I J : InjectiveResolution K} (f : I ⟶ J) :
    I.model ⟶ J.model :=
  Plus.TermsIn.QuasiIsoTo.modelHom f

/-- Morphisms of injective resolutions are determined by their morphisms of bundled models. -/
@[ext]
theorem hom_ext {K : CochainComplex 𝒜 ℤ} {I J : InjectiveResolution K}
    {f g : I ⟶ J} (h : modelHom f = modelHom g) : f = g := by
  exact Plus.TermsIn.QuasiIsoTo.hom_ext h

/-- The cochain map underlying a morphism of injective resolutions. -/
abbrev hom {K : CochainComplex 𝒜 ℤ} {I J : InjectiveResolution K} (f : I ⟶ J) :
    I.complex ⟶ J.complex :=
  Plus.TermsIn.QuasiIsoTo.hom f

/-- The cochain map of a resolution morphism is induced by its injective-model morphism. -/
@[simp]
theorem hom_eq_map_modelHom {K : CochainComplex 𝒜 ℤ}
    {I J : InjectiveResolution K} (f : I ⟶ J) :
    hom f = (InjectivePlus.ι 𝒜).map (modelHom f) := rfl

/-- The identity resolution morphism induces the identity injective-model morphism. -/
@[simp]
theorem id_modelHom {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    modelHom (𝟙 I) = 𝟙 I.model := rfl

/-- Composition of resolution morphisms induces composition of injective-model morphisms. -/
@[simp]
theorem comp_modelHom {K : CochainComplex 𝒜 ℤ} {I J H : InjectiveResolution K}
    (f : I ⟶ J) (g : J ⟶ H) :
    modelHom (f ≫ g) = modelHom f ≫ modelHom g := rfl

/-- The identity resolution morphism induces the identity cochain map. -/
@[simp]
theorem id_hom {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    hom (𝟙 I) = 𝟙 I.complex := by
  exact Plus.TermsIn.QuasiIsoTo.id_hom I

/-- Composition of resolution morphisms induces composition of cochain maps. -/
@[simp]
theorem comp_hom {K : CochainComplex 𝒜 ℤ} {I J H : InjectiveResolution K}
    (f : I ⟶ J) (g : J ⟶ H) :
    hom (f ≫ g) = hom f ≫ hom g := by
  exact Plus.TermsIn.QuasiIsoTo.comp_hom f g

/-- A morphism of injective resolutions commutes with the comparison maps. -/
@[reassoc]
theorem ι_naturality {K : CochainComplex 𝒜 ℤ} {I J : InjectiveResolution K} (f : I ⟶ J) :
    I.ι ≫ hom f = J.ι := by
  exact Plus.TermsIn.QuasiIsoTo.comparison_naturality f

/-- The functor selecting the bounded-below injective model of a resolution. -/
abbrev modelFunctor (K : CochainComplex 𝒜 ℤ) :
    InjectiveResolution K ⥤ InjectivePlus 𝒜 :=
  Plus.TermsIn.QuasiIsoTo.modelFunctor (isInjective 𝒜) K

/-- The injective-model functor returns the bundled model of a resolution. -/
@[simp]
theorem modelFunctor_obj {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    (modelFunctor K).obj I = I.model := rfl

/-- The injective-model functor returns the model morphism of a resolution morphism. -/
@[simp]
theorem modelFunctor_map {K : CochainComplex 𝒜 ℤ}
    {I J : InjectiveResolution K} (f : I ⟶ J) :
    (modelFunctor K).map f = modelHom f := rfl

/-- The functor selecting the underlying cochain complex of an injective resolution. -/
abbrev complexFunctor (K : CochainComplex 𝒜 ℤ) :
    InjectiveResolution K ⥤ CochainComplex 𝒜 ℤ :=
  Plus.TermsIn.QuasiIsoTo.complexFunctor (isInjective 𝒜) K

/-- The underlying-complex functor returns the resolving complex. -/
@[simp]
theorem complexFunctor_obj {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    (complexFunctor K).obj I = I.complex := rfl

/-- The underlying-complex functor returns the cochain map of a resolution morphism. -/
@[simp]
theorem complexFunctor_map {K : CochainComplex 𝒜 ℤ}
    {I J : InjectiveResolution K} (f : I ⟶ J) :
    (complexFunctor K).map f = hom f := rfl

/-- Forgetting the bundled injective models identifies the model and complex functors. -/
theorem modelFunctor_comp_ι (K : CochainComplex 𝒜 ℤ) :
    modelFunctor K ⋙ InjectivePlus.ι 𝒜 = complexFunctor K := rfl

/-- The injective-resolution comparisons form a natural transformation. -/
abbrev ιNatTrans (K : CochainComplex 𝒜 ℤ) :
    (Functor.const (InjectiveResolution K)).obj K ⟶ complexFunctor K :=
  Plus.TermsIn.QuasiIsoTo.comparisonNatTrans (isInjective 𝒜) K

/-- Evaluating the injective-resolution comparison transformation gives its comparison map. -/
@[simp]
theorem ιNatTrans_app {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    (ιNatTrans K).app I = I.ι := rfl

/-- The named constructor retains the supplied bundled injective model. -/
@[simp]
theorem mk_model {K : CochainComplex 𝒜 ℤ} (I : InjectivePlus 𝒜)
    (f : K ⟶ (I : CochainComplex 𝒜 ℤ)) (hf : QuasiIso f) :
    (mk I f hf).model = I := rfl

/-- The named constructor retains the underlying complex of the supplied model. -/
@[simp]
theorem mk_complex {K : CochainComplex 𝒜 ℤ} (I : InjectivePlus 𝒜)
    (f : K ⟶ (I : CochainComplex 𝒜 ℤ)) (hf : QuasiIso f) :
    (mk I f hf).complex = (I : CochainComplex 𝒜 ℤ) := rfl

/-- The named constructor retains the supplied comparison map. -/
@[simp]
theorem mk_ι {K : CochainComplex 𝒜 ℤ} (I : InjectivePlus 𝒜)
    (f : K ⟶ (I : CochainComplex 𝒜 ℤ)) (hf : QuasiIso f) :
    (mk I f hf).ι = f := rfl

/-- Injective resolutions exist exactly when explicit bounded-below injective comparison data
exist. -/
theorem nonempty_iff {K : CochainComplex 𝒜 ℤ} :
    Nonempty (InjectiveResolution K) ↔
      ∃ (I : InjectivePlus 𝒜) (f : K ⟶ (I : CochainComplex 𝒜 ℤ)), QuasiIso f := by
  exact Plus.TermsIn.QuasiIsoTo.nonempty_iff

end InjectiveResolution

namespace Plus.TermsIn.Bounded.QuasiIso

variable {a : ℤ} {K I : CochainComplex 𝒜 ℤ} {α : K ⟶ I}

/-- Package a bounded-below quasi-isomorphism into a termwise-injective complex
as a cochain-complex injective resolution. -/
@[stacks 013I]
abbrev toInjectiveResolution
    (h : Plus.TermsIn.Bounded.QuasiIso (isInjective 𝒜) a K I α) :
    InjectiveResolution K :=
  InjectiveResolution.mk h.toPlus α h.quasiIso

end Plus.TermsIn.Bounded.QuasiIso

namespace Plus.TermsIn.Bounded.QuasiIso.Mono

variable {a : ℤ} {K I : CochainComplex 𝒜 ℤ} {α : K ⟶ I}

/-- Package a termwise-monomorphic bounded-below quasi-isomorphism into a
termwise-injective complex as a cochain-complex injective resolution. -/
@[stacks 013I]
abbrev toInjectiveResolution
    (h : Plus.TermsIn.Bounded.QuasiIso.Mono (isInjective 𝒜) a K I α) :
    InjectiveResolution K :=
  h.toQuasiIso.toInjectiveResolution

end Plus.TermsIn.Bounded.QuasiIso.Mono

namespace InjectiveResolution

/-- The resolving complex is bounded below. -/
theorem plus {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    CochainComplex.plus 𝒜 I.complex := by
  simpa using I.model.plus

/-- The resolving complex is zero in sufficiently negative degrees. -/
theorem exists_isStrictlyGE {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    ∃ a : ℤ, I.complex.IsStrictlyGE a := by
  simpa using I.model.exists_bound

/-- Each term of the resolving complex is injective. -/
theorem injective {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) (n : ℤ) :
    Injective (I.complex.X n) := by
  simpa using I.model.term_mem n

attribute [instance] InjectiveResolution.injective

/-- Stacks 013J: a cochain complex admitting a bounded-below injective
resolution has zero homology in all sufficiently negative degrees. -/
@[stacks 013J]
theorem eventually_isZero_homology {K : CochainComplex 𝒜 ℤ}
    (I : InjectiveResolution K) :
    ∃ a : ℤ, ∀ n : ℤ, n < a → IsZero (K.homology n) := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, I.complex.IsStrictlyGE a := I.model.obj.property
  letI := ha
  refine ⟨a, fun n hn ↦ ?_⟩
  exact (I.complex.isZero_of_isGE a n hn).of_iso
    (isoOfQuasiIsoAt I.ι n)

/-- Stacks 013K (2): a cochain complex with homology zero in sufficiently
negative degrees admits a bounded-below injective resolution. -/
@[stacks 013K]
theorem nonempty_of_eventually_isZero_homology [EnoughInjectives 𝒜]
    {K : CochainComplex 𝒜 ℤ}
    (hK : ∃ a : ℤ, ∀ n : ℤ, n < a → IsZero (K.homology n)) :
    Nonempty (InjectiveResolution K) := by
  obtain ⟨a, ha⟩ := hK
  have : K.IsGE a := (K.isGE_iff a).2 (fun n hn ↦ by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ha n hn)
  obtain ⟨L, f, hf, hL, hLa⟩ :=
    Plus.modelCategoryQuillen.exists_quasiIso_injective (K.truncGE a) a
  exact ⟨mk ⟨⟨L, ⟨a, hLa⟩⟩, hL⟩ (K.πTruncGE a ≫ f) inferInstance⟩

open HomologicalComplex in
/-- At the first nonzero degree, monicity follows from monicity on homology and in
the next degree. -/
private theorem mono_f_at_lower_bound {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (a : ℤ)
    [K.IsStrictlyGE a] [QuasiIsoAt f a] [Mono (f.f (a + 1))] : Mono (f.f a) := by
  have : IsIso (K.homologyπ a) := K.isIso_homologyπ (a - 1) a (by simp)
    ((K.isZero_of_isStrictlyGE a (a - 1) (by omega)).eq_of_src _ _)
  rw [CategoryTheory.Preadditive.mono_iff_cancel_zero]
  intro X x hx
  have hd : x ≫ K.d a (a + 1) = 0 := by
    rw [← cancel_mono (f.f (a + 1)), Category.assoc, ← f.comm, ← Category.assoc,
      hx, zero_comp, zero_comp]
  let c := K.liftCycles x (a + 1) (by simp) hd
  have hc : c ≫ cyclesMap f a = 0 := by
    rw [← cancel_mono (L.iCycles a), Category.assoc, cyclesMap_i,
      ← Category.assoc, liftCycles_i, hx, zero_comp]
  have hc' : c = 0 := by
    rw [← cancel_mono (K.homologyπ a), ← cancel_mono (homologyMap f a)]
    rw [Category.assoc, homologyπ_naturality, ← Category.assoc, hc]
    simp only [zero_comp]
  rw [← K.liftCycles_i x (a + 1) (by simp) hd]
  change c ≫ K.iCycles a = 0
  rw [hc', zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Truncation leaves the components strictly above its cutoff unchanged. -/
private theorem isIso_πTruncGE_f_of_lt (L : CochainComplex 𝒜 ℤ) (a n : ℤ) (hn : a < n) :
    IsIso ((L.πTruncGE a).f n) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (ComplexShape.embeddingUpIntGE a).f q = n :=
    ⟨(n - a).natAbs, by
      change a + ↑(n - a).natAbs = n
      rw [Int.natAbs_of_nonneg (by omega)]
      omega⟩
  change IsIso ((HomologicalComplex.πTruncGE L _).f n)
  dsimp only [HomologicalComplex.πTruncGE]
  rw [ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ hq]
  apply L.isIso_restrictionToTruncGE'
  rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]
  intro h
  subst q
  simp at hq
  omega

/-- Stacks 013K (3): a cochain complex zero below `a` admits an injective
resolution whose target is zero below `a` and whose comparison is termwise
monomorphic. -/
@[stacks 013K]
theorem exists_strictlyGE_with_termwise_mono [EnoughInjectives 𝒜]
    {K : CochainComplex 𝒜 ℤ}
    (a : ℤ) (hK : K.IsStrictlyGE a) :
    ∃ I : InjectiveResolution K,
      I.complex.IsStrictlyGE a ∧ ∀ n : ℤ, Mono (I.ι.f n) := by
  letI := hK
  obtain ⟨L, f, hf, hq, hL, hLa⟩ :=
    Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K (a - 1) a (by simp)
  have : L.IsGE a := (L.isGE_iff a).2 (fun n hn ↦
    (exactAt_iff_of_quasiIsoAt f n).1 (K.exactAt_of_isGE a n hn))
  have : Injective (L.opcycles a) :=
    L.injective_opcycles (a - 1) a (L.exactAt_of_isGE a (a - 1) (by omega))
  have hInj (n : ℤ) : Injective ((L.truncGE a).X n) := by
    obtain hn | rfl | hn := lt_trichotomy n a
    · exact (isZero_of_isStrictlyGE _ a _ hn).injective
    · exact Injective.of_iso (L.truncGEXIsoOpcycles n).symm inferInstance
    · exact Injective.of_iso (L.truncGEXIso a n hn).symm (hL n)
  let g := f ≫ L.πTruncGE a
  have hmono (n : ℤ) (hn : a < n) : Mono (g.f n) := by
    have := isIso_πTruncGE_f_of_lt L a n hn
    change Mono (f.f n ≫ (L.πTruncGE a).f n)
    infer_instance
  refine ⟨mk ⟨⟨L.truncGE a, ⟨a, inferInstance⟩⟩, hInj⟩ g inferInstance,
    (show (L.truncGE a).IsStrictlyGE a from inferInstance), fun n ↦ ?_⟩
  change Mono (g.f n)
  obtain hn | rfl | hn := lt_trichotomy n a
  · exact (K.isZero_of_isStrictlyGE a n hn).mono _
  · have := hmono (n + 1) (by omega)
    exact mono_f_at_lower_bound g n
  · exact hmono n hn

end InjectiveResolution

end CochainComplex


