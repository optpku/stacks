module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.RepresentedCell.Attachment
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.RepresentedCell.Resolution
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Properties of represented-cell filtration steps

The inclusion of one represented-cell attachment has an explicit quotient
complex: in degree `n` it is the coproduct `freeCells φ n` of represented free
modules, with zero differential. The sequence is split in each degree; the
chosen degreewise section need not be a chain map.

This provides the stage interface and exposes the countable tower, colimit,
and canonical augmentation constructed in the resolution module. The
augmentation criteria below specify quasi-isomorphism for any
supplied augmentation without assuming boundedness or termwise invertibility.
No derived universal map or lower-shriek acyclicity is asserted here.

Compare Stacks, Tags 0115 (quasi-isomorphisms), 077J (resolutions by sums of
extensions by zero), and 07AC (derived lower shriek). The present interface is
for module presheaves over an arbitrary ring presheaf; topology and
sheafification enter subsequent applications.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u v r w

namespace PresheafOfModules.RepresentedCell

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}}
  {F K : CochainComplex (PresheafOfModules.{w} R) ℤ}

/-- The required augmentation property is a homology isomorphism in every
integer degree, for the supplied map itself. -/
theorem augmentation_quasiIso_iff_homologyMap_isIso (ε : F ⟶ K) :
    QuasiIso ε ↔ ∀ n : ℤ, IsIso (HomologicalComplex.homologyMap ε n) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]

/-- A sectionwise test on the induced homology map. This concerns homology
presheaves, not bijectivity of the terms of the augmentation. -/
theorem augmentation_quasiIso_iff_homologyMap_app_bijective (ε : F ⟶ K) :
    QuasiIso ε ↔ ∀ (n : ℤ) (U : Cᵒᵖ),
      Function.Bijective ((HomologicalComplex.homologyMap ε n).app U) := by
  rw [augmentation_quasiIso_iff_homologyMap_isIso]
  constructor
  · intro h n U
    letI : IsIso (HomologicalComplex.homologyMap ε n) := h n
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstanceAs
        (IsIso ((evaluation R U).map (HomologicalComplex.homologyMap ε n))))
  · intro h n
    letI : Mono (HomologicalComplex.homologyMap ε n) :=
      PresheafOfModules.mono_of_injective (fun {U} ↦ (h n U).injective)
    letI : Epi (HomologicalComplex.homologyMap ε n) :=
      PresheafOfModules.epi_of_surjective (fun {U} ↦ (h n U).surjective)
    exact isIso_of_mono_of_epi _

namespace FiltrationStep

variable (φ : F ⟶ K) [UnivLE.{max v r, w}]
  [∀ n : ℤ, Small.{w} (Label φ n)]

/-- The displayed graded piece of the attachment: represented generators in
all integer degrees and zero differential. -/
def quotientComplex : Complex R :=
  CochainComplex.of (freeCells φ) (fun _ ↦ 0) (fun _ ↦ by simp)

@[simp] theorem quotientComplex_X (n : ℤ) :
    (quotientComplex φ).X n = ∐ summand φ n := rfl

@[simp] theorem quotientComplex_d (n : ℤ) :
    (quotientComplex φ).d n (n + 1) = 0 := by
  simp only [quotientComplex, CochainComplex.of_d]

/-- Projection to the new represented generators. The boundary coordinate
lands in the old stage, so this is a chain map to the zero-differential quotient. -/
def quotientProjection : nextComplex φ ⟶ quotientComplex φ where
  f _ := biprod.snd
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [nextComplex, quotientComplex]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    dsimp only [nextDifferential, nextTerm]
    apply biprod.hom_ext' <;> simp

@[simp] theorem quotientProjection_f (n : ℤ) :
    (quotientProjection φ).f n =
      (biprod.snd : nextTerm φ n ⟶ freeCells φ n) := rfl

@[simp] theorem inclusion_quotientProjection :
    inclusion φ ≫ quotientProjection φ = 0 := by
  ext n : 1
  exact biprod.inl_snd

/-- The filtration sequence for one actual represented-cell attachment. -/
def sequence : ShortComplex (Complex R) :=
  ShortComplex.mk (inclusion φ) (quotientProjection φ)
    (inclusion_quotientProjection φ)

/-- The same sequence in degree `n`. Its third term is literally the
coproduct of the represented generators retained by the attaching labels. -/
def degreeSequence (n : ℤ) : ShortComplex (PresheafOfModules.{w} R) :=
  ShortComplex.mk ((inclusion φ).f n) ((quotientProjection φ).f n)
    (by exact biprod.inl_snd)

/-- Explicit degreewise splitting: old-component projection and new-component
inclusion. This does not assert a splitting in the category of complexes. -/
def degreeSplitting (n : ℤ) : (degreeSequence φ n).Splitting :=
  ShortComplex.Splitting.ofHasBinaryBiproduct (F.X n) (freeCells φ n)

theorem degreeSequence_shortExact (n : ℤ) :
    (degreeSequence φ n).ShortExact :=
  (degreeSplitting φ n).shortExact

/-- The quotient projection has the cokernel universal property in each
degree. The universal cocone is the explicit biproduct cocone. -/
def degreeCokernel (n : ℤ) :
    IsColimit (CokernelCofork.ofπ ((quotientProjection φ).f n)
      (show (inclusion φ).f n ≫ (quotientProjection φ).f n = 0 from
        biprod.inl_snd)) :=
  biprod.isCokernelInlCokernelFork (F.X n) (freeCells φ n)

/-- Maps out of a graded piece are determined by the represented summands. -/
theorem quotient_hom_ext (n : ℤ) {M : PresheafOfModules.{w} R}
    {f g : (quotientComplex φ).X n ⟶ M}
    (h : ∀ a, Sigma.ι (summand φ n) a ≫ f = Sigma.ι (summand φ n) a ≫ g) :
    f = g :=
  Sigma.hom_ext f g h

end FiltrationStep

/-! The countable represented-generator tower supplied by `Resolution`.

The definitions in this namespace are a small, stable facade for subsequent
applications.  They are aliases to the canonical tower and its colimit; in
particular, no stage, transition, or augmentation is selected here.
-/
namespace Filtration

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}}
  [UnivLE.{max v r, w}] [Small.{w} C]

abbrev stageComplex (K : ResolutionComplex R) (s : ℕ) : Complex R :=
  (stage K s).complex

abbrev stageAugmentation (K : ResolutionComplex R) (s : ℕ) :
    stageComplex K s ⟶ K :=
  (stage K s).augmentation

abbrev tower (K : ResolutionComplex R) : ℕ ⥤ Complex R :=
  diagram K

abbrev colimitComplex (K : ResolutionComplex R) : Complex R :=
  replacement K

abbrev canonicalAugmentation (K : ResolutionComplex R) :
    colimitComplex K ⟶ K :=
  augmentation K

/-! The quotient and projection attached at the `s`-th transition. -/
abbrev transitionQuotient (K : ResolutionComplex R) (s : ℕ) : Complex R :=
  FiltrationStep.quotientComplex (stage K s).augmentation

abbrev transitionQuotientProjection (K : ResolutionComplex R) (s : ℕ) :
    (stageComplex K (s + 1)) ⟶ transitionQuotient K s :=
  FiltrationStep.quotientProjection (stage K s).augmentation

/-! The explicit represented-cell short complex at each transition. -/
abbrev transitionSequence (K : ResolutionComplex R) (s : ℕ) :
    ShortComplex (Complex R) :=
  FiltrationStep.sequence (stage K s).augmentation

abbrev transitionDegreeSequence (K : ResolutionComplex R) (s : ℕ) (n : ℤ) :
    ShortComplex (PresheafOfModules.{w} R) :=
  FiltrationStep.degreeSequence (stage K s).augmentation n

abbrev transitionDegreeSplitting (K : ResolutionComplex R) (s : ℕ) (n : ℤ) :
    (transitionDegreeSequence K s n).Splitting :=
  FiltrationStep.degreeSplitting (stage K s).augmentation n

abbrev transitionDegreeCokernel (K : ResolutionComplex R) (s : ℕ) (n : ℤ) :
    IsColimit (CokernelCofork.ofπ
      ((transitionQuotientProjection K s).f n)
      (show (transition K s).f n ≫ (transitionQuotientProjection K s).f n = 0 from
        biprod.inl_snd)) :=
  FiltrationStep.degreeCokernel (stage K s).augmentation n

theorem transitionQuotientProjection_f (K : ResolutionComplex R) (s : ℕ) (n : ℤ) :
    (transitionQuotientProjection K s).f n =
      (biprod.snd : (stageComplex K (s + 1)).X n ⟶
        freeCells (stage K s).augmentation n) :=
  FiltrationStep.quotientProjection_f (stage K s).augmentation n

theorem transitionDegreeSequence_shortExact (K : ResolutionComplex R) (s : ℕ)
    (n : ℤ) :
    (transitionDegreeSequence K s n).ShortExact :=
  FiltrationStep.degreeSequence_shortExact (stage K s).augmentation n

theorem transition_stage_augmentation (K : ResolutionComplex R) (s : ℕ) :
    (transition K s) ≫ stageAugmentation K (s + 1) = stageAugmentation K s :=
  transition_augmentation K s

theorem colimit_ι_canonicalAugmentation (K : ResolutionComplex R) (s : ℕ) :
    stageMap K s ≫ canonicalAugmentation K = stageAugmentation K s :=
  stageMap_augmentation K s

theorem transition_stageMap (K : ResolutionComplex R) (s : ℕ) :
    transition K s ≫ stageMap K (s + 1) = stageMap K s :=
  _root_.PresheafOfModules.RepresentedCell.transition_stageMap K s

/-! The canonical augmentation of the represented-generator colimit is a
quasi-isomorphism in all integer degrees. -/
theorem canonicalAugmentation_quasiIso (K : ResolutionComplex R) :
    QuasiIso (canonicalAugmentation K) :=
  augmentation_quasiIso K

theorem canonicalAugmentation_quasiIso_iff_homologyMap_app_bijective
    (K : ResolutionComplex R) :
    QuasiIso (canonicalAugmentation K) ↔
      ∀ (n : ℤ) (U : Cᵒᵖ),
        Function.Bijective ((HomologicalComplex.homologyMap
          (canonicalAugmentation K) n).app U) :=
  augmentation_quasiIso_iff_homologyMap_app_bijective _

end Filtration

end PresheafOfModules.RepresentedCell
