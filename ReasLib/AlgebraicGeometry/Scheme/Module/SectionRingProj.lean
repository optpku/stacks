module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.Grading
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen

/-!
# The morphism to the projective spectrum of a section ring

An invertible module whose positive homogeneous nonvanishing opens cover a scheme determines a
canonical morphism to the projective spectrum of its tensor-power section ring.  The comparison
with integral twists is represented as a morphism of graded algebra sheaves.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Opposite
open Scheme.Modules
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The section ring of an invertible scheme module has its canonical commutative-ring
structure. -/
noncomputable instance instCommRingSectionRing
    (L : X.Modules) [hL : Invertible L] :
    CommRing (RingedSpace.GradedSections.ring L) :=
  @DirectSum.commRing ℕ _ (RingedSpace.GradedSections.degree L) _ _
    (@RingedSpace.GradedSections.instGCommRing _ L
      (Invertible.ringedSpaceIsInvertible hL))

/-- The internal homogeneous summands give the section ring of an invertible scheme module its
canonical grading. -/
noncomputable instance instGradedRingSectionRing
    (L : X.Modules) [hL : Invertible L] :
    GradedRing (RingedSpace.GradedSections.grading L) :=
  @DirectSum.InternalGrading.instGradedRing ℕ _ _
    (RingedSpace.GradedSections.degree L) _
    (@RingedSpace.GradedSections.instGCommRing _ L
      (Invertible.ringedSpaceIsInvertible hL)).toGRing

/-- Positive-degree tensor-power sections have nonvanishing opens covering the scheme. -/
def IsSectionRingCover (L : X.Modules) [hL : Invertible L] : Prop :=
  ∀ x : X, ∃ n : ℕ, 0 < n ∧
    ∃ s : Γ(RingedSpace.TensorPower.sheaf L n, ⊤), x ∈ hL.nonvanishingOpen s

/-- The same homogeneous pieces, viewed as integer submodules so that the canonical
Serre-twist construction applies. This changes neither the ring nor its homogeneous elements. -/
abbrev sectionRingProjGrading (L : X.Modules) (n : ℕ) :
    Submodule ℤ (RingedSpace.GradedSections.ring L) :=
  (RingedSpace.GradedSections.grading L n).toIntSubmodule

/-- The integer-submodule presentation retains the explicit section-ring decomposition. -/
instance instGradedAlgebraSectionRingProjGrading (L : X.Modules) [Invertible L] :
    GradedAlgebra (sectionRingProjGrading L) where
  one_mem := (instGradedRingSectionRing L).one_mem
  mul_mem := (instGradedRingSectionRing L).mul_mem
  decompose' := (instGradedRingSectionRing L).decompose'
  left_inv := (instGradedRingSectionRing L).left_inv
  right_inv := (instGradedRingSectionRing L).right_inv

/-- The identity graded homomorphism from the integer-submodule presentation. -/
def sectionRingProjGradingId (L : X.Modules) [Invertible L] :
    sectionRingProjGrading L →+*ᵍ RingedSpace.GradedSections.grading L :=
  ⟨RingHom.id _, fun h ↦ h⟩

/-- Changing homogeneous subgroups to integer submodules has full projective-map domain. -/
theorem sectionRingProjGradingId_domain (L : X.Modules) [Invertible L] :
    projMapDomain (sectionRingProjGradingId L) = ⊤ := by
  classical
  change (⨆ f : PositiveHomogeneous (sectionRingProjGrading L),
    Proj.basicOpen (RingedSpace.GradedSections.grading L) f.val) = ⊤
  apply Proj.iSup_basicOpen_eq_top
  intro z hz
  rw [← DirectSum.sum_support_decompose (RingedSpace.GradedSections.grading L) z]
  refine Ideal.sum_mem _ fun c hc ↦ ?_
  by_cases hc0 : c = 0
  · subst c
    convert! Ideal.zero_mem _
  · exact Ideal.subset_span ⟨⟨_, c, Nat.pos_of_ne_zero hc0,
      (DirectSum.decompose (RingedSpace.GradedSections.grading L) z c).2⟩, rfl⟩

/-- The canonical identity change of grading presentation on the projective spectrum. -/
def sectionRingProjRegrading (L : X.Modules) [Invertible L] :
    Proj (RingedSpace.GradedSections.grading L) ⟶ Proj (sectionRingProjGrading L) :=
  (Scheme.topIso _).inv ≫
    ((Proj (RingedSpace.GradedSections.grading L)).isoOfEq
      (sectionRingProjGradingId_domain L).symm).hom ≫
    projMapMap (sectionRingProjGradingId L)

/-- The existing canonical Serre-twist algebra of the section ring. -/
abbrev sectionRingProjTwists (L : X.Modules) [Invertible L] :=
  ProjTwistAlgebra.canonical (sectionRingProjGrading L)

/-- A twist presentation supplies its underlying algebra without choosing any new data. -/
instance instCoeSectionRingProjTwistAlgebra
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] :
    Coe (ProjTwistPresentation 𝒜) (ProjTwistAlgebra 𝒜) where
  coe := ProjTwistPresentation.twistAlgebra

/-- A multiplicative comparison from a twist algebra to the integral tensor powers of an
invertible module. Only the algebra is needed; a presentation is accepted through its canonical
projection to this algebra. The grading parameter also admits the same homogeneous pieces
viewed as integer submodules, as required by the canonical Serre-twist owner. -/
structure SectionRingProjComparison
    (L : X.Modules) [hL : Invertible L]
    {σ : Type u} [SetLike σ (RingedSpace.GradedSections.ring L)]
    [AddSubgroupClass σ (RingedSpace.GradedSections.ring L)]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (P : ProjTwistAlgebra 𝒜) (f : X ⟶ Proj 𝒜) where
  /-- The comparison as a homomorphism of integral graded algebra sheaves. -/
  hom : P.pullbackAlgebra f ⟶
    @RingedSpace.InvertiblePower.gradedAlgebra _ L
      (Invertible.ringedSpaceIsInvertible hL)

namespace SectionRingProjComparison

variable {L : X.Modules} [hL : Invertible L]
variable {σ : Type u} [SetLike σ (RingedSpace.GradedSections.ring L)]
variable [AddSubgroupClass σ (RingedSpace.GradedSections.ring L)]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]
variable {P : ProjTwistAlgebra 𝒜} {f : X ⟶ Proj 𝒜}

/-- Build a comparison from a homomorphism between the coherent graded algebra models. -/
def of
    (hom : P.pullbackAlgebra f ⟶
      @RingedSpace.InvertiblePower.gradedAlgebra _ L
        (Invertible.ringedSpaceIsInvertible hL)) :
    SectionRingProjComparison L P f where
  hom := hom

/-- The actual degree-`n` comparison from the pulled-back projective twist to the integral power. -/
def component (c : SectionRingProjComparison L P f) (n : ℤ) :
    (pullback f).obj (P.actualTwist n) ⟶
      @RingedSpace.InvertiblePower.sheaf _ L
        (Invertible.ringedSpaceIsInvertible hL) n :=
  (P.pullbackIso f n).hom ≫ c.hom.hom n

/-- The actual degree-zero comparison preserves the canonical unit section. -/
theorem component_map_one (c : SectionRingProjComparison L P f) (U : (X.Opens)ᵒᵖ) :
    (((c.component 0).val.app U).hom) (P.actualOne f U) =
      @RingedSpace.InvertiblePower.oneSection _ L
        (Invertible.ringedSpaceIsInvertible hL) U := by
  change (((c.hom.hom 0).val.app U).hom)
    ((((P.pullbackIso f 0).hom.val.app U).hom) (P.actualOne f U)) = _
  exact (congrArg (((c.hom.hom 0).val.app U).hom)
    ((P.pullbackData f).map_one U)).trans (c.hom.map_one U)

/-- The actual degreewise comparison preserves multiplication of local twist sections. -/
theorem component_map_mul (c : SectionRingProjComparison L P f) (U : (X.Opens)ᵒᵖ)
    (a b : ℤ) (x : projTwistPullbackSection P.actualTwist f a U)
    (y : projTwistPullbackSection P.actualTwist f b U) :
    (((c.component (a + b)).val.app U).hom) (P.actualMul f U a b x y) =
      @RingedSpace.InvertiblePower.mulSection _ L
        (Invertible.ringedSpaceIsInvertible hL) U a b
        ((((c.component a).val.app U).hom) x)
        ((((c.component b).val.app U).hom) y) := by
  change (((c.hom.hom (a + b)).val.app U).hom)
    ((((P.pullbackIso f (a + b)).hom.val.app U).hom)
      (P.actualMul f U a b x y)) = _
  exact (congrArg (((c.hom.hom (a + b)).val.app U).hom)
    ((P.pullbackData f).map_mul U a b x y)).trans
      (c.hom.map_mul U a b _ _)

/-- A comparison is canonical when it recovers every nonnegative homogeneous section and is
locally an isomorphism in all degrees after one positive rescaling. The right side is the
explicit degree projection of the section ring; for both grading presentations used here it is
exactly the inverse of the homogeneous-summand inclusion. -/
def IsCanonical (c : SectionRingProjComparison L P f) : Prop :=
  (∀ (n : ℕ) (s : 𝒜 n),
    ((P.actualSectionMap n ≫ globalSectionsPullback f (P.actualTwist (n : ℤ)) ≫
        globalSectionsMap (c.component (n : ℤ))).hom) s =
      (((@RingedSpace.InvertiblePower.natIso _ L
        (Invertible.ringedSpaceIsInvertible hL) n).hom.val.app (op ⊤)).hom)
        (DirectSum.component ℤ ℕ (RingedSpace.GradedSections.degree L) n
          (s : RingedSpace.GradedSections.ring L))) ∧
  ∀ x : X, ∃ d : ℕ, 0 < d ∧ ∃ U : X.Opens, x ∈ U ∧
    ∀ n : ℤ, IsIso ((restrictFunctor U.ι).map (c.component ((d : ℤ) * n)))

/-- Canonicity is equivalent to section identity in nonnegative degrees and the rescaled local
isomorphism property in every integer degree. -/
theorem isCanonical_iff (c : SectionRingProjComparison L P f) :
    c.IsCanonical ↔
      ((∀ (n : ℕ) (s : 𝒜 n),
        ((P.actualSectionMap n ≫ globalSectionsPullback f (P.actualTwist (n : ℤ)) ≫
            globalSectionsMap (c.component (n : ℤ))).hom) s =
          (((@RingedSpace.InvertiblePower.natIso _ L
            (Invertible.ringedSpaceIsInvertible hL) n).hom.val.app (op ⊤)).hom)
            (DirectSum.component ℤ ℕ (RingedSpace.GradedSections.degree L) n
              (s : RingedSpace.GradedSections.ring L))) ∧
      ∀ x : X, ∃ d : ℕ, 0 < d ∧ ∃ U : X.Opens, x ∈ U ∧
        ∀ n : ℤ, IsIso ((restrictFunctor U.ι).map (c.component ((d : ℤ) * n)))) :=
  Iff.rfl

namespace IsCanonical

/-- A canonical comparison induces the identity on every nonnegative homogeneous section. -/
theorem section_identity {c : SectionRingProjComparison L P f} (hc : c.IsCanonical)
    (n : ℕ) (s : 𝒜 n) :
    ((P.actualSectionMap n ≫ globalSectionsPullback f (P.actualTwist (n : ℤ)) ≫
        globalSectionsMap (c.component (n : ℤ))).hom) s =
      (((@RingedSpace.InvertiblePower.natIso _ L
        (Invertible.ringedSpaceIsInvertible hL) n).hom.val.app (op ⊤)).hom)
        (DirectSum.component ℤ ℕ (RingedSpace.GradedSections.degree L) n
          (s : RingedSpace.GradedSections.ring L)) :=
  hc.1 n s

/-- Around every point, a positive rescaling makes all comparison components isomorphisms. -/
theorem locally_isIso {c : SectionRingProjComparison L P f} (hc : c.IsCanonical) (x : X) :
    ∃ d : ℕ, 0 < d ∧ ∃ U : X.Opens, x ∈ U ∧
      ∀ n : ℤ, IsIso ((restrictFunctor U.ι).map (c.component ((d : ℤ) * n))) :=
  hc.2 x

end IsCanonical

end SectionRingProjComparison

/-- A morphism to the projective spectrum of the section ring has the expected basic-open
preimages and a comparison with the actual Serre twists. The identity change from
additive subgroups to integer submodules lets us use the existing canonical twist algebra.
The comparison is existential, so an empty type of arbitrary presentations cannot erase it. -/
def IsSectionRingProjMap (L : X.Modules) [hL : Invertible L]
    (f : X ⟶ Proj (RingedSpace.GradedSections.grading L)) : Prop :=
  (∀ (n : ℕ) (hn : 0 < n) (s : Γ(RingedSpace.TensorPower.sheaf L n, ⊤)),
    f ⁻¹ᵁ Proj.basicOpen (RingedSpace.GradedSections.grading L)
        (DirectSum.InternalGrading.summandEquiv
          (RingedSpace.GradedSections.degree L) n s) =
      hL.nonvanishingOpen s) ∧
  ∃ c : SectionRingProjComparison L (sectionRingProjTwists L)
      (f ≫ sectionRingProjRegrading L), c.IsCanonical

/-- The section-ring projective-map predicate is characterized by its basic-open formula and
canonical twist comparison. -/
theorem isSectionRingProjMap_iff (L : X.Modules) [hL : Invertible L]
    (f : X ⟶ Proj (RingedSpace.GradedSections.grading L)) :
    IsSectionRingProjMap L f ↔
      ((∀ (n : ℕ) (hn : 0 < n) (s : Γ(RingedSpace.TensorPower.sheaf L n, ⊤)),
        f ⁻¹ᵁ Proj.basicOpen (RingedSpace.GradedSections.grading L)
            (DirectSum.InternalGrading.summandEquiv
              (RingedSpace.GradedSections.degree L) n s) =
          hL.nonvanishingOpen s) ∧
      ∃ c : SectionRingProjComparison L (sectionRingProjTwists L)
      (f ≫ sectionRingProjRegrading L), c.IsCanonical) :=
  Iff.rfl

namespace IsSectionRingProjMap

/-- The preimage of a positive homogeneous basic open is its section nonvanishing open. -/
theorem preimage_basicOpen {L : X.Modules} [hL : Invertible L]
    {f : X ⟶ Proj (RingedSpace.GradedSections.grading L)}
    (hf : IsSectionRingProjMap L f) (n : ℕ) (hn : 0 < n)
    (s : Γ(RingedSpace.TensorPower.sheaf L n, ⊤)) :
    f ⁻¹ᵁ Proj.basicOpen (RingedSpace.GradedSections.grading L)
        (DirectSum.InternalGrading.summandEquiv
          (RingedSpace.GradedSections.degree L) n s) =
      hL.nonvanishingOpen s :=
  hf.1 n hn s

/-- The map admits a comparison with the canonical Serre-twist algebra. -/
theorem comparison_exists {L : X.Modules} [Invertible L]
    {f : X ⟶ Proj (RingedSpace.GradedSections.grading L)}
    (hf : IsSectionRingProjMap L f) :
    ∃ c : SectionRingProjComparison L (sectionRingProjTwists L)
      (f ≫ sectionRingProjRegrading L), c.IsCanonical :=
  hf.2

end IsSectionRingProjMap

/-- If positive homogeneous nonvanishing opens cover a scheme, there is a morphism to the
projective spectrum of the tensor-power section ring with the canonical comparison properties. -/
theorem exists_sectionRingProj (L : X.Modules) [Invertible L]
    (h_cover : IsSectionRingCover L) :
    ∃ f : X ⟶ Proj (RingedSpace.GradedSections.grading L), IsSectionRingProjMap L f := sorry

end AlgebraicGeometry.Scheme.Modules
