module

public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction.Injective
public import ReasLib.AlgebraicGeometry.ChowGroup.SplittingPrinciple
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import Mathlib.Algebra.Group.Center
public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Tensor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators DirectSum MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

section Homogeneous

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

/-- Embed a homogeneous nonnegative Chow-cohomology class in the full nonnegative ring. -/
def homogeneous (i : ℕ) (c : ChowCohomology.Nonnegative.degree δ p i) :
    ChowCohomology.Nonnegative.ring δ p :=
  DirectSum.of (ChowCohomology.Nonnegative.degree δ p) i c

end Homogeneous

variable {S : Scheme.{u}} (δ : S → ℤ)
variable [UniversallyCatenary S] [IsDimensionFunction δ]

/-- Restriction of a homogeneous operational Chow class along an over-morphism. -/
def restrictComponent {Y Z : Over S} [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (g : Y ⟶ Z) (i : ℕ) :
    BivariantClass δ (𝟙 Z) (i : ℤ) → BivariantClass δ (𝟙 Y) (i : ℤ) :=
  BivariantClass.restrict δ g (𝟙 Y) g IsPullback.of_id_snd (i : ℤ)

/-- `restrictComponent` is the identity-square specialization of bivariant restriction. -/
theorem restrictComponent_apply {Y Z : Over S} [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (g : Y ⟶ Z) (i : ℕ)
    (c : BivariantClass δ (𝟙 Z) (i : ℤ)) :
    restrictComponent δ g i c =
      BivariantClass.restrict δ g (𝟙 Y) g IsPullback.of_id_snd (i : ℤ) c := sorry

/-- A base-wide Chern-class operation, anchored at `p`, characterized by pullback
naturality, the canonical first-Chern cap operation, and Whitney sums. The geometric
splitting principle is a standalone theorem below, rather than an independent field.
The anchor is retained because the component operation has
codomain `ChowCohomology.Nonnegative.degree δ p i`, so dependent consumers can use
the theory directly at a chosen `S`-scheme. The tensor-twist identity is deliberately
not one of the fields. -/
structure Theory {X : Scheme.{u}} (p : X ⟶ S) [LocallyOfFiniteType p] where
  /-- The degree-`i` Chern class of a module on an `S`-scheme. -/
  baseComponent (Y : Over S) [LocallyOfFiniteType Y.hom]
    (E : Y.left.Modules) (i : ℕ) : BivariantClass δ (𝟙 Y) (i : ℤ)
  /-- Chern classes of finite locally free modules commute with pullback between
  `S`-schemes. -/
  component_pullback {Y Z : Over S} [LocallyOfFiniteType Y.hom]
      [LocallyOfFiniteType Z.hom] (g : Y ⟶ Z) (E : Z.left.Modules)
      (hE : E.IsFiniteLocallyFree) (i : ℕ) :
    restrictComponent δ g i (baseComponent Z E i) =
      baseComponent Y ((Scheme.Modules.pullback g.left).obj E) i
  /-- On line bundles, the degree-one component is the canonical first-Chern cap
  operation on every base change. -/
  component_one_cap (Y : Over S) [LocallyOfFiniteType Y.hom]
      (L : Y.left.Modules) [Scheme.Modules.Invertible L]
      {Z : Over S} [LocallyOfFiniteType Z.hom] (g : Z ⟶ Y)
      (k : ℤ) (a : RelativeChow δ Z k) :
    (baseComponent Y L 1).cap g (𝟙 Z) g IsPullback.of_id_snd k a =
      ChowGroup.firstChernClassCap δ Z
        ((Scheme.Modules.pullback g.left).obj L) k a
  /-- The degree-zero Chern class of a finite locally free module is the unit. -/
  component_zero (Y : Over S) [LocallyOfFiniteType Y.hom]
      (E : Y.left.Modules) (hE : E.IsFiniteLocallyFree) :
    baseComponent Y E 0 = ChowCohomology.one δ Y.hom
  /-- Chern classes are invariant under isomorphism of finite locally free modules. -/
  component_iso (Y : Over S) [LocallyOfFiniteType Y.hom]
      {E F : Y.left.Modules} (hE : E.IsFiniteLocallyFree)
      (hF : F.IsFiniteLocallyFree) (e : E ≅ F) (i : ℕ) :
    baseComponent Y E i = baseComponent Y F i
  /-- The degree-`i` Chern class vanishes above the rank. -/
  component_eq_zero_of_rank_lt (Y : Over S) [LocallyOfFiniteType Y.hom]
      (E : Y.left.Modules) (r : ℕ) (hE : E.IsFiniteLocallyFreeOfRank r)
      (i : ℕ) (hi : r < i) :
    baseComponent Y E i = BivariantClass.pointwiseZero δ (𝟙 Y) (i : ℤ)
  /-- Every homogeneous Chern class is central in operational Chow cohomology. -/
  component_mem_center (Y : Over S) [LocallyOfFiniteType Y.hom]
      (E : Y.left.Modules) (i : ℕ) :
    homogeneous δ Y.hom i (baseComponent Y E i) ∈
      Set.center (ChowCohomology.Nonnegative.ring δ Y.hom)
  /-- The Whitney sum formula for a biproduct of finite locally free modules. -/
  component_biprod (Y : Over S) [LocallyOfFiniteType Y.hom]
      (E F : Y.left.Modules) (hE : E.IsFiniteLocallyFree)
      (hF : F.IsFiniteLocallyFree) (i : ℕ) :
    homogeneous δ Y.hom i (baseComponent Y (E ⊞ F) i) =
      ∑ j ∈ Finset.range (i + 1),
        homogeneous δ Y.hom j (baseComponent Y E j) *
          homogeneous δ Y.hom (i - j) (baseComponent Y F (i - j))
  /-- First Chern classes turn tensor products of invertible modules into sums. -/
  component_one_tensor (Y : Over S) [LocallyOfFiniteType Y.hom]
      (L M : Y.left.Modules) (hL : L.Invertible) (hM : M.Invertible) :
    baseComponent Y (L ⊗ M) 1 =
      BivariantClass.pointwiseAdd δ (𝟙 Y) 1
        (baseComponent Y L 1) (baseComponent Y M 1)
namespace Theory

/-- The Chern-class component on the scheme at which a theory is anchored. -/
def component {S : Scheme.{u}} [UniversallyCatenary S]
    {δ : S → ℤ} [IsDimensionFunction δ]
    {X : Scheme.{u}} {p : X ⟶ S} [LocallyOfFiniteType p]
    (classes : Theory δ p) (E : X.Modules) (i : ℕ) :
    ChowCohomology.Nonnegative.degree δ p i :=
  classes.baseComponent (Over.mk p) E i

/-- The anchored component is the corresponding value of the base-wide operation. -/
theorem component_def {S : Scheme.{u}} [UniversallyCatenary S]
    {δ : S → ℤ} [IsDimensionFunction δ]
    {X : Scheme.{u}} {p : X ⟶ S} [LocallyOfFiniteType p]
    (classes : Theory δ p) (E : X.Modules) (i : ℕ) :
    classes.component E i = classes.baseComponent (Over.mk p) E i := sorry

/-- The geometric splitting construction is independent of a Chern-class operation. -/
theorem exists_splitting_principle
    {S : Scheme.{u}} (δ : S → ℤ)
    [UniversallyCatenary S] [IsDimensionFunction δ]
    (Y : Over S) [LocallyOfFiniteType Y.hom]
    (E : Y.left.Modules) (r : ℕ) [E.IsFiniteLocallyFreeOfRank r] :
    ∃ (Z : Over S) (hZ : LocallyOfFiniteType Z.hom) (g : Z ⟶ Y)
        (lines : Fin r → Z.left.Modules)
        (filtration : Fin (r + 1) → Subobject ((Scheme.Modules.pullback g.left).obj E))
        (hstep : ∀ a : Fin r, filtration a.castSucc ≤ filtration a.succ),
      (∀ a, Scheme.Modules.Invertible (lines a)) ∧
        filtration 0 = ⊥ ∧ filtration (Fin.last r) = ⊤ ∧
          (∀ a : Fin r, Nonempty
            (cokernel (Subobject.ofLE (filtration a.castSucc) (filtration a.succ)
              (hstep a)) ≅ lines a)) ∧
            ∀ i : ℕ, Function.Injective
              (@restrictComponent S δ inferInstance inferInstance Z Y
                hZ inferInstance g i) := by
  classical
  rcases Y with ⟨Y0, ⟨⟨⟩⟩, Yhom⟩
  change Y0 ⟶ S at Yhom
  letI : LocallyOfFiniteType Yhom := by assumption
  let family : Fin 1 → Y0.Modules := fun _ => E
  let ranks : Fin 1 → ℕ := fun _ => r
  haveI : ∀ j, Scheme.Modules.IsFiniteLocallyFreeOfRank (ranks j) (family j) :=
    fun j => inferInstance
  rcases AlgebraicGeometry.exists_projective_flat_splitting δ Yhom family ranks with
    ⟨P, π, d, hprojective, hflat, hdimension, hinjective, hfiltration⟩
  let Z : Over S := Over.mk (π ≫ Yhom)
  let f : Over.mk (π ≫ Yhom) ⟶ Over.mk Yhom := Over.homMk π (by rfl)
  let g : Z ⟶ Over.mk Yhom := f
  letI : Projective π := hprojective
  letI : Flat π := hflat
  letI : Scheme.Hom.RelativeDimension π d := hdimension
  letI : IsProper π := Projective.isProper hprojective
  letI : LocallyOfFiniteType π := IsProper.toLocallyOfFiniteType
  letI : LocallyOfFiniteType Z.hom := locallyOfFiniteType_comp π Yhom
  have hrestrict : Function.Injective (ChowCohomology.restrict δ f) :=
    ChowCohomology.restrict_injective_of_universallyInjectivePullback
      δ Yhom π d hinjective
  have hfil := hfiltration 0
  rcases hfil with ⟨s, hslen, hshead, hslast⟩
  dsimp [ranks] at hslen
  subst r
  let F : Fin (s.length + 1) → Subobject ((Scheme.Modules.pullback π).obj E) := fun i => s i
  let hstep : ∀ a : Fin s.length, F a.castSucc ≤ F a.succ := fun a => (s.step a).choose
  let L : Fin s.length → P.Modules := fun a =>
    cokernel (Subobject.ofLE (F a.castSucc) (F a.succ) (hstep a))
  have hL : ∀ a, Scheme.Modules.Invertible (L a) := by
    intro a
    dsimp [L, hstep, F]
    exact (s.step a).choose_spec
  have hFzero : F 0 = ⊥ := by simpa [F, RelSeries.head] using hshead
  have hFlast : F (Fin.last s.length) = ⊤ := by simpa [F, RelSeries.last] using hslast
  have hLquot : ∀ a : Fin s.length,
      Nonempty (cokernel (Subobject.ofLE (F a.castSucc) (F a.succ) (hstep a)) ≅ L a) := by
    intro a
    exact ⟨Iso.refl _⟩
  refine ⟨Z, inferInstance, g, L, F, hstep, hL, hFzero, hFlast, hLquot, ?_⟩
  intro i
  intro a b hab
  change BivariantClass δ (𝟙 (Over.mk Yhom)) (i : ℤ) at a b
  have hab' : BivariantClass.restrict δ g (𝟙 Z) g IsPullback.of_id_snd
      (i : ℤ) a =
      BivariantClass.restrict δ g (𝟙 Z) g IsPullback.of_id_snd
        (i : ℤ) b := by
    change BivariantClass.restrict δ g (𝟙 Z) g IsPullback.of_id_snd
        (i : ℤ) a =
      BivariantClass.restrict δ g (𝟙 Z) g IsPullback.of_id_snd
        (i : ℤ) b at hab
    exact hab
  apply DirectSum.of_injective (ι := ℤ)
    (β := fun n : ℤ => BivariantClass δ (𝟙 (Over.mk Yhom)) n) (i : ℤ)
  apply hrestrict
  rw [ChowCohomology.restrict_of, ChowCohomology.restrict_of]
  simpa [ChowCohomology.restrictDegree] using congrArg
    (DirectSum.of (fun n : ℤ => BivariantClass δ (𝟙 (Over.mk (π ≫ Yhom))) n) (i : ℤ)) hab'

/-- Compatibility wrapper for clients of the former structure projection.  The
   splitting statement itself is supplied by `exists_splitting_principle` and
   does not depend on the Chern-class theory argument. -/
theorem splitting_principle
    {S : Scheme.{u}} {δ : S → ℤ} [UniversallyCatenary S]
    [IsDimensionFunction δ] {X : Scheme.{u}} {p : X ⟶ S}
    [LocallyOfFiniteType p] (_classes : Theory δ p)
    (Y : Over S) [LocallyOfFiniteType Y.hom]
    (E : Y.left.Modules) (r : ℕ) [E.IsFiniteLocallyFreeOfRank r] :
    ∃ (Z : Over S) (hZ : LocallyOfFiniteType Z.hom) (g : Z ⟶ Y)
        (lines : Fin r → Z.left.Modules)
        (filtration : Fin (r + 1) → Subobject ((Scheme.Modules.pullback g.left).obj E))
        (hstep : ∀ a : Fin r, filtration a.castSucc ≤ filtration a.succ),
      (∀ a, Scheme.Modules.Invertible (lines a)) ∧
        filtration 0 = ⊥ ∧ filtration (Fin.last r) = ⊤ ∧
          (∀ a : Fin r, Nonempty
            (cokernel (Subobject.ofLE (filtration a.castSucc) (filtration a.succ)
              (hstep a)) ≅ lines a)) ∧
            ∀ i : ℕ, Function.Injective
              (@restrictComponent S δ inferInstance inferInstance Z Y
                hZ inferInstance g i) :=
  exists_splitting_principle δ Y E r

end Theory

end AlgebraicGeometry.ChernClass
