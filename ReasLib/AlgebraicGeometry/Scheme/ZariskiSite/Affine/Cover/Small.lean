module

public import Mathlib.CategoryTheory.Sites.Pretopology
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Cover.Basic

/-!
# Standard covers on the small affine Zariski site

This leaf turns finite distinguished-open covers inside an affine open into a
pretopology on the small affine Zariski carrier with arbitrary inclusions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- A standard Zariski cover of an affine open, viewed in the small affine
Zariski site. The underlying cover data is `StandardZariskiCover.OnAffineOpen`. -/
@[stacks 020T "small affine standard cover"]
abbrev SmallAffineZariskiStandardCover (U : S.smallAffineZariskiSite) :=
  StandardZariskiCover.OnAffineOpen.{u, u} S ⟨U.obj, U.property⟩

namespace SmallAffineZariskiStandardCover

/-- The `i`-th distinguished-open member of a small affine Zariski standard
cover, viewed as an affine open of `S`. -/
def siteObj {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) (i : 𝒰.index) : S.smallAffineZariskiSite where
  obj := (StandardZariskiCover.OnAffineOpen.affineOpen 𝒰 i).1
  property := (StandardZariskiCover.OnAffineOpen.affineOpen 𝒰 i).2

/-- The inclusion of the `i`-th distinguished-open member into its small
affine Zariski target. -/
def siteMap {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) (i : 𝒰.index) :
    siteObj S 𝒰 i ⟶ U :=
  ObjectProperty.homMk <|
    homOfLE (StandardZariskiCover.OnAffineOpen.affineOpen_le 𝒰 i)

/-- Applying the affine-open inclusion to a standard-cover object recovers
the distinguished open in `S.Opens`. -/
@[simp] theorem toOpens_siteObj {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) (i : 𝒰.index) :
    (smallAffineZariskiToOpens S).obj (siteObj S 𝒰 i) = 𝒰.opens i := rfl

/-- Applying the affine-open inclusion to a standard-cover map recovers the
corresponding inclusion of distinguished opens. -/
@[simp] theorem toOpens_siteMap {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) (i : 𝒰.index) :
    (smallAffineZariskiToOpens S).map (siteMap S 𝒰 i) =
      homOfLE (StandardZariskiCover.OnAffineOpen.affineOpen_le 𝒰 i) := rfl

/-- The presieve represented by a small affine Zariski standard cover. -/
def presieve {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) : Presieve U :=
  Presieve.ofArrows (siteObj S 𝒰) (siteMap S 𝒰)

/-- The distinguished opens of a small affine standard cover have supremum
equal to its target affine open. -/
theorem iSup_eq {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) :
    (⨆ i : 𝒰.index, 𝒰.opens i) = U.obj := by
  have hspan : Ideal.span (Set.range 𝒰.generator) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    rw [← 𝒰.cover, PrimeSpectrum.basicOpen_one]
  simpa only [StandardZariskiCover.OnAffineOpen.opens, iSup_range] using
    (AlgebraicGeometry.iSup_basicOpen_of_span_eq_top U.obj
      (Set.range 𝒰.generator) hspan)

end SmallAffineZariskiStandardCover

/-- A presieve on the small affine Zariski site is a standard-covering
presieve when it is represented by a finite distinguished open cover inside
its target affine open. -/
@[stacks 020T]
def smallAffineZariskiCovering {U : S.smallAffineZariskiSite} (R : Presieve U) : Prop :=
  ∃ 𝒰 : SmallAffineZariskiStandardCover S U, R = SmallAffineZariskiStandardCover.presieve S 𝒰

/-- A standard small affine Zariski cover presents a covering presieve. -/
theorem smallAffineZariskiCovering_ofStandardCover {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) :
    smallAffineZariskiCovering S (SmallAffineZariskiStandardCover.presieve S 𝒰) :=
  ⟨𝒰, rfl⟩

/-- The small affine Zariski covering predicate unfolds to its finite
standard-cover presentation. -/
theorem smallAffineZariskiCovering_iff {U : S.smallAffineZariskiSite} {R : Presieve U} :
    smallAffineZariskiCovering S R ↔
      ∃ 𝒰 : SmallAffineZariskiStandardCover S U,
        R = SmallAffineZariskiStandardCover.presieve S 𝒰 := Iff.rfl

/-- Singleton isomorphisms are covering presieves for the small affine
Zariski standard-cover presentation. -/
theorem smallAffineZariskiCovering_hasIsos :
    ∀ ⦃U V : S.smallAffineZariskiSite⦄ (f : V ⟶ U) [IsIso f],
      smallAffineZariskiCovering S (Presieve.singleton f) := by
  intro U V f _
  have hVU : V = U := by
    apply FullSubcategory.ext
    exact le_antisymm f.hom.le (inv f).hom.le
  subst V
  let 𝒰 : SmallAffineZariskiStandardCover S U :=
    { index := PUnit.{u + 1}
      finiteIndex := inferInstance
      generator := fun _ ↦ 1
      cover := by simp }
  have hobj (i : 𝒰.index) : SmallAffineZariskiStandardCover.siteObj S 𝒰 i = U := by
    apply FullSubcategory.ext
    exact S.basicOpen_one
  have hs : ∀ {W : S.smallAffineZariskiSite} (g : W ⟶ U), W = U →
      Presieve.singleton g = Presieve.singleton f := by
    intro W g h
    subst W
    have hg : g = f := by
      apply ObjectProperty.hom_ext
      exact Subsingleton.elim _ _
    rw [hg]
  refine ⟨𝒰, ?_⟩
  rw [SmallAffineZariskiStandardCover.presieve, Presieve.ofArrows_of_unique]
  exact (hs _ (hobj default)).symm

/-- Small affine standard Zariski covering presieves are stable under
pullback. -/
theorem smallAffineZariskiCovering_pullbacks :
    ∀ ⦃U V : S.smallAffineZariskiSite⦄ (f : V ⟶ U) (R : Presieve U),
      smallAffineZariskiCovering S R →
        smallAffineZariskiCovering S (Presieve.pullbackArrows f R) := by
  intro U V f R hR
  obtain ⟨𝒰, rfl⟩ := hR
  let g : 𝒰.index → Γ(S, V.obj) := fun i ↦
    S.presheaf.map (show Opposite.op U.obj ⟶ Opposite.op V.obj from
      (homOfLE f.hom.le).op) (𝒰.generator i)
  letI : IsAffine V.obj := V.property
  have htop : (⨆ i : 𝒰.index, S.basicOpen (g i)) = V.obj := by
    simp only [g, Scheme.basicOpen_res]
    rw [← inf_iSup_eq]
    change V.obj ⊓ (⨆ i : 𝒰.index, 𝒰.opens i) = V.obj
    rw [SmallAffineZariskiStandardCover.iSup_eq S 𝒰]
    exact inf_eq_left.mpr f.hom.le
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    apply V.property.iSup_basicOpen_eq_self_iff.mp
    simpa only [iSup_subtype, iSup_range] using htop
  let 𝒱 : SmallAffineZariskiStandardCover S V :=
    { index := 𝒰.index
      finiteIndex := 𝒰.finiteIndex
      generator := g
      cover := by
        rw [PrimeSpectrum.basicOpen_one]
        exact (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hspan).symm }
  refine ⟨𝒱, ?_⟩
  change Presieve.pullbackArrows f
      (Presieve.ofArrows (SmallAffineZariskiStandardCover.siteObj S 𝒰)
        (SmallAffineZariskiStandardCover.siteMap S 𝒰)) =
    Presieve.ofArrows (SmallAffineZariskiStandardCover.siteObj S 𝒱)
      (SmallAffineZariskiStandardCover.siteMap S 𝒱)
  rw [← Presieve.ofArrows_pullback]
  have hobj (i : 𝒰.index) : SmallAffineZariskiStandardCover.siteObj S 𝒱 i =
      pullback (SmallAffineZariskiStandardCover.siteMap S 𝒰 i) f := by
    apply FullSubcategory.ext
    change (S.basicOpen (g i) : S.Opens) =
      (smallAffineZariskiToOpens S).obj
        (pullback (SmallAffineZariskiStandardCover.siteMap S 𝒰 i) f)
    have hle : (S.basicOpen (g i) : S.Opens) ≤
        S.basicOpen (𝒰.generator i) := by
      simp only [g, Scheme.basicOpen_res]
      exact inf_le_right
    simp only [g, Scheme.basicOpen_res]
    apply le_antisymm
    · let a : SmallAffineZariskiStandardCover.siteObj S 𝒱 i ⟶
          SmallAffineZariskiStandardCover.siteObj S 𝒰 i :=
        ObjectProperty.homMk (homOfLE (by
          simpa [SmallAffineZariskiStandardCover.siteObj, 𝒱] using hle))
      have ha : a ≫ SmallAffineZariskiStandardCover.siteMap S 𝒰 i =
          SmallAffineZariskiStandardCover.siteMap S 𝒱 i ≫ f := by
        apply ObjectProperty.hom_ext
        exact Subsingleton.elim _ _
      have hl := (pullback.lift a
        (SmallAffineZariskiStandardCover.siteMap S 𝒱 i) ha).hom.le
      simpa [SmallAffineZariskiStandardCover.siteObj, 𝒱, g,
        Scheme.basicOpen_res] using hl
    · have hs := (pullback.snd
        (SmallAffineZariskiStandardCover.siteMap S 𝒰 i) f)
      have hf := (pullback.fst
        (SmallAffineZariskiStandardCover.siteMap S 𝒰 i) f)
      exact le_inf hs.hom.le hf.hom.le
  apply le_antisymm
  · intro W k hk
    obtain ⟨i, hWi, hk⟩ := Presieve.ofArrows_surj _ k hk
    have hEq : SmallAffineZariskiStandardCover.siteObj S 𝒱 i = W :=
      (hobj i).trans hWi
    refine Presieve.ofArrows.mk' i hEq.symm ?_
    rw [hk]
    apply ObjectProperty.hom_ext
    exact Subsingleton.elim _ _
  · intro W k hk
    obtain ⟨i, hWi, hk⟩ := Presieve.ofArrows_surj _ k hk
    have hEq : pullback (SmallAffineZariskiStandardCover.siteMap S 𝒰 i) f = W :=
      (hobj i).symm.trans hWi
    refine Presieve.ofArrows.mk' i hEq.symm ?_
    rw [hk]
    apply ObjectProperty.hom_ext
    exact Subsingleton.elim _ _

/-- Small affine standard Zariski covering presieves are stable under
refinement. -/
theorem smallAffineZariskiCovering_transitive :
    ∀ ⦃U : S.smallAffineZariskiSite⦄ (R : Presieve U)
      (Ti : ∀ ⦃V⦄ (f : V ⟶ U), R f → Presieve V),
      smallAffineZariskiCovering S R →
        (∀ ⦃V⦄ (f : V ⟶ U) (hR : R f), smallAffineZariskiCovering S (Ti f hR)) →
          smallAffineZariskiCovering S (Presieve.bind R Ti) := sorry

/-- The pretopology on affine opens of `S` generated by finite standard Zariski
covers. -/
@[stacks 020T]
def smallAffineZariskiPretopology : Pretopology S.smallAffineZariskiSite where
  coverings := fun _ ↦ { R | smallAffineZariskiCovering S R }
  has_isos := smallAffineZariskiCovering_hasIsos S
  pullbacks := smallAffineZariskiCovering_pullbacks S
  transitive := smallAffineZariskiCovering_transitive S

/-- The precoverage underlying the standard small affine Zariski
pretopology. -/
abbrev smallAffineZariskiPrecoverage : Precoverage S.smallAffineZariskiSite :=
  (smallAffineZariskiPretopology S).toPrecoverage

/-- Membership in the standard small affine Zariski precoverage is exactly
the finite distinguished-open covering predicate. -/
theorem mem_smallAffineZariskiPrecoverage_iff {U : S.smallAffineZariskiSite} {R : Presieve U} :
    R ∈ smallAffineZariskiPrecoverage S U ↔ smallAffineZariskiCovering S R := Iff.rfl

/-- The small affine Zariski topology generated by standard distinguished-open
coverings. -/
@[stacks 020T]
abbrev smallAffineZariskiTopology : GrothendieckTopology S.smallAffineZariskiSite :=
  (smallAffineZariskiPretopology S).toGrothendieck

/-- The small affine Zariski topology is generated by its standard-cover
pretopology. -/
theorem smallAffineZariskiTopology_def :
    smallAffineZariskiTopology S = (smallAffineZariskiPretopology S).toGrothendieck := rfl

/-- Every standard small affine Zariski covering presieve belongs to the
ambient topology-on-opens precoverage restricted to affine opens. -/
theorem smallAffineZariskiCovering_mem_restrictedPrecoverage
    {U : S.smallAffineZariskiSite} {R : Presieve U} (hR : smallAffineZariskiCovering S R) :
    R ∈ smallAffineZariskiRestrictedPrecoverage S U := by
  obtain ⟨𝒰, rfl⟩ := hR
  change Sieve.generate
    ((SmallAffineZariskiStandardCover.presieve S 𝒰).map
      (smallAffineZariskiToOpens S)) ∈ Opens.grothendieckTopology S U.obj
  intro x hx
  have hx' : x ∈ ⨆ i : 𝒰.index, 𝒰.opens i := by
    rwa [SmallAffineZariskiStandardCover.iSup_eq S 𝒰]
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
  refine ⟨𝒰.opens i, (smallAffineZariskiToOpens S).map
    (SmallAffineZariskiStandardCover.siteMap S 𝒰 i), ?_, hi⟩
  apply Sieve.le_generate
  exact Presieve.map.of (Presieve.ofArrows.mk i)

end AlgebraicGeometry.Scheme
