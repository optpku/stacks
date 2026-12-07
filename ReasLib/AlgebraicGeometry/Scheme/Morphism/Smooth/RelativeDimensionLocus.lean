module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The locus where a smooth morphism has a prescribed finite fiber dimension is clopen. -/
theorem smoothRelativeDimensionLocus_isClopen {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (t : ℕ) :
    IsClopen {x : X | f.fiberDimensionAt x = (t : WithBot ℕ∞)} := sorry

/-- The open locus where a smooth morphism has fiber dimension `t`. -/
def smoothRelativeDimensionLocus {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (t : ℕ) : X.Opens :=
  ⟨{x : X | f.fiberDimensionAt x = (t : WithBot ℕ∞)},
    (smoothRelativeDimensionLocus_isClopen f t).isOpen⟩

/-- Membership in a smooth relative-dimension locus is the corresponding fiber-dimension
equality. -/
theorem mem_smoothRelativeDimensionLocus {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (t : ℕ) (x : X) :
    x ∈ smoothRelativeDimensionLocus f t ↔
      f.fiberDimensionAt x = (t : WithBot ℕ∞) := Iff.rfl

/-- The finite relative-dimension loci of a smooth morphism cover its source. -/
theorem smoothRelativeDimensionLocus_iSup {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] :
    iSup (smoothRelativeDimensionLocus f) = ⊤ := sorry

/-- Distinct relative-dimension loci of a smooth morphism are disjoint. -/
theorem smoothRelativeDimensionLocus_pairwiseDisjoint {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] :
    Pairwise (fun t s : ℕ ↦ Disjoint
      (smoothRelativeDimensionLocus f t : Set X)
      (smoothRelativeDimensionLocus f s : Set X)) := sorry

/-- Restriction to the fiber-dimension-`t` locus has constant relative dimension `t`. -/
@[instance]
theorem relativeDimension_smoothRelativeDimensionLocus {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (t : ℕ) :
    RelativeDimension
      (f.resLE ⊤ (smoothRelativeDimensionLocus f t) (by simp)) t := sorry

/-- Dimensions which actually occur; empty sources have no such indices. -/
def SmoothDimensionIndex {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :=
  {d : ℕ // (smoothRelativeDimensionLocus f d : Set X).Nonempty}

/-- Compactness and local constancy give finite support, without choosing a bound. -/
theorem smoothDimensionSupport_finite {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] [CompactSpace X] :
    {d : ℕ | (smoothRelativeDimensionLocus f d : Set X).Nonempty}.Finite := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ d, (smoothRelativeDimensionLocus f d : Set X) := by
    intro x _
    have hx : x ∈ iSup (smoothRelativeDimensionLocus f) := by
      rw [smoothRelativeDimensionLocus_iSup]; trivial
    simpa using hx
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun d ↦ (smoothRelativeDimensionLocus f d : Set X))
    (fun d ↦ (smoothRelativeDimensionLocus f d).isOpen) hcov
  apply s.finite_toSet.subset
  intro d hd
  obtain ⟨x, hx⟩ := hd
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have hde : d = e := by
    by_contra h
    exact Set.disjoint_left.mp (smoothRelativeDimensionLocus_pairwiseDisjoint f h) hx hxe
  simpa [hde] using he

instance finiteSmoothDimensionIndex {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] [CompactSpace X] : Finite (SmoothDimensionIndex f) :=
  (smoothDimensionSupport_finite f).to_subtype

instance isEmptySmoothDimensionIndex {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] [IsEmpty X] : IsEmpty (SmoothDimensionIndex f) :=
  ⟨fun d ↦ by obtain ⟨x, _⟩ := d.property; exact isEmptyElim x⟩

/-- The actual open subscheme at an occurring dimension. -/
def smoothDimensionStratum {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (d : SmoothDimensionIndex f) : Scheme.{u} :=
  (smoothRelativeDimensionLocus f d.val).toScheme

/-- Canonical inclusion, with no choice of a representative scheme. -/
def smoothDimensionStratumι {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (d : SmoothDimensionIndex f) :
    smoothDimensionStratum f d ⟶ X :=
  (smoothRelativeDimensionLocus f d.val).ι

instance nonemptySmoothDimensionStratum {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (d : SmoothDimensionIndex f) :
    Nonempty (smoothDimensionStratum f d) := by
  obtain ⟨x, hx⟩ := d.property
  exact ⟨⟨x, hx⟩⟩

instance isOpenImmersionSmoothDimensionStratumι {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (d : SmoothDimensionIndex f) :
    IsOpenImmersion (smoothDimensionStratumι f d) := inferInstanceAs
      (IsOpenImmersion (smoothRelativeDimensionLocus f d.val).ι)

instance isClosedImmersionSmoothDimensionStratumι {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (d : SmoothDimensionIndex f) :
    IsClosedImmersion (smoothDimensionStratumι f d) := by
  apply IsClosedImmersion.of_isPreimmersion
  change IsClosed (Set.range (smoothRelativeDimensionLocus f d.val).ι)
  rw [Scheme.Opens.range_ι]
  exact (smoothRelativeDimensionLocus_isClopen f d.val).isClosed

/-- Every point of a stratum has its indicated relative dimension in the source. -/
@[simp] theorem smoothDimensionStratum_dimension {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (d : SmoothDimensionIndex f)
    (x : smoothDimensionStratum f d) :
    f.fiberDimensionAt (smoothDimensionStratumι f d x) = (d.val : WithBot ℕ∞) :=
  x.property

/-- The specified assembly map from the disjoint union of the nonempty strata. -/
def smoothDimensionAssembly {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    (∐ smoothDimensionStratum f) ⟶ X :=
  CategoryTheory.Limits.Sigma.desc (smoothDimensionStratumι f)

/-- The assembly map is an isomorphism because the strata are disjoint and cover. -/
theorem isIso_smoothDimensionAssembly {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] : IsIso (smoothDimensionAssembly f) := by
  have hcov : (⨆ d : SmoothDimensionIndex f, (smoothDimensionStratumι f d).opensRange) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ iSup (smoothRelativeDimensionLocus f) := by
      rw [smoothRelativeDimensionLocus_iSup]; trivial
    obtain ⟨d, hd⟩ := (show ∃ d, x ∈ smoothRelativeDimensionLocus f d by simpa using hx)
    have : x ∈ (smoothDimensionStratumι f ⟨d, ⟨x, hd⟩⟩).opensRange := by
      change x ∈ (smoothRelativeDimensionLocus f d).ι.opensRange
      rw [Scheme.Opens.opensRange_ι]
      exact hd
    exact (le_iSup (fun e : SmoothDimensionIndex f ↦
      (smoothDimensionStratumι f e).opensRange) ⟨d, ⟨x, hd⟩⟩) this
  have hdisj : Pairwise (fun d e : SmoothDimensionIndex f ↦
      Disjoint (smoothDimensionStratumι f d).opensRange
        (smoothDimensionStratumι f e).opensRange) := by
    intro d e hde
    have h := smoothRelativeDimensionLocus_pairwiseDisjoint f
      (show d.val ≠ e.val from fun h ↦ hde (Subtype.ext h))
    change Disjoint (smoothRelativeDimensionLocus f d.val).ι.opensRange
      (smoothRelativeDimensionLocus f e.val).ι.opensRange
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    intro U hU hU' x hx
    exact Set.disjoint_left.mp h (hU hx) (hU' hx)
  exact (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
    (Cofan.mk X (smoothDimensionStratumι f))).mp
      (nonempty_isColimit_cofanMk_of (smoothDimensionStratumι f) hcov hdisj)

/-- Canonical scheme decomposition; for compact sources the index is finite. -/
def smoothDimensionDecomposition {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    (∐ smoothDimensionStratum f) ≅ X := by
  have hdisj : Pairwise (fun d e : SmoothDimensionIndex f ↦
      Disjoint (smoothDimensionStratumι f d).opensRange
        (smoothDimensionStratumι f e).opensRange) := by
    intro d e hde
    have h := smoothRelativeDimensionLocus_pairwiseDisjoint f
      (show d.val ≠ e.val from fun h ↦ hde (Subtype.ext h))
    change Disjoint (smoothRelativeDimensionLocus f d.val).ι.opensRange
      (smoothRelativeDimensionLocus f e.val).ι.opensRange
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    intro U hU hU' x hx
    exact Set.disjoint_left.mp h (hU hx) (hU' hx)
  letI : IsOpenImmersion (smoothDimensionAssembly f) := by
    apply isOpenImmersion_sigmaDesc
    intro d e hde
    simpa [Function.onFun_apply, disjoint_iff, Opens.ext_iff] using hdisj hde
  have hrange : (smoothDimensionAssembly f).opensRange = ⊤ := by
    apply TopologicalSpace.Opens.ext
    ext x
    constructor
    · intro _
      trivial
    · intro _
      have hx : x ∈ iSup (smoothRelativeDimensionLocus f) := by
        rw [smoothRelativeDimensionLocus_iSup]
        trivial
      obtain ⟨d, hd⟩ := (show ∃ d, x ∈ smoothRelativeDimensionLocus f d by
        simpa using hx)
      exact ⟨Sigma.ι (smoothDimensionStratum f)
          ⟨d, ⟨x, hd⟩⟩ ⟨x, hd⟩, by
            change (Sigma.desc (smoothDimensionStratumι f))
              ((Sigma.ι (smoothDimensionStratum f) ⟨d, ⟨x, hd⟩⟩) ⟨x, hd⟩) = x
            rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
            rfl⟩
  exact (smoothDimensionAssembly f).isoOpensRange ≪≫
    X.isoOfEq hrange ≪≫ X.topIso

@[simp] theorem smoothDimensionDecomposition_ι {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (d : SmoothDimensionIndex f) :
    Sigma.ι (smoothDimensionStratum f) d ≫ (smoothDimensionDecomposition f).hom =
      smoothDimensionStratumι f d := by
  simp only [smoothDimensionDecomposition, smoothDimensionAssembly, Iso.trans_hom,
    Scheme.Hom.isoOpensRange_hom_ι, Scheme.isoOfEq_hom_ι, Scheme.topIso_hom,
    Sigma.ι_desc]

end AlgebraicGeometry.Scheme.Hom
