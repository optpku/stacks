module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent.SupportDimension
public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Tensor
import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Subquotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Denominator.Product
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exact sequences from denominator products

This file packages denominator-product section morphisms and the coherent,
dimension-bounded cokernels in their two associated short exact sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.DenominatorProduct

variable {X : Scheme.{u}}

/-- A concrete denominator-product morphism `Iℱ ⟶ ℱ ⊗ ℒ`, together with its
factorization, injectivity, and cokernel-support properties. -/
structure Hom (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ) (ℱ : X.Modules) where
  hom : Subobject.underlying.obj (denominatorIdealProduct ℒ s ℱ) ⟶ ℱ ⊗ ℒ
  factor : denominatorIdealProductFactor ℒ s ℱ ≫ hom =
    denominatorSectionTensorMap ℒ s ℱ
  mono : Mono hom
  cokernelSupport : RingedSpace.moduleSupport (cokernel hom) ⊆ denominatorSupport ℒ s

namespace Hom

/-- Build a denominator-product morphism from an explicitly supplied map and
its laws. -/
def ofMap (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ) (ℱ : X.Modules)
    (hom : Subobject.underlying.obj (denominatorIdealProduct ℒ s ℱ) ⟶ ℱ ⊗ ℒ)
    (factor : denominatorIdealProductFactor ℒ s ℱ ≫ hom =
      denominatorSectionTensorMap ℒ s ℱ)
    (mono : Mono hom)
    (cokernelSupport : RingedSpace.moduleSupport (cokernel hom) ⊆ denominatorSupport ℒ s) :
    Hom ℒ s ℱ :=
  { hom, factor, mono, cokernelSupport }

/-- The morphism stored by `ofMap` is the supplied denominator-product map. -/
theorem ofMap_hom (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ) (ℱ : X.Modules)
    (hom : Subobject.underlying.obj (denominatorIdealProduct ℒ s ℱ) ⟶ ℱ ⊗ ℒ)
    (factor : denominatorIdealProductFactor ℒ s ℱ ≫ hom =
      denominatorSectionTensorMap ℒ s ℱ)
    (mono : Mono hom)
    (cokernelSupport : RingedSpace.moduleSupport (cokernel hom) ⊆ denominatorSupport ℒ s) :
    (ofMap ℒ s ℱ hom factor mono cokernelSupport).hom = hom := rfl

/-- The defining properties of a denominator-product morphism. -/
theorem spec (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ) (ℱ : X.Modules)
    (σ : Hom ℒ s ℱ) :
    denominatorIdealProductFactor ℒ s ℱ ≫ σ.hom =
        denominatorSectionTensorMap ℒ s ℱ ∧
      Mono σ.hom ∧
      RingedSpace.moduleSupport (cokernel σ.hom) ⊆ denominatorSupport ℒ s := by
  exact ⟨σ.factor, σ.mono, σ.cokernelSupport⟩

set_option backward.isDefEq.respectTransparency false in
/-- A denominator-product morphism with the prescribed factorization is unique. -/
theorem unique (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ) (ℱ : X.Modules)
    (σ τ : Hom ℒ s ℱ) : σ = τ := by
  haveI : Epi (denominatorIdealProductFactor ℒ s ℱ) := by
    dsimp [denominatorIdealProductFactor]
    infer_instance
  have h : σ.hom = τ.hom :=
    (cancel_epi (denominatorIdealProductFactor ℒ s ℱ)).1
      (σ.factor.trans τ.factor.symm)
  cases σ
  cases τ
  cases h
  rfl

end Hom

set_option backward.isDefEq.respectTransparency false in
/-- The denominator-ideal product of a coherent module is coherent on a
locally Noetherian scheme. -/
theorem idealProduct_isCoherent
    [IsLocallyNoetherian X] (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    (Subobject.underlying.obj (denominatorIdealProduct ℒ s ℱ)).IsCoherent := by
  letI : (SheafOfModules.unit X.ringCatSheaf).IsCoherent := structureSheaf_isCoherent X
  letI : (Subobject.underlying.obj (denominatorIdealSheaf ℒ s)).IsQuasicoherent :=
    denominatorIdealModule_isQuasicoherent ℒ s hs
  letI : (Subobject.underlying.obj (denominatorIdealSheaf ℒ s)).IsCoherent :=
    isCoherent_subobject_of_isQuasicoherent _ (denominatorIdealSheaf ℒ s)
  letI : (Subobject.underlying.obj (denominatorIdealSheaf ℒ s) ⊗ ℱ).IsCoherent :=
    isCoherent_tensor
  letI : Epi (denominatorIdealProductFactor ℒ s ℱ) := by
    dsimp [denominatorIdealProductFactor]
    infer_instance
  letI : (Subobject.underlying.obj (denominatorIdealProduct ℒ s ℱ)).IsFiniteType :=
    SheafOfModules.isFiniteType_of_epi (denominatorIdealProductFactor ℒ s ℱ)
  exact SheafOfModules.IsCoherent.ofMono (denominatorIdealProduct ℒ s ℱ).arrow

set_option backward.isDefEq.respectTransparency false in
/-- The cokernel of the denominator-product inclusion is coherent. -/
theorem inclusionQuotient_isCoherent
    [IsLocallyNoetherian X] (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    (cokernel (denominatorIdealProduct ℒ s ℱ).arrow).IsCoherent := by
  letI := idealProduct_isCoherent ℒ s ℱ hs
  exact SheafOfModules.IsCoherent.cokernel (denominatorIdealProduct ℒ s ℱ).arrow

set_option backward.isDefEq.respectTransparency false in
/-- The cokernel of a denominator-product section morphism is coherent. -/
theorem sectionQuotient_isCoherent
    [IsLocallyNoetherian X] (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s)
    (σ : Hom ℒ s ℱ) :
    (cokernel σ.hom).IsCoherent := by
  letI := idealProduct_isCoherent ℒ s ℱ hs
  letI : (ℱ ⊗ ℒ).IsCoherent := isCoherent_tensor_of_isInvertible ℱ ℒ
  exact SheafOfModules.IsCoherent.cokernel σ.hom

/-- On a Noetherian sober space, a closed nowhere dense subset has a strictly
smaller upper bound for an integer-valued dimension function. -/
private theorem dimension_le_on_closedNowhereDense
    {Y : Type u} [TopologicalSpace Y] [TopologicalSpace.NoetherianSpace Y]
    [QuasiSober Y] (d : Y → ℤ) [IsDimensionFunction d] (k : ℤ)
    (hd : ∀ y, d y ≤ k + 1) (T : Set Y) (hT : IsClosed T)
    (hnd : IsNowhereDense T) : ∀ y ∈ T, d y ≤ k := by
  intro y hy
  let C : irreducibleComponents Y :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  let η := genericPoints.ofComponent C
  have hη := genericPoints.isGenericPoint_ofComponent C
  have hηT : η.1 ∉ T := by
    intro hmem
    have hCT : (C : Set Y) ⊆ T := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hmem) hT
    obtain ⟨V, hV, ⟨z, hz⟩, hVC⟩ :=
      TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
        C.1 C.2
    have hzT : z ∈ interior T := interior_maximal (hVC.trans hCT) hV hz
    rw [hT.isNowhereDense_iff.mp hnd] at hzT
    exact hzT
  have hspec : η.1 ⤳ y := hη.specializes mem_irreducibleComponent
  have hne : η.1 ≠ y := fun h ↦ hηT (h.symm ▸ hy)
  have hlt := (inferInstance : IsDimensionFunction d).strict_of_specializes hspec hne
  exact (Int.lt_add_one_iff.mp (lt_of_lt_of_le hlt (hd η.1)))

set_option backward.isDefEq.respectTransparency false in
/-- The same dimension drop can be checked on affine neighbourhoods of a
locally Noetherian scheme. -/
private theorem dimension_le_on_denominatorSupport
    [IsLocallyNoetherian X] (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)
    (hd : ∀ x, d x ≤ k + 1) (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    ∀ x ∈ denominatorSupport ℒ s, d x ≤ k := by
  intro x hx
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) (by trivial)
  letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI : TopologicalSpace.NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  letI : QuasiSober U := inferInstanceAs (QuasiSober U.toScheme)
  letI : IsDimensionFunction (d ∘ (Subtype.val : U → X)) :=
    (inferInstance : IsDimensionFunction d).comp_isOpenEmbedding U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨hT, hnd⟩ := denominatorSupport_isClosed_and_isNowhereDense ℒ s hs
  have hTU : IsClosed ((Subtype.val : U → X) ⁻¹' denominatorSupport ℒ s) :=
    hT.preimage continuous_subtype_val
  have hndU : IsNowhereDense ((Subtype.val : U → X) ⁻¹' denominatorSupport ℒ s) := by
    apply hTU.isNowhereDense_iff.mpr
    have hpre : interior ((Subtype.val : U → X) ⁻¹' denominatorSupport ℒ s) =
        (Subtype.val : U → X) ⁻¹' interior (denominatorSupport ℒ s) :=
      (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage
        continuous_subtype_val (denominatorSupport ℒ s)).symm
    rw [hpre, hT.isNowhereDense_iff.mp hnd]
    rfl
  exact @dimension_le_on_closedNowhereDense (U : Set X) _
    (noetherianSpace_of_isAffineOpen U hU)
    (inferInstanceAs (QuasiSober U.toScheme)) (d ∘ Subtype.val)
    ((inferInstance : IsDimensionFunction d).comp_isOpenEmbedding
      U.isOpen.isOpenEmbedding_subtypeVal) k
    (fun y ↦ hd y.1) _ hTU hndU ⟨x, hxU⟩ hx

/-- Under the usual dimension, support, and regularity hypotheses, the
denominator-inclusion cokernel has relative support dimension at most `k`. -/
theorem inclusionQuotient_support
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    ∀ x ∈ RingedSpace.moduleSupport
      (cokernel (denominatorIdealProduct ℒ s ℱ).arrow),
      p.relativeDimensionFunction δ x ≤ k := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  intro x hx
  exact dimension_le_on_denominatorSupport (p.relativeDimensionFunction δ) k hX ℒ s hs x
    ((denominatorIdealProductInclusion_mono_and_cokernelSupport
      ℒ s hs ℱ hFEmbedded hFSupport).2 hx)

/-- Under the usual dimension, support, and regularity hypotheses, the
section-morphism cokernel has relative support dimension at most `k`. -/
theorem sectionQuotient_support
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s)
    (σ : Hom ℒ s ℱ) :
    ∀ x ∈ RingedSpace.moduleSupport (cokernel σ.hom),
      p.relativeDimensionFunction δ x ≤ k := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  intro x hx
  exact dimension_le_on_denominatorSupport (p.relativeDimensionFunction δ) k hX ℒ s hs x
    (σ.cokernelSupport hx)

/-- The coherent quotient `Q₁`, represented by the cokernel of `Iℱ ⟶ ℱ`. -/
noncomputable def inclusionQuotient
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    RingedSpace.CohLE X.toRingedSpace (p.relativeDimensionFunction δ) k :=
  ⟨⟨cokernel (denominatorIdealProduct ℒ s ℱ).arrow,
      @inclusionQuotient_isCoherent X
        (LocallyOfFiniteType.isLocallyNoetherian p) ℒ _ s ℱ _ hs⟩,
    (RingedSpace.Coh.supportDimensionLE_iff
      (p.relativeDimensionFunction δ) k _).2
      (inclusionQuotient_support p δ k ℒ s ℱ hX hXEmbedded
        hFEmbedded hFSupport hs)⟩

/-- The underlying module of `inclusionQuotient` is the canonical cokernel of
the denominator-product inclusion. -/
theorem inclusionQuotient_obj
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    (inclusionQuotient p δ k ℒ s ℱ hX hXEmbedded hFEmbedded hFSupport hs).obj.obj =
      cokernel (denominatorIdealProduct ℒ s ℱ).arrow := rfl

/-- The coherent quotient `Q₂`, represented by the cokernel of an explicit
denominator-product section morphism. -/
noncomputable def sectionQuotient
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s)
    (σ : Hom ℒ s ℱ) :
    RingedSpace.CohLE X.toRingedSpace (p.relativeDimensionFunction δ) k :=
  ⟨⟨cokernel σ.hom,
      @sectionQuotient_isCoherent X
        (LocallyOfFiniteType.isLocallyNoetherian p) ℒ _ s ℱ _ hs σ⟩,
    (RingedSpace.Coh.supportDimensionLE_iff
      (p.relativeDimensionFunction δ) k _).2
      (sectionQuotient_support p δ k ℒ s ℱ hX hXEmbedded
        hFEmbedded hFSupport hs σ)⟩

/-- The underlying module of `sectionQuotient` is the cokernel of the supplied
section morphism. -/
theorem sectionQuotient_obj
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s)
    (σ : Hom ℒ s ℱ) :
    (sectionQuotient p δ k ℒ s ℱ hX hXEmbedded hFEmbedded hFSupport hs σ).obj.obj =
      cokernel σ.hom := rfl

/-- The denominator-product inclusion yields a short exact cokernel sequence. -/
theorem inclusion_shortExact
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    (ShortComplex.cokernelSequence
      (denominatorIdealProduct ℒ s ℱ).arrow).ShortExact := by
  refine { exact := ShortComplex.cokernelSequence_exact _, mono_f := ?_ }
  change Mono (denominatorIdealProduct ℒ s ℱ).arrow
  infer_instance

/-- A regular meromorphic section induces a denominator-product morphism
`Iℱ ⟶ ℱ ⊗ ℒ`. -/
theorem exists_sectionHom
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s) :
    Nonempty (Hom ℒ s ℱ) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨f, ⟨hf, hm, hc⟩, _⟩ :=
    existsUnique_denominatorIdealProductSectionMap ℒ s hs ℱ hFEmbedded hFSupport
  exact ⟨⟨f, hf, hm, hc⟩⟩

/-- An explicit denominator-product section morphism yields a short exact
cokernel sequence. -/
theorem section_shortExact
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s)
    (σ : Hom ℒ s ℱ) :
    (ShortComplex.cokernelSequence σ.hom).ShortExact := by
  letI : Mono σ.hom := σ.mono
  refine { exact := ShortComplex.cokernelSequence_exact _, mono_f := ?_ }
  change Mono σ.hom
  exact σ.mono

/-- The two coherent denominator-product quotients have relative support
dimension at most `k`. -/
theorem quotients_support_le
    {S : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ : X.Modules) [Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (ℱ : X.Modules) [ℱ.IsCoherent]
    (hX : ∀ x, p.relativeDimensionFunction δ x ≤ k + 1)
    (hXEmbedded : X.embeddedPoints = ∅)
    (hFEmbedded : ℱ.embeddedAssociatedPoints = ∅)
    (hFSupport : RingedSpace.moduleSupport ℱ = Set.univ)
    (hs : X.toLocallyRingedSpace.IsRegularMeromorphicSection ℒ s)
    (σ : Hom ℒ s ℱ) :
    (∀ x ∈ RingedSpace.moduleSupport
        (inclusionQuotient p δ k ℒ s ℱ hX hXEmbedded
          hFEmbedded hFSupport hs).obj.obj,
        p.relativeDimensionFunction δ x ≤ k) ∧
      ∀ x ∈ RingedSpace.moduleSupport
        (sectionQuotient p δ k ℒ s ℱ hX hXEmbedded
          hFEmbedded hFSupport hs σ).obj.obj,
        p.relativeDimensionFunction δ x ≤ k := by
  exact ⟨inclusionQuotient_support p δ k ℒ s ℱ hX hXEmbedded
      hFEmbedded hFSupport hs,
    sectionQuotient_support p δ k ℒ s ℱ hX hXEmbedded
      hFEmbedded hFSupport hs σ⟩

end AlgebraicGeometry.Scheme.Modules.DenominatorProduct
