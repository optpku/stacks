module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cardinally bounded derived base-change approximations

@stack 0GYI

This leaf owns the concrete comparison and homology maps used by the cardinal approximation
lemma for a map of complexes.  The chapter-facing theorem is a thin specialization of the
source-independent `Approximation` proposition below.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- The cardinal of all terms of a cochain complex, with the degree remembered. -/
@[stacks 0GYI "total cardinal of a cochain complex"]
def totalCardinal (K : CochainComplex (ModuleCat.{v, u} R) ℤ) : Cardinal.{max u v + 1} :=
  Cardinal.lift.{max u v + 1, max u v}
    (Cardinal.mk (ULift.{max u v} (Σ i : ℤ, (K.X i : Type v))))

end CochainComplex

namespace ModuleCat.DerivedExtension

variable {R S : Type u} [CommRing R] [CommRing S]

attribute [local instance 2000] ModuleCat.derivedExtension_cell_hasLeftDerived

/-- Stacks 0GYI: cochain complexes of modules over a ring. -/
@[stacks 0GYI "cochain complexes of modules"]
abbrev Cpx (R : Type u) [Ring R] := CochainComplex (ModuleCat.{u, u} R) ℤ

/-- The cochain-level restriction-of-scalars functor for a ring homomorphism. -/
@[stacks 0GYI "cochain restriction of scalars"]
abbrev restrictionComplex (σ : R →+* S) : Cpx S ⥤ Cpx R :=
  (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex (up ℤ)

/-- The literal complex computing derived extension: extend the specified cell replacement. -/
def cellTensor (σ : R →+* S) : Cpx R ⥤ Cpx S :=
  ModuleCat.CellReplacement.functor R ⋙
    (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)

/-- Homology of the public derived extension identifies with homology of its actual cell model. -/
def cellTensorHomologyIso (σ : R →+* S) (K : Cpx R) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj K)) ≅
      ((cellTensor σ).obj K).homology i :=
  (DerivedCategory.homologyFunctor (ModuleCat S) i).mapIso
      ((ModuleCat.derivedExtensionCellIso σ).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat S) i).app ((cellTensor σ).obj K)

set_option backward.isDefEq.respectTransparency false in
/-- The model identification carries each specified derived transition to its literal cell map. -/
@[reassoc]
theorem cellTensorHomologyIso_naturality (σ : R →+* S) {K L : Cpx R}
    (f : K ⟶ L) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat S) i).map
        ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map f)) ≫
      (cellTensorHomologyIso σ L i).hom =
    (cellTensorHomologyIso σ K i).hom ≫
      HomologicalComplex.homologyMap ((cellTensor σ).map f) i := by
  simp only [cellTensorHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, ← Functor.map_comp]
  have he := (ModuleCat.derivedExtensionCellIso σ).hom.naturality f
  change (ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map f) ≫
      (ModuleCat.derivedExtensionCellIso σ).hom.app L =
    (ModuleCat.derivedExtensionCellIso σ).hom.app K ≫
      DerivedCategory.Q.map ((cellTensor σ).map f) at he
  rw [he, Functor.map_comp, Category.assoc,
    DerivedCategory.homologyFunctorFactors_hom_naturality, ← Category.assoc]

/-- The derived base-change comparison attached to a map of cochain complexes. -/
@[stacks 0GYI "derived base-change comparison"]
noncomputable def comparison {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (a : M ⟶ (restrictionComplex σ).obj N) :
    (ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj M) ⟶
      DerivedCategory.Q.obj N :=
  (ModuleCat.derivedExtensionComplexCounit σ).app M ≫
    DerivedCategory.Q.map
      (((Adjunction.mapHomologicalComplexAdjunction
        (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).homEquiv M N).symm a)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit cochain construction agrees with the extension-restriction adjunction.
Only this property proof uses the derived-adjunction certificates; the map itself does not. -/
theorem comparison_eq_homEquiv {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (a : M ⟶ (restrictionComplex σ).obj N) :
    comparison σ a = (ModuleCat.derivedExtensionRestrictionHomEquiv σ _ _).symm
      (DerivedCategory.Q.map a ≫ (ModuleCat.derivedRestrictionComplexUnit σ).app N) := by
  let adj := Adjunction.mapHomologicalComplexAdjunction
    (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)
  symm
  rw [ModuleCat.derivedExtensionRestrictionHomEquiv, Adjunction.homEquiv_counit,
    Functor.map_comp, Category.assoc]
  change (ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map a) ≫
    ((ModuleCat.derivedExtensionOfScalars σ).map
      ((ModuleCat.derivedRestrictionComplexUnit σ).app N) ≫
      (ModuleCat.derivedExtensionCounitExplicit σ).app (DerivedCategory.Q.obj N)) = _
  rw [ModuleCat.derivedExtensionCounitExplicit_fac]
  calc
    _ = ((ModuleCat.derivedExtensionComplexCounit σ).app M ≫
        DerivedCategory.Q.map
          (((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).map a)) ≫
        DerivedCategory.Q.map (adj.counit.app N) := by
      have hα := (ModuleCat.derivedExtensionComplexCounit σ).naturality a
      change (ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map a) ≫
          (ModuleCat.derivedExtensionComplexCounit σ).app ((restrictionComplex σ).obj N) =
        (ModuleCat.derivedExtensionComplexCounit σ).app M ≫
          DerivedCategory.Q.map
            (((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).map a) at hα
      simpa only [Category.assoc] using
        congrArg (fun t ↦ t ≫ DerivedCategory.Q.map (adj.counit.app N)) hα
    _ = comparison σ a := by
      simp only [comparison, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison commutes with every square of cochain maps. -/
theorem comparison_naturality {M₁ M₂ : Cpx R} {N₁ N₂ : Cpx S}
    (σ : R →+* S) (a₁ : M₁ ⟶ (restrictionComplex σ).obj N₁)
    (a₂ : M₂ ⟶ (restrictionComplex σ).obj N₂)
    (b : M₁ ⟶ M₂) (c : N₁ ⟶ N₂)
    (h : b ≫ a₂ = a₁ ≫ (restrictionComplex σ).map c) :
    (ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map b) ≫
      comparison σ a₂ = comparison σ a₁ ≫ DerivedCategory.Q.map c := by
  let adj := Adjunction.mapHomologicalComplexAdjunction
    (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)
  let L := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
  have ht : L.map b ≫ (adj.homEquiv M₂ N₂).symm a₂ =
      (adj.homEquiv M₁ N₁).symm a₁ ≫ c := by
    rw [← Adjunction.homEquiv_naturality_left_symm,
      ← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg (adj.homEquiv M₁ N₂).symm h
  have hε := (ModuleCat.derivedExtensionComplexCounit σ).naturality b
  change (ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map b) ≫
    (ModuleCat.derivedExtensionComplexCounit σ).app M₂ =
    (ModuleCat.derivedExtensionComplexCounit σ).app M₁ ≫
      DerivedCategory.Q.map (L.map b) at hε
  dsimp only [comparison]
  rw [← Category.assoc, hε, Category.assoc, ← DerivedCategory.Q.map_comp]
  change (ModuleCat.derivedExtensionComplexCounit σ).app M₁ ≫
    DerivedCategory.Q.map (L.map b ≫ (adj.homEquiv M₂ N₂).symm a₂) = _
  rw [ht, DerivedCategory.Q.map_comp, Category.assoc]

/-- The map of restricted complexes induced by a compatible pair of subobjects. -/
@[stacks 0GYI "restriction to compatible subcomplexes"]
noncomputable def restrict {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (M₁ : Subobject M) (N₁ : Subobject N)
    (a : M ⟶ (restrictionComplex σ).obj N)
    (h : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors
      (M₁.arrow ≫ a)) :
    (M₁ : Cpx R) ⟶ (restrictionComplex σ).obj (N₁ : Cpx S) :=
  (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).factorThru
      (M₁.arrow ≫ a) h ≫
    (Subobject.underlyingIso ((restrictionComplex σ).map N₁.arrow)).hom

/-- The restricted cochain map composes with the target inclusion to the original map. -/
@[reassoc]
theorem restrict_arrow {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (M₁ : Subobject M) (N₁ : Subobject N)
    (a : M ⟶ (restrictionComplex σ).obj N)
    (h : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors
      (M₁.arrow ≫ a)) :
    restrict σ M₁ N₁ a h ≫ (restrictionComplex σ).map N₁.arrow = M₁.arrow ≫ a := by
  simp only [restrict, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
    Subobject.factorThru_arrow]

/-- The induced degree-`i` homology map for a compatible pair of subcomplexes. -/
@[stacks 0GYI "homology map of a compatible base-change pair"]
noncomputable def homologyMap {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (M₁ : Subobject M) (N₁ : Subobject N)
    (a : M ⟶ (restrictionComplex σ).obj N)
    (hf : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors
      (M₁.arrow ≫ a)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (M₁ : Cpx R))) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        (DerivedCategory.Q.obj (N₁ : Cpx S)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
    (comparison σ (restrict σ M₁ N₁ a hf))

/-- The homology map induced by enlarging the source subcomplex. -/
@[stacks 0GYI "homology map of a source enlargement"]
noncomputable def sourceMap {M : Cpx R}
    (σ : R →+* S) (M₁ M₂ : Subobject M) (hM : M₁ ≤ M₂) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (M₁ : Cpx R))) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (M₂ : Cpx R))) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
    ((ModuleCat.derivedExtensionOfScalars σ).map
      (DerivedCategory.Q.map (Subobject.ofLE M₁ M₂ hM)))

/-- The homology map induced by enlarging the target subcomplex. -/
@[stacks 0GYI "homology map of a target enlargement"]
noncomputable def targetMap {N : Cpx S}
    (N₁ N₂ : Subobject N) (hN : N₁ ≤ N₂) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        (DerivedCategory.Q.obj (N₁ : Cpx S)) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        (DerivedCategory.Q.obj (N₂ : Cpx S)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
    (DerivedCategory.Q.map (Subobject.ofLE N₁ N₂ hN))

/-- The homology comparison for a compatible subcomplex pair commutes with its
actual inclusions into the ambient pair. -/
theorem homologyMap_to_ambient {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (M₁ : Subobject M) (N₁ : Subobject N)
    (a : M ⟶ (restrictionComplex σ).obj N)
    (hf : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors
      (M₁.arrow ≫ a)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
        ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map M₁.arrow)) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map (comparison σ a) =
    homologyMap σ M₁ N₁ a hf i ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
        (DerivedCategory.Q.map N₁.arrow) := by
  simpa only [Functor.map_comp, homologyMap] using
    congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map)
      (comparison_naturality σ (restrict σ M₁ N₁ a hf) a M₁.arrow N₁.arrow
        (restrict_arrow σ M₁ N₁ a hf).symm)

/-- The first vanishing step in 0GYI: an initial kernel class vanishes in the
ambient derived source. Descending this vanishing to a bounded enlargement is a
separate finite-witness obligation. -/
theorem kernel_to_ambient_eq_zero {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (M₁ : Subobject M) (N₁ : Subobject N)
    (a : M ⟶ (restrictionComplex σ).obj N) [IsIso (comparison σ a)]
    (hf : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors
      (M₁.arrow ≫ a)) (i : ℤ) :
    (kernelSubobject (homologyMap σ M₁ N₁ a hf i)).arrow ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
        ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map M₁.arrow)) = 0 := by
  apply (cancel_mono
    ((DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map (comparison σ a))).mp
  rw [zero_comp, Category.assoc, homologyMap_to_ambient σ M₁ N₁ a hf i,
    ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]

/-- The image step before finite-witness descent: each initial target class has
a preimage in the ambient derived source under the specified comparison. -/
theorem target_to_ambient_has_preimage {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (N₁ : Subobject N)
    (a : M ⟶ (restrictionComplex σ).obj N) [IsIso (comparison σ a)] (i : ℤ)
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
      (DerivedCategory.Q.obj (N₁ : Cpx S))) :
    ∃ x : (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj M)),
      ((DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map (comparison σ a)) x =
        ((DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
          (DerivedCategory.Q.map N₁.arrow)) y := by
  exact (ModuleCat.epi_iff_surjective
    ((DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
      (comparison σ a))).mp inferInstance _

/-- The derived source transition is functorial in inclusions of subcomplexes. -/
theorem sourceMap_comp {M : Cpx R} (σ : R →+* S)
    (M₁ M₂ M₃ : Subobject M) (h₁₂ : M₁ ≤ M₂) (h₂₃ : M₂ ≤ M₃) (i : ℤ) :
    sourceMap σ M₁ M₂ h₁₂ i ≫ sourceMap σ M₂ M₃ h₂₃ i =
      sourceMap σ M₁ M₃ (h₁₂.trans h₂₃) i := by
  simp only [sourceMap, ← Functor.map_comp, Subobject.ofLE_comp_ofLE]

/-- The target homology transition is functorial in inclusions of subcomplexes. -/
theorem targetMap_comp {N : Cpx S}
    (N₁ N₂ N₃ : Subobject N) (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃) (i : ℤ) :
    targetMap N₁ N₂ h₁₂ i ≫ targetMap N₂ N₃ h₂₃ i =
      targetMap N₁ N₃ (h₁₂.trans h₂₃) i := by
  simp only [targetMap, ← Functor.map_comp, Subobject.ofLE_comp_ofLE]

/-- The cardinal of the disjoint union of all source and target terms.  This is the formal
counterpart of the source expression `|⋃ Mⁱ ∪ ⋃ Nⁱ|`; the degree index is retained in each sigma. -/
@[stacks 0GYI "pair cardinal of two complexes"]
def pairCardinal {M : Cpx R} {N : Cpx S} : Cardinal :=
  M.totalCardinal + N.totalCardinal

/-- A compatible enlargement of a pair of source and target subcomplexes.  The subobjects are
concrete fields; only the containment and compatibility laws are propositions. -/
@[stacks 0GYI "compatible subcomplex enlargement"]
structure Enlargement {M : Cpx R} {N : Cpx S} (σ : R →+* S)
    (a : M ⟶ (restrictionComplex σ).obj N) (M₁ : Subobject M) (N₁ : Subobject N)
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) where
  /-- The enlarged source subcomplex. -/
  source : Subobject M
  /-- The enlarged target subcomplex. -/
  target : Subobject N
  /-- The source enlargement contains the initial source subcomplex. -/
  source_le : M₁ ≤ source
  /-- The target enlargement contains the initial target subcomplex. -/
  target_le : N₁ ≤ target
  /-- The original map restricts to the enlarged pair. -/
  compatible :
    (Subobject.mk ((restrictionComplex σ).map target.arrow)).Factors (source.arrow ≫ a)

/-- The kernel-control clause for an enlargement. -/
@[stacks 0GYI "kernel control for a subcomplex enlargement"]
def KernelControl {M : Cpx R} {N : Cpx S} {σ : R →+* S}
    {a : M ⟶ (restrictionComplex σ).obj N} {M₁ : Subobject M} {N₁ : Subobject N}
    {h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)}
    (E : Enlargement σ a M₁ N₁ h₁) : Prop :=
  ∀ i : ℤ,
    (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow ≫
      sourceMap σ M₁ E.source E.source_le i = 0

/-- The image-control clause for an enlargement. -/
@[stacks 0GYI "image control for a subcomplex enlargement"]
def ImageControl {M : Cpx R} {N : Cpx S} {σ : R →+* S}
    {a : M ⟶ (restrictionComplex σ).obj N} {M₁ : Subobject M} {N₁ : Subobject N}
    {h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)}
    (E : Enlargement σ a M₁ N₁ h₁) : Prop :=
  ∀ i : ℤ,
    imageSubobject (targetMap N₁ E.target E.target_le i) ≤
      imageSubobject (homologyMap σ E.source E.target a E.compatible i)

/-- The cardinal bound for an enlargement. -/
@[stacks 0GYI "cardinal bound for a subcomplex enlargement"]
def CardinalBound {M : Cpx R} {N : Cpx S} {σ : R →+* S}
    {a : M ⟶ (restrictionComplex σ).obj N} {M₁ : Subobject M} {N₁ : Subobject N}
    {h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)}
    (κ : Cardinal) (E : Enlargement σ a M₁ N₁ h₁) : Prop :=
  pairCardinal (M := (E.source : Cpx R)) (N := (E.target : Cpx S)) ≤
    max κ (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S)))

/-- The three independent source clauses packaged over explicit enlargement data. -/
@[stacks 0GYI "controls for a subcomplex enlargement"]
structure Controls {M : Cpx R} {N : Cpx S} {σ : R →+* S}
    {a : M ⟶ (restrictionComplex σ).obj N} {M₁ : Subobject M} {N₁ : Subobject N}
    {h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)}
    (κ : Cardinal) (E : Enlargement σ a M₁ N₁ h₁) : Prop where
  /-- Kernel classes from the initial pair vanish after mapping to the enlargement. -/
  kernel : KernelControl E
  /-- Initial target homology classes lie in the image from the enlarged source. -/
  image : ImageControl E
  /-- The enlargement has the prescribed cardinal bound. -/
  cardinal : CardinalBound κ E

namespace Enlargement

variable {M : Cpx R} {N : Cpx S} {σ : R →+* S}
    {a : M ⟶ (restrictionComplex σ).obj N} {M₁ : Subobject M} {N₁ : Subobject N}
    {h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)}
    (E : Enlargement σ a M₁ N₁ h₁)
    (E' : Enlargement σ a E.source E.target E.compatible)

/-- Compose two specified enlargements by retaining the actual final subcomplexes. -/
def trans : Enlargement σ a M₁ N₁ h₁ where
  source := E'.source
  target := E'.target
  source_le := E.source_le.trans E'.source_le
  target_le := E.target_le.trans E'.target_le
  compatible := E'.compatible

@[simp] theorem trans_source : (E.trans E').source = E'.source := rfl

@[simp] theorem trans_target : (E.trans E').target = E'.target := rfl

/-- Kernel classes killed by the first step remain killed in the composite enlargement. -/
theorem kernelControl_trans (hE : KernelControl E) : KernelControl (E.trans E') := by
  intro i
  change (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow ≫
    sourceMap σ M₁ E'.source (E.source_le.trans E'.source_le) i = 0
  rw [← sourceMap_comp σ M₁ E.source E'.source E.source_le E'.source_le i,
    ← Category.assoc, hE i, zero_comp]

/-- Image coverage for the second step covers the initial target classes as well. -/
theorem imageControl_trans (hE' : ImageControl E') : ImageControl (E.trans E') := by
  intro i
  change imageSubobject
    (targetMap N₁ E'.target (E.target_le.trans E'.target_le) i) ≤
      imageSubobject (homologyMap σ E'.source E'.target a E'.compatible i)
  rw [← targetMap_comp N₁ E.target E'.target E.target_le E'.target_le i]
  exact (imageSubobject_comp_le (targetMap N₁ E.target E.target_le i)
    (targetMap E.target E'.target E'.target_le i)).trans (hE' i)

/-- The same specified bound is preserved by composition of two bounded steps. -/
theorem cardinalBound_trans (κ : Cardinal.{u + 1})
    (hE : CardinalBound κ E) (hE' : CardinalBound κ E') :
    CardinalBound κ (E.trans E') := by
  change pairCardinal (M := (E'.source : Cpx R)) (N := (E'.target : Cpx S)) ≤
    max κ (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S)))
  exact hE'.trans (max_le (le_max_left _ _) hE)

/-- A specified kernel-killing step followed by a specified image-covering step yields
all three controls on the same final pair of subcomplexes. -/
theorem controls_trans (κ : Cardinal.{u + 1})
    (hK : KernelControl E) (hI : ImageControl E')
    (hE : CardinalBound κ E) (hE' : CardinalBound κ E') :
    Controls κ (E.trans E') where
  kernel := E.kernelControl_trans E' hK
  image := E.imageControl_trans E' hI
  cardinal := E.cardinalBound_trans E' κ hE hE'

end Enlargement

/-- The canonical cardinal attached to a commutative-ring map. -/
@[stacks 0GYI "cardinal attached to a ring map"]
def mapCardinal (_ : R →+* S) : Cardinal.{u + 1} :=
  max (Cardinal.lift.{u + 1, u} (Cardinal.mk R))
    (max (Cardinal.lift.{u + 1, u} (Cardinal.mk S))
      (Cardinal.lift.{u + 1, u} Cardinal.aleph0))

/-- The canonical bound controls source coefficients. -/
theorem sourceCardinal_le_mapCardinal (σ : R →+* S) :
    Cardinal.lift.{u + 1, u} (Cardinal.mk R) ≤ mapCardinal σ := le_max_left _ _

/-- The canonical bound controls target coefficients. -/
theorem targetCardinal_le_mapCardinal (σ : R →+* S) :
    Cardinal.lift.{u + 1, u} (Cardinal.mk S) ≤ mapCardinal σ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The canonical bound is infinite. -/
theorem aleph0_le_mapCardinal (σ : R →+* S) :
    Cardinal.aleph0 ≤ mapCardinal σ := by
  unfold mapCardinal
  rw [Cardinal.lift_aleph0]
  exact le_max_of_le_right (le_max_right _ _)

/-- The displayed K-projective replacement respects the prescribed bound for
0GYI, with the degree index included and the universe lift explicit. -/
theorem replacement_totalCardinal_le (σ : R →+* S) (M : Cpx R) :
    (ModuleCat.CellReplacement.replacement M).totalCardinal ≤
      max (mapCardinal σ) M.totalCardinal := by
  let κ : Cardinal.{u} := max (Cardinal.mk R)
    (max Cardinal.aleph0 (Cardinal.mk (Σ i : ℤ, M.X i)))
  have hω : Cardinal.aleph0 ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hR : Cardinal.mk (Shrink.{u} R) ≤ κ := by
    rw [(equivShrink R).symm.cardinal_eq]
    exact le_max_left _ _
  have hM (i : ℤ) : Cardinal.mk (M.X i) ≤ κ :=
    (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun i : ℤ ↦ M.X i) i).injective).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have h : Cardinal.lift.{u + 1, u}
      (Cardinal.mk (Σ i : ℤ, (ModuleCat.CellReplacement.replacement M).X i)) ≤
        Cardinal.lift.{u + 1, u} κ := Cardinal.lift_le.mpr
    (ModuleCat.CellReplacement.replacement_sections_cardinal_le M κ hω hR hM)
  have hb : Cardinal.lift.{u + 1, u} κ ≤ max (mapCardinal σ) M.totalCardinal := by
    dsimp only [κ]
    rw [Cardinal.lift_max, Cardinal.lift_max, Cardinal.lift_aleph0]
    apply max_le ((sourceCardinal_le_mapCardinal σ).trans (le_max_left _ _))
    apply max_le ((aleph0_le_mapCardinal σ).trans (le_max_left _ _))
    simpa only [CochainComplex.totalCardinal, Cardinal.mk_uLift, Cardinal.lift_id] using
      (le_max_right (mapCardinal σ) M.totalCardinal)
  calc
    _ ≤ Cardinal.lift.{u + 1, u} κ := by
      simpa only [CochainComplex.totalCardinal, Cardinal.mk_uLift, Cardinal.lift_id] using h
    _ ≤ _ := hb

/-!
## Finite homogeneous seeds

The carriers below are spans of specified elements and their differentials.  In particular,
no approximation theorem, small-subcomplex existence theorem, or monicity of `a` is used.
-/
namespace FiniteSeed

attribute [local instance] Classical.propDecidable

set_option backward.isDefEq.respectTransparency false

/-- A finite collection of homogeneous elements in each of the two ambient complexes. -/
@[ext]
structure Seeds (M : Cpx R) (N : Cpx S) where
  /-- Homogeneous source seeds. -/
  source : Finset (Σ i : ℤ, M.X i)
  /-- Homogeneous target seeds. -/
  target : Finset (Σ i : ℤ, N.X i)

instance (M : Cpx R) (N : Cpx S) : PartialOrder (Seeds M N) where
  le e f := e.source ⊆ f.source ∧ e.target ⊆ f.target
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm e f h k := Seeds.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

noncomputable instance (M : Cpx R) (N : Cpx S) : SemilatticeSup (Seeds M N) := by
  classical
  exact
    { (inferInstance : PartialOrder (Seeds M N)) with
      sup := fun e f ↦ ⟨e.source ∪ f.source, e.target ∪ f.target⟩
      le_sup_left := fun _ _ ↦ ⟨Finset.subset_union_left, Finset.subset_union_left⟩
      le_sup_right := fun _ _ ↦ ⟨Finset.subset_union_right, Finset.subset_union_right⟩
      sup_le := fun _ _ _ h k ↦ ⟨Finset.union_subset h.1 k.1, Finset.union_subset h.2 k.2⟩ }

instance (M : Cpx R) (N : Cpx S) : OrderBot (Seeds M N) where
  bot := ⟨∅, ∅⟩
  bot_le _ := ⟨Finset.empty_subset _, Finset.empty_subset _⟩

section DifferentialSpan

variable {A : Type u} [Ring A] (K : Cpx A)

/-- Adjoin generators and their differentials, then take the degreewise module span. -/
def differentialSpan (g : ∀ i, Set (K.X i)) (i : ℤ) : Submodule A (K.X i) :=
  Submodule.span A (g i ∪ {x | ∃ j, ∃ y ∈ g j, (K.d j i).hom y = x})

theorem subset_differentialSpan (g : ∀ i, Set (K.X i)) (i : ℤ) :
    g i ⊆ differentialSpan K g i :=
  fun _ hx ↦ Submodule.subset_span (Or.inl hx)

theorem differentialSpan_mono {g h : ∀ i, Set (K.X i)} (hgh : ∀ i, g i ⊆ h i) :
    ∀ i, differentialSpan K g i ≤ differentialSpan K h i := by
  intro i
  apply Submodule.span_mono
  rintro x (hx | ⟨j, y, hy, rfl⟩)
  · exact Or.inl (hgh i hx)
  · exact Or.inr ⟨j, y, hgh j hy, rfl⟩

theorem differentialSpan_d (g : ∀ i, Set (K.X i)) (i j : ℤ)
    {x : K.X i} (hx : x ∈ differentialSpan K g i) :
    (K.d i j).hom x ∈ differentialSpan K g j := by
  change x ∈ (differentialSpan K g j).comap (K.d i j).hom
  apply (Submodule.span_le.mpr ?_) hx
  rintro y (hy | ⟨k, z, hz, rfl⟩)
  · exact Submodule.subset_span (Or.inr ⟨i, y, hy, rfl⟩)
  · have hzero : (K.d i j).hom ((K.d k i).hom z) = 0 := by
      exact congrArg (fun f : K.X k ⟶ K.X j ↦ f.hom z) (K.d_comp_d k i j)
    change (K.d i j).hom ((K.d k i).hom z) ∈ differentialSpan K g j
    rw [hzero]
    exact Submodule.zero_mem _

/-- The span is the least differential-stable family containing the generators. -/
theorem differentialSpan_le (g : ∀ i, Set (K.X i))
    (P : ∀ i, Submodule A (K.X i)) (hg : ∀ i, g i ⊆ P i)
    (hd : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j) :
    ∀ i, differentialSpan K g i ≤ P i := by
  intro i
  apply Submodule.span_le.mpr
  rintro x (hx | ⟨j, y, hy, rfl⟩)
  · exact hg i hx
  · exact hd j i y (hg j hy)

/-- A differential-stable family of literal submodules carries an actual complex. -/
def subcomplex (P : ∀ i, Submodule A (K.X i))
    (hd : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j) : Cpx A where
  X i := ModuleCat.of A (P i)
  d i j := ModuleCat.ofHom
    (((K.d i j).hom.domRestrict (P i)).codRestrict (P j) (fun x ↦ hd i j x x.property))
  shape i j hij := by
    ext x
    exact congrArg (fun f : K.X i ⟶ K.X j ↦ f.hom x) (K.shape i j hij)
  d_comp_d' i j k _ _ := by
    ext x
    exact congrArg (fun f : K.X i ⟶ K.X k ↦ f.hom x) (K.d_comp_d i j k)

/-- The literal componentwise inclusion. -/
def inclusion (P : ∀ i, Submodule A (K.X i))
    (hd : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j) : subcomplex K P hd ⟶ K where
  f i := ModuleCat.ofHom (P i).subtype
  comm' _ _ _ := rfl

instance inclusion_mono (P : ∀ i, Submodule A (K.X i))
    (hd : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j) : Mono (inclusion K P hd) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

/-- Inclusions between literal subcomplexes act by the identity on ambient elements. -/
def transition (P Q : ∀ i, Submodule A (K.X i))
    (hP : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j)
    (hQ : ∀ i j x, x ∈ Q i → (K.d i j).hom x ∈ Q j)
    (hPQ : ∀ i, P i ≤ Q i) : subcomplex K P hP ⟶ subcomplex K Q hQ where
  f i := ModuleCat.ofHom (Submodule.inclusion (hPQ i))
  comm' _ _ _ := rfl

@[reassoc (attr := simp)]
theorem transition_inclusion (P Q : ∀ i, Submodule A (K.X i))
    (hP : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j)
    (hQ : ∀ i j x, x ∈ Q i → (K.d i j).hom x ∈ Q j)
    (hPQ : ∀ i, P i ≤ Q i) :
    transition K P Q hP hQ hPQ ≫ inclusion K Q hQ = inclusion K P hP := rfl

/-- Identity and composition of literal inclusions need no expansion of generated carriers. -/
theorem transition_refl (P : ∀ i, Submodule A (K.X i))
    (hP : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j) :
    transition K P P hP hP (fun _ ↦ le_rfl) = 𝟙 _ := by
  ext i x
  rfl

theorem transition_comp (P Q T : ∀ i, Submodule A (K.X i))
    (hP : ∀ i j x, x ∈ P i → (K.d i j).hom x ∈ P j)
    (hQ : ∀ i j x, x ∈ Q i → (K.d i j).hom x ∈ Q j)
    (hT : ∀ i j x, x ∈ T i → (K.d i j).hom x ∈ T j)
    (hPQ : ∀ i, P i ≤ Q i) (hQT : ∀ i, Q i ≤ T i) :
    transition K P Q hP hQ hPQ ≫ transition K Q T hQ hT hQT =
      transition K P T hP hT (fun i ↦ (hPQ i).trans (hQT i)) := by
  ext i x
  rfl

/-- A span has the size bound of its generators and coefficient ring, at any infinite bound. -/
theorem span_cardinal_le {V : Type u} [AddCommGroup V] [Module A V]
    (g : Set V) (κ : Cardinal.{u}) (hω : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk A ≤ κ) (hg : Cardinal.mk g ≤ κ) :
    Cardinal.mk (Submodule.span A g) ≤ κ := by
  classical
  let f := Finsupp.linearCombination A (fun x : g ↦ (x : V))
  have hf : LinearMap.range f = Submodule.span A g := by
    exact (Finsupp.span_eq_range_linearCombination A g).symm
  calc
    Cardinal.mk (Submodule.span A g) = Cardinal.mk (LinearMap.range f) := by rw [hf]
    _ ≤ Cardinal.mk (g →₀ A) := Cardinal.mk_le_of_surjective f.surjective_rangeRestrict
    _ ≤ Cardinal.mk (Finset (g × A)) :=
      Cardinal.mk_le_of_injective (Finsupp.graph_injective _ _)
    _ ≤ Cardinal.mk (List (g × A)) :=
      Cardinal.mk_le_of_surjective List.toFinset_surjective
    _ ≤ max Cardinal.aleph0 (Cardinal.mk (g × A)) := Cardinal.mk_list_le_max _
    _ ≤ κ := max_le hω (by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hω] using
        mul_le_mul' hg hA)

/-- Unions of two sets preserve any infinite cardinal bound. -/
theorem union_cardinal_le {V : Type u} (g h : Set V) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hg : Cardinal.mk g ≤ κ) (hh : Cardinal.mk h ≤ κ) :
    Cardinal.mk (g ∪ h : Set V) ≤ κ := by
  apply (Cardinal.mk_union_le g h).trans
  simpa only [Cardinal.add_eq_self hω] using add_le_add hg hh

/-- A countable family of bounded sets has bounded total cardinal. -/
theorem sigma_cardinal_le {V : ℤ → Type u} (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hV : ∀ i, Cardinal.mk (V i) ≤ κ) :
    Cardinal.mk (Σ i, V i) ≤ κ := by
  calc
    _ = Cardinal.sum (fun i ↦ Cardinal.mk (V i)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℤ ↦ κ) := Cardinal.sum_le_sum _ _ hV
    _ = κ := by
      simp only [Cardinal.sum_const, Cardinal.mk_int, Cardinal.lift_aleph0,
        Cardinal.lift_uzero, Cardinal.aleph0_mul_eq hω]

/-- Abstract module homology is a quotient of cycles, which embed in the middle term. -/
theorem homology_cardinal_le (i : ℤ) : Cardinal.mk (K.homology i) ≤ Cardinal.mk (K.X i) :=
  (Cardinal.mk_le_of_surjective
    ((ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance)).trans
      (Cardinal.mk_le_of_injective
        ((ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance))

/-- Differential closure preserves a specified infinite bound, rather than merely smallness. -/
theorem differentialSpan_cardinal_le (g : ∀ i, Set (K.X i)) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hA : Cardinal.mk A ≤ κ)
    (hg : ∀ i, Cardinal.mk (g i) ≤ κ) (i : ℤ) :
    Cardinal.mk (differentialSpan K g i) ≤ κ := by
  apply span_cardinal_le _ κ hω hA
  apply union_cardinal_le _ _ κ hω (hg i)
  let f : (Σ j, g j) → {x : K.X i | ∃ j, ∃ y ∈ g j, (K.d j i).hom y = x} :=
    fun x ↦ ⟨(K.d x.1 i).hom x.2, x.1, x.2, x.2.property, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, j, y, hy, rfl⟩
    exact ⟨⟨j, ⟨y, hy⟩⟩, rfl⟩
  exact (Cardinal.mk_le_of_surjective hf).trans (sigma_cardinal_le κ hω hg)

end DifferentialSpan

variable {M : Cpx R} {N : Cpx S} (σ : R →+* S)
    (a : M ⟶ (restrictionComplex σ).obj N) (M₁ : Subobject M) (N₁ : Subobject N)

/-- Initial source elements and the specified finite homogeneous source seeds. -/
def sourceGenerators (e : Seeds M N) (i : ℤ) : Set (M.X i) :=
  Set.range (M₁.arrow.f i).hom ∪ {x | (⟨i, x⟩ : Σ i, M.X i) ∈ e.source}

/-- The source carrier, closed under the differential. -/
def sourceTerms (e : Seeds M N) (i : ℤ) : Submodule R (M.X i) :=
  differentialSpan M (sourceGenerators M₁ e) i

/-- Target generators include the image of the entire generated source under `a`. -/
def targetGenerators (e : Seeds M N) (i : ℤ) : Set (N.X i) :=
  (Set.range (N₁.arrow.f i).hom ∪ {x | (⟨i, x⟩ : Σ i, N.X i) ∈ e.target}) ∪
    {y | ∃ x, x ∈ sourceTerms M₁ e i ∧ (a.f i).hom x = y}

/-- The target carrier, closed under both the differential and the action of `a`. -/
def targetTerms (e : Seeds M N) (i : ℤ) : Submodule S (N.X i) :=
  differentialSpan N (targetGenerators σ a M₁ N₁ e) i

/-- The generated source complex. -/
def source (e : Seeds M N) : Cpx R :=
  subcomplex M (sourceTerms M₁ e) (fun i j _ hx ↦ differentialSpan_d M _ i j hx)

/-- The generated target complex. -/
def target (e : Seeds M N) : Cpx S :=
  subcomplex N (targetTerms σ a M₁ N₁ e) (fun i j _ hx ↦ differentialSpan_d N _ i j hx)

/-- Inclusion of the generated source into the ambient complex. -/
def sourceι (e : Seeds M N) : source M₁ e ⟶ M := inclusion M _ _

/-- Inclusion of the generated target into the ambient complex. -/
def targetι (e : Seeds M N) : target σ a M₁ N₁ e ⟶ N := inclusion N _ _

instance sourceι_mono (e : Seeds M N) : Mono (sourceι M₁ e) :=
  inferInstanceAs (Mono (inclusion M _ _))

instance targetι_mono (e : Seeds M N) : Mono (targetι σ a M₁ N₁ e) :=
  inferInstanceAs (Mono (inclusion N _ _))

theorem source_seed_mem (e : Seeds M N) (i : ℤ) (x : M.X i)
    (hx : (⟨i, x⟩ : Σ i, M.X i) ∈ e.source) : x ∈ sourceTerms M₁ e i :=
  subset_differentialSpan M _ i (Or.inr hx)

theorem target_seed_mem (e : Seeds M N) (i : ℤ) (x : N.X i)
    (hx : (⟨i, x⟩ : Σ i, N.X i) ∈ e.target) : x ∈ targetTerms σ a M₁ N₁ e i :=
  subset_differentialSpan N _ i (Or.inl (Or.inr hx))

theorem map_mem (e : Seeds M N) (i : ℤ) (x : M.X i)
    (hx : x ∈ sourceTerms M₁ e i) : (a.f i).hom x ∈ targetTerms σ a M₁ N₁ e i :=
  subset_differentialSpan N _ i (Or.inr ⟨x, hx, rfl⟩)

/-- The original source embeds by its actual ambient inclusion. -/
def initialSource (e : Seeds M N) : (M₁ : Cpx R) ⟶ source M₁ e where
  f i := ModuleCat.ofHom ((M₁.arrow.f i).hom.codRestrict (sourceTerms M₁ e i)
    (fun x ↦ subset_differentialSpan M _ i (Or.inl ⟨x, rfl⟩)))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : (M₁ : Cpx R).X i ⟶ M.X j ↦ f.hom x) (M₁.arrow.comm i j)

/-- The original target embeds by its actual ambient inclusion. -/
def initialTarget (e : Seeds M N) : (N₁ : Cpx S) ⟶ target σ a M₁ N₁ e where
  f i := ModuleCat.ofHom ((N₁.arrow.f i).hom.codRestrict (targetTerms σ a M₁ N₁ e i)
    (fun x ↦ subset_differentialSpan N _ i (Or.inl (Or.inl ⟨x, rfl⟩))))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : (N₁ : Cpx S).X i ⟶ N.X j ↦ f.hom x) (N₁.arrow.comm i j)

/-- Restrict the specified map to the literal generated carriers. -/
def map (e : Seeds M N) : source M₁ e ⟶ (restrictionComplex σ).obj (target σ a M₁ N₁ e) where
  f i := ModuleCat.ofHom (X := sourceTerms M₁ e i)
    (Y := ((ModuleCat.restrictScalars σ).obj
      (ModuleCat.of S (targetTerms σ a M₁ N₁ e i)) : Type u))
    { toFun := fun x ↦ ⟨(a.f i).hom x, map_mem σ a M₁ N₁ e i x x.property⟩
      map_add' := fun x y ↦ Subtype.ext ((a.f i).hom.map_add x y)
      map_smul' := fun r x ↦ Subtype.ext ((a.f i).hom.map_smul r x) }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : M.X i ⟶ ((restrictionComplex σ).obj N).X j ↦
      f.hom (x : sourceTerms M₁ e i).val)
      (a.comm i j)

@[reassoc (attr := simp)]
theorem map_targetι (e : Seeds M N) :
    map σ a M₁ N₁ e ≫ (restrictionComplex σ).map (targetι σ a M₁ N₁ e) =
      sourceι M₁ e ≫ a := by
  ext i x
  rfl

@[reassoc (attr := simp)]
theorem initialSource_ι (e : Seeds M N) : initialSource M₁ e ≫ sourceι M₁ e = M₁.arrow := by
  ext i x
  rfl

@[reassoc (attr := simp)]
theorem initialTarget_ι (e : Seeds M N) :
    initialTarget σ a M₁ N₁ e ≫ targetι σ a M₁ N₁ e = N₁.arrow := by
  ext i x
  rfl

theorem sourceTerms_mono {e f : Seeds M N} (h : e ≤ f) :
    ∀ i, sourceTerms M₁ e i ≤ sourceTerms M₁ f i := by
  apply differentialSpan_mono
  intro i x hx
  exact hx.elim Or.inl (fun hx ↦ Or.inr (h.1 hx))

theorem targetTerms_mono {e f : Seeds M N} (h : e ≤ f) :
    ∀ i, targetTerms σ a M₁ N₁ e i ≤ targetTerms σ a M₁ N₁ f i := by
  apply differentialSpan_mono
  rintro i x ((hx | hx) | ⟨y, hy, rfl⟩)
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr (h.2 hx))
  · exact Or.inr ⟨y, sourceTerms_mono M₁ h i hy, rfl⟩

/-- Source transition induced by inclusion of seeds (in particular by either seed union). -/
def sourceMap {e f : Seeds M N} (h : e ≤ f) : source M₁ e ⟶ source M₁ f :=
  transition M _ _ _ _ (sourceTerms_mono M₁ h)

/-- Target transition induced by inclusion of seeds. -/
def targetMap {e f : Seeds M N} (h : e ≤ f) :
    target σ a M₁ N₁ e ⟶ target σ a M₁ N₁ f :=
  transition N _ _ _ _ (targetTerms_mono σ a M₁ N₁ h)

/-- Finite seed unions provide a specified common upper bound. -/
theorem directed : Directed (· ≤ ·) (fun e : Seeds M N ↦ e) := by
  classical
  intro e f
  exact ⟨e ⊔ f, le_sup_left, le_sup_right⟩

/-- Leastness of the generated pair among differential-stable compatible submodules. -/
theorem least (e : Seeds M N)
    (P : ∀ i, Submodule R (M.X i)) (Q : ∀ i, Submodule S (N.X i))
    (hP : ∀ i j x, x ∈ P i → (M.d i j).hom x ∈ P j)
    (hQ : ∀ i j x, x ∈ Q i → (N.d i j).hom x ∈ Q j)
    (hM : ∀ i x, (M₁.arrow.f i).hom x ∈ P i)
    (hN : ∀ i x, (N₁.arrow.f i).hom x ∈ Q i)
    (he : ∀ i x, (⟨i, x⟩ : Σ i, M.X i) ∈ e.source → x ∈ P i)
    (hf : ∀ i x, (⟨i, x⟩ : Σ i, N.X i) ∈ e.target → x ∈ Q i)
    (ha : ∀ i x, x ∈ P i → (a.f i).hom x ∈ Q i) :
    (∀ i, sourceTerms M₁ e i ≤ P i) ∧ (∀ i, targetTerms σ a M₁ N₁ e i ≤ Q i) := by
  have hs : ∀ i, sourceTerms M₁ e i ≤ P i := by
    apply differentialSpan_le M _ P _ hP
    rintro i x (⟨y, rfl⟩ | hx)
    · exact hM i y
    · exact he i x hx
  refine ⟨hs, ?_⟩
  apply differentialSpan_le N _ Q _ hQ
  rintro i x ((⟨y, rfl⟩ | hx) | ⟨y, hy, rfl⟩)
  · exact hN i y
  · exact hf i x hx
  · exact ha i y (hs i hy)

/-- Transitions commute with the specified restricted map. -/
theorem map_naturality {e f : Seeds M N} (h : e ≤ f) :
    sourceMap M₁ h ≫ map σ a M₁ N₁ f =
      map σ a M₁ N₁ e ≫ (restrictionComplex σ).map (targetMap σ a M₁ N₁ h) := by
  ext i x
  rfl

/-- The maps from the initial source are compatible with every external transition. -/
@[reassoc (attr := simp)]
theorem initialSource_naturality {e f : Seeds M N} (h : e ≤ f) :
    initialSource M₁ e ≫ sourceMap M₁ h = initialSource M₁ f := by
  ext i x
  rfl

/-- The maps from the initial target are compatible with the same external transitions. -/
@[reassoc (attr := simp)]
theorem initialTarget_naturality {e f : Seeds M N} (h : e ≤ f) :
    initialTarget σ a M₁ N₁ e ≫ targetMap σ a M₁ N₁ h = initialTarget σ a M₁ N₁ f := by
  ext i x
  rfl

/-- The generated complexes form a functor indexed by finite seeds. -/
def sourceDiagram : Seeds M N ⥤ Cpx R where
  obj e := source M₁ e
  map h := sourceMap M₁ (leOfHom h)
  map_id _ := transition_refl M _ _
  map_comp _ _ := (transition_comp M _ _ _ _ _ _ _ _).symm

/-- The target diagram uses the same seed index as the source diagram. -/
def targetDiagram : Seeds M N ⥤ Cpx S where
  obj e := target σ a M₁ N₁ e
  map h := targetMap σ a M₁ N₁ (leOfHom h)
  map_id _ := transition_refl N _ _
  map_comp _ _ := (transition_comp N _ _ _ _ _ _ _ _).symm

/-- The ambient source is a cocone via the actual inclusions. -/
def sourceCocone : Cocone (sourceDiagram M₁ (N := N)) where
  pt := M
  ι.app e := sourceι M₁ e
  ι.naturality _ _ _ := by ext i x <;> rfl

/-- The ambient target is a cocone via the actual inclusions. -/
def targetCocone : Cocone (targetDiagram σ a M₁ N₁) where
  pt := N
  ι.app e := targetι σ a M₁ N₁ e
  ι.naturality _ _ _ := by ext i x <;> rfl

/-- The finite-seed index is filtered; seed union is its common-upper-bound operation. -/
theorem isFiltered : IsFiltered (Seeds M N) := by
  classical
  infer_instance

/-- Every ambient source element is in the stage with that singleton homogeneous seed. -/
theorem source_exhaustive (i : ℤ) (x : M.X i) :
    ∃ e : Seeds M N, x ∈ sourceTerms M₁ e i := by
  classical
  exact ⟨⟨{⟨i, x⟩}, ∅⟩, source_seed_mem M₁ _ i x (Finset.mem_singleton_self _)⟩

/-- Every ambient target element is in the stage with that singleton homogeneous seed. -/
theorem target_exhaustive (i : ℤ) (x : N.X i) :
    ∃ e : Seeds M N, x ∈ targetTerms σ a M₁ N₁ e i := by
  classical
  exact ⟨⟨∅, {⟨i, x⟩}⟩, target_seed_mem σ a M₁ N₁ _ i x
    (Finset.mem_singleton_self _)⟩

/-- In every degree, the source inclusions exhibit the ambient module as the filtered colimit. -/
def sourceIsColimitAt (i : ℤ) : IsColimit
    ((HomologicalComplex.eval (ModuleCat R) (up ℤ) i).mapCocone
      (sourceCocone M₁ (N := N))) := by
  classical
  apply isColimitOfReflects (forget (ModuleCat R))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨e, hx⟩ := source_exhaustive M₁ (N := N) i x
    exact ⟨e, ⟨x, hx⟩, rfl⟩
  · intro e x y h
    exact ⟨e, 𝟙 e, Subtype.ext h⟩

/-- In every degree, the target inclusions exhibit the ambient module as the filtered colimit. -/
def targetIsColimitAt (i : ℤ) : IsColimit
    ((HomologicalComplex.eval (ModuleCat S) (up ℤ) i).mapCocone
      (targetCocone σ a M₁ N₁)) := by
  classical
  apply isColimitOfReflects (forget (ModuleCat S))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨e, hx⟩ := target_exhaustive σ a M₁ N₁ i x
    exact ⟨e, ⟨x, hx⟩, rfl⟩
  · intro e x y h
    exact ⟨e, 𝟙 e, Subtype.ext h⟩

/-- External finite support for the replacement of the source family. -/
theorem replacement_source_rep (i : ℤ) (x : (ModuleCat.CellReplacement.replacement M).X i) :
    ∃ (e : Seeds M N) (y : (ModuleCat.CellReplacement.replacement (source M₁ e)).X i),
      (ModuleCat.CellReplacement.replacementMap (sourceι M₁ e)).f i y = x := by
  letI : ∀ e : Seeds M N, Mono ((sourceCocone M₁).ι.app e) := fun e ↦ sourceι_mono M₁ e
  apply ModuleCat.CellReplacement.replacementMap_jointly_surjective
    (sourceDiagram M₁) (sourceCocone M₁) _ i x
  intro j y
  obtain ⟨e, hy⟩ := source_exhaustive M₁ (N := N) j y
  exact ⟨e, ⟨y, hy⟩, rfl⟩

/-- The external source family remains a termwise colimit after replacement and tensoring. -/
def cellTensorSourceIsColimitAt (i : ℤ) : IsColimit
    ((HomologicalComplex.eval (ModuleCat S) (up ℤ) i).mapCocone
      ((cellTensor σ).mapCocone (sourceCocone M₁ (N := N)))) := by
  letI : ∀ e : Seeds M N, Mono ((sourceCocone M₁).ι.app e) := fun e ↦ sourceι_mono M₁ e
  have hc := ModuleCat.CellReplacement.replacementIsColimitAt
    (sourceDiagram M₁ (N := N)) (sourceCocone M₁ (N := N)) (fun j y ↦ by
      obtain ⟨e, hy⟩ := source_exhaustive M₁ (N := N) j y
      exact ⟨e, ⟨y, hy⟩, rfl⟩) i
  exact isColimitOfPreserves (ModuleCat.extendScalars σ) hc

/-- Each ambient derived source class is represented in a bounded external pair. -/
theorem source_homology_rep (i : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
      ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj M))) :
    ∃ (e : Seeds M N)
      (y : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (source M₁ e)))),
      ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
        ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map (sourceι M₁ e)))) y = x := by
  obtain ⟨e, y, hy⟩ := ModuleCat.CellReplacement.homology_jointly_surjective
    (sourceDiagram M₁ ⋙ cellTensor σ) ((cellTensor σ).mapCocone (sourceCocone M₁))
    (cellTensorSourceIsColimitAt σ M₁) i ((cellTensorHomologyIso σ M i).hom x)
  change HomologicalComplex.homologyMap ((cellTensor σ).map (sourceι M₁ e)) i y =
    (cellTensorHomologyIso σ M i).hom x at hy
  refine ⟨e, (cellTensorHomologyIso σ (source M₁ e) i).inv y, ?_⟩
  apply (ModuleCat.mono_iff_injective (cellTensorHomologyIso σ M i).hom).mp inferInstance
  rw [← ModuleCat.comp_apply, cellTensorHomologyIso_naturality, ModuleCat.comp_apply]
  simpa only [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] using hy

/-- A derived source class killed in the ambient source is killed at a later external index. -/
theorem source_homology_eventually_zero (i : ℤ) (e : Seeds M N)
    (x : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
      ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (source M₁ e))))
    (hx : ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
      ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map (sourceι M₁ e)))) x = 0) :
    ∃ (f : Seeds M N) (h : e ≤ f),
      ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
        ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map (sourceMap M₁ h)))) x = 0 := by
  have he : HomologicalComplex.homologyMap ((cellTensor σ).map (sourceι M₁ e)) i
      ((cellTensorHomologyIso σ (source M₁ e) i).hom x) = 0 := by
    rw [← ModuleCat.comp_apply, ← cellTensorHomologyIso_naturality, ModuleCat.comp_apply, hx,
      map_zero]
  obtain ⟨f, h, hh⟩ := ModuleCat.CellReplacement.homology_eventually_zero
    (sourceDiagram M₁ ⋙ cellTensor σ) ((cellTensor σ).mapCocone (sourceCocone M₁))
    (cellTensorSourceIsColimitAt σ M₁) i e _ he
  refine ⟨f, leOfHom h, ?_⟩
  apply (ModuleCat.mono_iff_injective (cellTensorHomologyIso σ (source M₁ f) i).hom).mp
    inferInstance
  rw [map_zero, ← ModuleCat.comp_apply, cellTensorHomologyIso_naturality, ModuleCat.comp_apply]
  exact hh

/-- Vanishing of target classes is likewise witnessed at a later external pair. -/
theorem target_homology_eventually_zero (i : ℤ) (e : Seeds M N)
    (x : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
      (DerivedCategory.Q.obj (target σ a M₁ N₁ e)))
    (hx : ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
      (DerivedCategory.Q.map (targetι σ a M₁ N₁ e))) x = 0) :
    ∃ (f : Seeds M N) (h : e ≤ f),
      ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
        (DerivedCategory.Q.map (targetMap σ a M₁ N₁ h))) x = 0 := by
  let H := DerivedCategory.homologyFunctor (ModuleCat S) i
  let t (K : Cpx S) : H.obj (DerivedCategory.Q.obj K) ⟶ K.homology i :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat S) i).hom.app K
  have hn {K L : Cpx S} (f : K ⟶ L) : H.map (DerivedCategory.Q.map f) ≫ t L =
      t K ≫ HomologicalComplex.homologyMap f i :=
    DerivedCategory.homologyFunctorFactors_hom_naturality f i
  have he : HomologicalComplex.homologyMap (targetι σ a M₁ N₁ e) i
      (t (target σ a M₁ N₁ e) x) = 0 := by
    exact (ConcreteCategory.congr_hom (hn (targetι σ a M₁ N₁ e)) x).symm.trans
      ((congrArg (t N) hx).trans (map_zero _))
  obtain ⟨f, h, hh⟩ := ModuleCat.CellReplacement.homology_eventually_zero
    (targetDiagram σ a M₁ N₁) (targetCocone σ a M₁ N₁)
    (targetIsColimitAt σ a M₁ N₁) i e _ he
  refine ⟨f, leOfHom h, ?_⟩
  apply (ModuleCat.mono_iff_injective (t (target σ a M₁ N₁ f))).mp inferInstance
  exact (ConcreteCategory.congr_hom (hn (targetMap σ a M₁ N₁ (leOfHom h))) x).trans
    (hh.trans (map_zero _).symm)

open scoped ChangeOfRings in
/-- Extension of scalars has the size of a span of the generators `1 ⊗ x`. -/
theorem extendScalars_cardinal_le (V : ModuleCat.{u} R) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hS : Cardinal.mk S ≤ κ) (hV : Cardinal.mk V ≤ κ) :
    Cardinal.mk ((ModuleCat.extendScalars σ).obj V) ≤ κ := by
  let g : V → (ModuleCat.extendScalars σ).obj V := fun x ↦ (1 : S) ⊗ₜ[R, σ] x
  have hg : Submodule.span S (Set.range g) = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul s x =>
        change S at s
        have he : (s : S) • g x = (s ⊗ₜ[R, σ] x : (ModuleCat.extendScalars σ).obj V) := by
          change ((s * 1 : S) ⊗ₜ[R, σ] x) = (s ⊗ₜ[R, σ] x)
          rw [mul_one]
        exact he ▸ (Submodule.span S (Set.range g)).smul_mem s (Submodule.subset_span ⟨x, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have h := span_cardinal_le (Set.range g) κ hω hS (Cardinal.mk_range_le.trans hV)
  rw [hg] at h
  rw [← (Submodule.topEquiv : (⊤ : Submodule S ((ModuleCat.extendScalars σ).obj V)) ≃ₗ[S]
    (ModuleCat.extendScalars σ).obj V).toEquiv.cardinal_eq]
  exact h

/-- The same bound controls all degrees of the literal tensor replacement at once. -/
theorem cellTensor_homology_sections_cardinal_le (K : Cpx R) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hR : Cardinal.mk R ≤ κ) (hS : Cardinal.mk S ≤ κ)
    (hK : ∀ i, Cardinal.mk (K.X i) ≤ κ) :
    Cardinal.mk (Σ i : ℤ, ((cellTensor σ).obj K).homology i) ≤ κ := by
  apply sigma_cardinal_le κ hω
  intro i
  apply (homology_cardinal_le ((cellTensor σ).obj K) i).trans
  apply extendScalars_cardinal_le σ _ κ hω hS
  apply ModuleCat.CellReplacement.replacement_term_cardinal_le K κ hω _ hK i
  simpa only [(equivShrink R).symm.cardinal_eq] using hR

/-- The bound applies to the actual public derived homology, by its canonical cell comparison. -/
theorem derived_source_homology_sections_cardinal_le (K : Cpx R) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hR : Cardinal.mk R ≤ κ) (hS : Cardinal.mk S ≤ κ)
    (hK : ∀ i, Cardinal.mk (K.X i) ≤ κ) :
    Cardinal.mk (Σ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
      ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj K))) ≤ κ := by
  rw [(Equiv.sigmaCongrRight (fun i ↦ (cellTensorHomologyIso σ K i).toLinearEquiv.toEquiv)).cardinal_eq]
  exact cellTensor_homology_sections_cardinal_le σ K κ hω hR hS hK

/-- All target homology degrees have the same bound as the target terms. -/
theorem derived_target_homology_sections_cardinal_le (K : Cpx S) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hK : ∀ i, Cardinal.mk (K.X i) ≤ κ) :
    Cardinal.mk (Σ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
      (DerivedCategory.Q.obj K)) ≤ κ := by
  let e (i : ℤ) :
      (DerivedCategory.homologyFunctor (ModuleCat S) i).obj (DerivedCategory.Q.obj K) ≃ K.homology i :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat S) i).app K).toLinearEquiv.toEquiv
  rw [(Equiv.sigmaCongrRight e).cardinal_eq]
  exact sigma_cardinal_le κ hω (fun i ↦ (homology_cardinal_le K i).trans (hK i))

/-- A homogeneous slice of a finite seed has at most countable cardinal. -/
theorem seed_cardinal_le (V : ℤ → Type u) (e : Finset (Σ i, V i)) (i : ℤ) :
    Cardinal.mk {x : V i | (⟨i, x⟩ : Σ i, V i) ∈ e} ≤ Cardinal.aleph0 := by
  let f : {x : V i | (⟨i, x⟩ : Σ i, V i) ∈ e} → e :=
    fun x ↦ ⟨⟨i, x.val⟩, x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
  exact (Cardinal.mk_le_of_injective hf).trans Cardinal.mk_lt_aleph0.le

/-- The source terms obey any infinite bound controlling coefficients and initial terms. -/
theorem sourceTerms_cardinal_le (e : Seeds M N) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hR : Cardinal.mk R ≤ κ)
    (hM : ∀ i, Cardinal.mk ((M₁ : Cpx R).X i) ≤ κ) (i : ℤ) :
    Cardinal.mk (sourceTerms M₁ e i) ≤ κ := by
  apply differentialSpan_cardinal_le M _ κ hω hR
  intro j
  exact union_cardinal_le _ _ κ hω ((Cardinal.mk_range_le).trans (hM j))
    ((seed_cardinal_le (fun i ↦ M.X i) e.source j).trans hω)

/-- The target terms obey the same bound, including all images of generated source terms. -/
theorem targetTerms_cardinal_le (e : Seeds M N) (κ : Cardinal.{u})
    (hω : Cardinal.aleph0 ≤ κ) (hR : Cardinal.mk R ≤ κ) (hS : Cardinal.mk S ≤ κ)
    (hM : ∀ i, Cardinal.mk ((M₁ : Cpx R).X i) ≤ κ)
    (hN : ∀ i, Cardinal.mk ((N₁ : Cpx S).X i) ≤ κ) (i : ℤ) :
    Cardinal.mk (targetTerms σ a M₁ N₁ e i) ≤ κ := by
  apply differentialSpan_cardinal_le N _ κ hω hS
  intro j
  apply union_cardinal_le _ _ κ hω
  · exact union_cardinal_le _ _ κ hω (Cardinal.mk_range_le.trans (hN j))
      ((seed_cardinal_le (fun i ↦ N.X i) e.target j).trans hω)
  · let f : sourceTerms M₁ e j →
        {y : N.X j | ∃ x, x ∈ sourceTerms M₁ e j ∧ (a.f j).hom x = y} :=
      fun x ↦ ⟨(a.f j).hom x, x, x.property, rfl⟩
    have hf : Function.Surjective f := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact (Cardinal.mk_le_of_surjective hf).trans (sourceTerms_cardinal_le M₁ e κ hω hR hM j)

/-- The two literal complexes satisfy the specified pair-cardinal bound. -/
theorem pairCardinal_le (e : Seeds M N) :
    pairCardinal (M := source M₁ e) (N := target σ a M₁ N₁ e) ≤
      max (mapCardinal σ) (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))) := by
  let κ : Cardinal.{u} := max (Cardinal.mk R) (max (Cardinal.mk S)
    (max Cardinal.aleph0
      (Cardinal.mk (Σ i : ℤ, (M₁ : Cpx R).X i) +
        Cardinal.mk (Σ i : ℤ, (N₁ : Cpx S).X i))))
  have hR : Cardinal.mk R ≤ κ := le_max_left _ _
  have hS : Cardinal.mk S ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hω : Cardinal.aleph0 ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpair : Cardinal.mk (Σ i : ℤ, (M₁ : Cpx R).X i) +
      Cardinal.mk (Σ i : ℤ, (N₁ : Cpx S).X i) ≤ κ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM (i : ℤ) : Cardinal.mk ((M₁ : Cpx R).X i) ≤ κ :=
    (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun i : ℤ ↦ (M₁ : Cpx R).X i) i).injective).trans
        (self_le_add_right _ _ |>.trans hpair)
  have hN (i : ℤ) : Cardinal.mk ((N₁ : Cpx S).X i) ≤ κ :=
    (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun i : ℤ ↦ (N₁ : Cpx S).X i) i).injective).trans
        (self_le_add_left _ _ |>.trans hpair)
  have hsrc : Cardinal.mk (Σ i : ℤ, (source M₁ e).X i) ≤ κ :=
    sigma_cardinal_le κ hω (sourceTerms_cardinal_le M₁ e κ hω hR hM)
  have htgt : Cardinal.mk (Σ i : ℤ, (target σ a M₁ N₁ e).X i) ≤ κ :=
    sigma_cardinal_le κ hω (targetTerms_cardinal_le σ a M₁ N₁ e κ hω hR hS hM hN)
  have hsum : Cardinal.mk (Σ i : ℤ, (source M₁ e).X i) +
      Cardinal.mk (Σ i : ℤ, (target σ a M₁ N₁ e).X i) ≤ κ := by
    simpa only [Cardinal.add_eq_self hω] using add_le_add hsrc htgt
  have hκ : Cardinal.lift.{u + 1, u} κ ≤ max (mapCardinal σ)
      (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))) := by
    dsimp only [κ]
    rw [Cardinal.lift_max, Cardinal.lift_max, Cardinal.lift_max, Cardinal.lift_aleph0]
    apply max_le ((sourceCardinal_le_mapCardinal σ).trans (le_max_left _ _))
    apply max_le ((targetCardinal_le_mapCardinal σ).trans (le_max_left _ _))
    apply max_le ((aleph0_le_mapCardinal σ).trans (le_max_left _ _))
    simpa only [pairCardinal, CochainComplex.totalCardinal, Cardinal.mk_uLift,
      Cardinal.lift_id, Cardinal.lift_add] using
        (le_max_right (mapCardinal σ)
          (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))))
  apply le_trans _ hκ
  simpa only [pairCardinal, CochainComplex.totalCardinal, Cardinal.mk_uLift,
    Cardinal.lift_id, ← Cardinal.lift_add] using Cardinal.lift_le.mpr hsum

/-- Package the literal generated carriers in the existing enlargement interface. -/
def enlargement
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a))
    (e : Seeds M N) : Enlargement σ a M₁ N₁ h₁ where
  source := Subobject.mk (sourceι M₁ e)
  target := Subobject.mk (targetι σ a M₁ N₁ e)
  source_le := by
    simpa only [Subobject.mk_arrow] using
      Subobject.mk_le_mk_of_comm (initialSource M₁ e) (initialSource_ι M₁ e)
  target_le := by
    simpa only [Subobject.mk_arrow] using
      Subobject.mk_le_mk_of_comm (initialTarget σ a M₁ N₁ e) (initialTarget_ι σ a M₁ N₁ e)
  compatible := by
    rw [Subobject.mk_factors_iff]
    refine ⟨(Subobject.underlyingIso (sourceι M₁ e)).hom ≫ map σ a M₁ N₁ e ≫
      (restrictionComplex σ).map (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv, ?_⟩
    change ((Subobject.underlyingIso (sourceι M₁ e)).hom ≫ map σ a M₁ N₁ e ≫
      (restrictionComplex σ).map (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv) ≫
        (restrictionComplex σ).map (Subobject.mk (targetι σ a M₁ N₁ e)).arrow =
          (Subobject.mk (sourceι M₁ e)).arrow ≫ a
    simp only [Category.assoc, ← Functor.map_comp, Subobject.underlyingIso_arrow, map_targetι]
    rw [← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

/-- Isomorphic complexes have the same total cardinal, including the degree index. -/
theorem totalCardinal_eq_of_iso {A : Type u} [Ring A] {K L : Cpx A} (f : K ≅ L) :
    K.totalCardinal = L.totalCardinal := by
  unfold CochainComplex.totalCardinal
  simp only [Cardinal.mk_uLift, Cardinal.lift_id]
  congr 1
  exact (Equiv.sigmaCongrRight
    (fun i ↦ ((HomologicalComplex.eval (ModuleCat A) (up ℤ) i).mapIso f).toLinearEquiv.toEquiv)).cardinal_eq

/-- The enlargement satisfies the canonical bound in the unchanged public interface. -/
theorem enlargement_cardinalBound
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a))
    (e : Seeds M N) : CardinalBound (mapCardinal σ) (enlargement σ a M₁ N₁ h₁ e) := by
  change pairCardinal (M := (Subobject.mk (sourceι M₁ e) : Cpx R))
      (N := (Subobject.mk (targetι σ a M₁ N₁ e) : Cpx S)) ≤ _
  unfold pairCardinal
  rw [totalCardinal_eq_of_iso (Subobject.underlyingIso (sourceι M₁ e)),
    totalCardinal_eq_of_iso (Subobject.underlyingIso (targetι σ a M₁ N₁ e))]
  exact pairCardinal_le σ a M₁ N₁ e

/-- Containment of seeds gives containment of the actual source subobjects. -/
theorem enlargement_source_mono
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a))
    {e f : Seeds M N} (h : e ≤ f) :
    (enlargement σ a M₁ N₁ h₁ e).source ≤ (enlargement σ a M₁ N₁ h₁ f).source :=
  Subobject.mk_le_mk_of_comm (sourceMap M₁ h) (transition_inclusion M _ _ _ _ _)

/-- Containment of seeds gives containment of the actual target subobjects. -/
theorem enlargement_target_mono
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a))
    {e f : Seeds M N} (h : e ≤ f) :
    (enlargement σ a M₁ N₁ h₁ e).target ≤ (enlargement σ a M₁ N₁ h₁ f).target :=
  Subobject.mk_le_mk_of_comm (targetMap σ a M₁ N₁ h) (transition_inclusion N _ _ _ _ _)

/-- Vanishing of an initial derived source class descends to a finite external pair. -/
theorem initial_source_eventually_zero (i : ℤ)
    (x : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
      ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (M₁ : Cpx R))))
    (hx : ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
      ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map M₁.arrow))) x = 0) :
    ∃ e : Seeds M N, ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
      ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map (initialSource M₁ e)))) x = 0 := by
  let F := DerivedCategory.Q ⋙ ModuleCat.derivedExtensionOfScalars σ ⋙
    DerivedCategory.homologyFunctor (ModuleCat S) i
  have hz : F.map (sourceι M₁ (⊥ : Seeds M N))
      (F.map (initialSource M₁ (⊥ : Seeds M N)) x) = 0 := by
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, initialSource_ι]
    exact hx
  obtain ⟨e, h, he⟩ := source_homology_eventually_zero σ M₁ i (⊥ : Seeds M N)
    (F.map (initialSource M₁ (⊥ : Seeds M N)) x) hz
  refine ⟨e, ?_⟩
  change F.map (sourceMap M₁ h) (F.map (initialSource M₁ (⊥ : Seeds M N)) x) = 0 at he
  rw [← ModuleCat.comp_apply, ← Functor.map_comp, initialSource_naturality] at he
  exact he

/-- Every initial kernel class vanishes in a specified-size external compatible pair. -/
theorem kernel_finite_witness
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a))
    [IsIso (comparison σ a)] (i : ℤ)
    (x : (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i) : ModuleCat S)) :
    ∃ e : Seeds M N,
      pairCardinal (M := source M₁ e) (N := target σ a M₁ N₁ e) ≤
        max (mapCardinal σ) (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))) ∧
      ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
        ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map (initialSource M₁ e))))
          ((kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow x) = 0 := by
  have hx := ConcreteCategory.congr_hom (kernel_to_ambient_eq_zero σ M₁ N₁ a h₁ i) x
  simp only [ModuleCat.comp_apply] at hx
  obtain ⟨e, he⟩ := initial_source_eventually_zero σ M₁ i _ hx
  exact ⟨e, pairCardinal_le σ a M₁ N₁ e, he⟩

/-- Each initial target class has a compatible preimage in a bounded external pair.
Equality with the target class is descended as a finite boundary relation, not merely
asserted after mapping to the ambient target. -/
theorem target_finite_witness [IsIso (comparison σ a)] (i : ℤ)
    (y : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
      (DerivedCategory.Q.obj (N₁ : Cpx S))) :
    ∃ (e : Seeds M N)
      (x : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (source M₁ e)))),
      pairCardinal (M := source M₁ e) (N := target σ a M₁ N₁ e) ≤
        max (mapCardinal σ) (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))) ∧
      ((DerivedCategory.homologyFunctor (ModuleCat S) i).map (comparison σ (map σ a M₁ N₁ e))) x =
        ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
          (DerivedCategory.Q.map (initialTarget σ a M₁ N₁ e))) y := by
  let H := DerivedCategory.homologyFunctor (ModuleCat S) i
  let b (e : Seeds M N) := H.map (comparison σ (map σ a M₁ N₁ e))
  obtain ⟨x, hx⟩ := target_to_ambient_has_preimage σ N₁ a i y
  obtain ⟨e, x', hx'⟩ := source_homology_rep σ M₁ i x
  change H.map (comparison σ a) x = H.map (DerivedCategory.Q.map N₁.arrow) y at hx
  change H.map ((ModuleCat.derivedExtensionOfScalars σ).map
    (DerivedCategory.Q.map (sourceι M₁ e))) x' = x at hx'
  have hc : H.map ((ModuleCat.derivedExtensionOfScalars σ).map
      (DerivedCategory.Q.map (sourceι M₁ e))) ≫ H.map (comparison σ a) =
      b e ≫ H.map (DerivedCategory.Q.map (targetι σ a M₁ N₁ e)) := by
    simpa only [Functor.map_comp] using congrArg H.map
      (comparison_naturality σ (map σ a M₁ N₁ e) a (sourceι M₁ e) (targetι σ a M₁ N₁ e)
        (map_targetι σ a M₁ N₁ e).symm)
  have heq : H.map (DerivedCategory.Q.map (targetι σ a M₁ N₁ e)) (b e x') =
      H.map (DerivedCategory.Q.map N₁.arrow) y := by
    calc
      _ = H.map (comparison σ a) (H.map ((ModuleCat.derivedExtensionOfScalars σ).map
          (DerivedCategory.Q.map (sourceι M₁ e))) x') :=
        (ConcreteCategory.congr_hom hc x').symm
      _ = _ := by rw [hx', hx]
  have hz : H.map (DerivedCategory.Q.map (targetι σ a M₁ N₁ e))
      (b e x' - H.map (DerivedCategory.Q.map (initialTarget σ a M₁ N₁ e)) y) = 0 := by
    rw [map_sub, heq, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      initialTarget_ι, sub_self]
  obtain ⟨f, h, hh⟩ := target_homology_eventually_zero σ a M₁ N₁ i e _ hz
  have hh' : H.map (DerivedCategory.Q.map (targetMap σ a M₁ N₁ h)) (b e x') =
      H.map (DerivedCategory.Q.map (initialTarget σ a M₁ N₁ f)) y := by
    change H.map (DerivedCategory.Q.map (targetMap σ a M₁ N₁ h))
      (b e x' - H.map (DerivedCategory.Q.map (initialTarget σ a M₁ N₁ e)) y) = 0 at hh
    rw [map_sub, sub_eq_zero] at hh
    have hw : H.map (DerivedCategory.Q.map (initialTarget σ a M₁ N₁ e)) ≫
        H.map (DerivedCategory.Q.map (targetMap σ a M₁ N₁ h)) =
        H.map (DerivedCategory.Q.map (initialTarget σ a M₁ N₁ f)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, initialTarget_naturality]
    exact hh.trans (ConcreteCategory.congr_hom hw y)
  have ht : H.map ((ModuleCat.derivedExtensionOfScalars σ).map
      (DerivedCategory.Q.map (sourceMap M₁ h))) ≫ b f =
      b e ≫ H.map (DerivedCategory.Q.map (targetMap σ a M₁ N₁ h)) := by
    simpa only [Functor.map_comp] using congrArg H.map
      (comparison_naturality σ (map σ a M₁ N₁ e) (map σ a M₁ N₁ f)
        (sourceMap M₁ h) (targetMap σ a M₁ N₁ h) (map_naturality σ a M₁ N₁ h))
  exact ⟨f, H.map ((ModuleCat.derivedExtensionOfScalars σ).map
    (DerivedCategory.Q.map (sourceMap M₁ h))) x', pairCardinal_le σ a M₁ N₁ f,
    (ConcreteCategory.congr_hom ht x').trans hh'⟩

/-- The disjoint union over all degrees of initial kernel and target classes satisfies
the single bound used for the subsequent simultaneous merging step. -/
theorem initial_kernel_target_cardinal_le
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) :
    Cardinal.lift.{u + 1, u}
      (Cardinal.mk (Σ i : ℤ, (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i) : ModuleCat S)) +
        Cardinal.mk (Σ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
          (DerivedCategory.Q.obj (N₁ : Cpx S)))) ≤
      max (mapCardinal σ) (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))) := by
  let κ : Cardinal.{u} := max (Cardinal.mk R) (max (Cardinal.mk S)
    (max Cardinal.aleph0
      (Cardinal.mk (Σ i : ℤ, (M₁ : Cpx R).X i) +
        Cardinal.mk (Σ i : ℤ, (N₁ : Cpx S).X i))))
  have hR : Cardinal.mk R ≤ κ := le_max_left _ _
  have hS : Cardinal.mk S ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hω : Cardinal.aleph0 ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpair : Cardinal.mk (Σ i : ℤ, (M₁ : Cpx R).X i) +
      Cardinal.mk (Σ i : ℤ, (N₁ : Cpx S).X i) ≤ κ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM (i : ℤ) : Cardinal.mk ((M₁ : Cpx R).X i) ≤ κ :=
    (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun i : ℤ ↦ ((M₁ : Cpx R).X i : Type u)) i).injective).trans
        (self_le_add_right _ _ |>.trans hpair)
  have hN (i : ℤ) : Cardinal.mk ((N₁ : Cpx S).X i) ≤ κ :=
    (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun i : ℤ ↦ ((N₁ : Cpx S).X i : Type u)) i).injective).trans
        (self_le_add_left _ _ |>.trans hpair)
  have hsrc := derived_source_homology_sections_cardinal_le σ (M₁ : Cpx R) κ hω hR hS hM
  have hker : Cardinal.mk (Σ i : ℤ,
      (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i) : ModuleCat S)) ≤ κ := by
    apply sigma_cardinal_le κ hω
    intro i
    apply (Cardinal.mk_le_of_injective ((ModuleCat.mono_iff_injective
      (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow).mp inferInstance)).trans
    exact (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun j : ℤ ↦ ((DerivedCategory.homologyFunctor (ModuleCat S) j).obj
        ((ModuleCat.derivedExtensionOfScalars σ).obj
          (DerivedCategory.Q.obj (M₁ : Cpx R))) : Type u)) i).injective).trans hsrc
  have htgt := derived_target_homology_sections_cardinal_le (N₁ : Cpx S) κ hω hN
  have hsum : Cardinal.mk (Σ i : ℤ,
      (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i) : ModuleCat S)) +
      Cardinal.mk (Σ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
        (DerivedCategory.Q.obj (N₁ : Cpx S))) ≤ κ := by
    simpa only [Cardinal.add_eq_self hω] using add_le_add hker htgt
  apply (Cardinal.lift_le.mpr hsum).trans
  dsimp only [κ]
  rw [Cardinal.lift_max, Cardinal.lift_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  apply max_le ((sourceCardinal_le_mapCardinal σ).trans (le_max_left _ _))
  apply max_le ((targetCardinal_le_mapCardinal σ).trans (le_max_left _ _))
  apply max_le ((aleph0_le_mapCardinal σ).trans (le_max_left _ _))
  simpa only [pairCardinal, CochainComplex.totalCardinal, Cardinal.mk_uLift,
    Cardinal.lift_id, Cardinal.lift_add] using
      (le_max_right (mapCardinal σ)
        (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))))

/-!
## Simultaneous sums of finite witnesses

The index type need not be finite. All sums are formed inside the specified ambient
complexes, so the inclusions and their commutative squares are literal maps.
-/
namespace Merge

section SumTerms

variable {A : Type u} [Ring A] (K : Cpx A) {I : Type u}
    (P : I → ∀ i, Submodule A (K.X i))

/-- The degreewise sum of a family of literal submodules. -/
def terms (i : ℤ) : Submodule A (K.X i) :=
  Submodule.span A (⋃ t, (P t i : Set (K.X i)))

theorem le_terms (t : I) (i : ℤ) : P t i ≤ terms K P i := by
  intro x hx
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, hx⟩)

/-- Sums of differential-stable families remain differential-stable. -/
theorem terms_d
    (hd : ∀ t i j x, x ∈ P t i → (K.d i j).hom x ∈ P t j)
    (i j : ℤ) (x : K.X i) (hx : x ∈ terms K P i) :
    (K.d i j).hom x ∈ terms K P j := by
  apply (show terms K P i ≤ (terms K P j).comap (K.d i j).hom from ?_) hx
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hy
  exact le_terms K P t j (hd t i j y ht)

/-- An indexed sum preserves an infinite bound controlling both the indices and the summands. -/
theorem terms_cardinal_le (κ : Cardinal.{u}) (hω : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk A ≤ κ) (hI : Cardinal.mk I ≤ κ)
    (hP : ∀ t i, Cardinal.mk (P t i) ≤ κ) (i : ℤ) :
    Cardinal.mk (terms K P i) ≤ κ := by
  apply span_cardinal_le _ κ hω hA
  apply (Cardinal.mk_iUnion_le (fun t ↦ (P t i : Set (K.X i)))).trans
  simpa only [SetLike.coe_sort_coe, Cardinal.mul_eq_self hω] using
    mul_le_mul' hI (ciSup_le' (fun t ↦ hP t i))

end SumTerms

variable {I : Type u} (e : I → Seeds M N)

/-- The source sum is taken in the ambient source, across the entire witness family. -/
def source : Cpx R :=
  subcomplex M (terms M (fun t ↦ sourceTerms M₁ (e t)))
    (terms_d M _ (fun _ i j _ hx ↦ differentialSpan_d M _ i j hx))

/-- The target sum uses the same witness family in the ambient target. -/
def target : Cpx S :=
  subcomplex N (terms N (fun t ↦ targetTerms σ a M₁ N₁ (e t)))
    (terms_d N _ (fun _ i j _ hx ↦ differentialSpan_d N _ i j hx))

/-- Literal inclusion of the summed source. -/
def sourceι : source M₁ e ⟶ M := inclusion M _ _

/-- Literal inclusion of the summed target. -/
def targetι : target σ a M₁ N₁ e ⟶ N := inclusion N _ _

instance sourceι_mono : Mono (sourceι M₁ e) :=
  inferInstanceAs (Mono (inclusion M _ _))

instance targetι_mono : Mono (targetι σ a M₁ N₁ e) :=
  inferInstanceAs (Mono (inclusion N _ _))

/-- Each finite source witness maps into the common sum by ambient inclusion. -/
def sourceIn (t : I) : FiniteSeed.source M₁ (e t) ⟶ source M₁ e :=
  transition M _ _ _ _ (le_terms M (fun j ↦ sourceTerms M₁ (e j)) t)

/-- Each finite target witness maps into the common sum by ambient inclusion. -/
def targetIn (t : I) : FiniteSeed.target σ a M₁ N₁ (e t) ⟶ target σ a M₁ N₁ e :=
  transition N _ _ _ _ (le_terms N (fun j ↦ targetTerms σ a M₁ N₁ (e j)) t)

@[reassoc (attr := simp)]
theorem sourceIn_ι (t : I) : sourceIn M₁ e t ≫ sourceι M₁ e = FiniteSeed.sourceι M₁ (e t) := rfl

@[reassoc (attr := simp)]
theorem targetIn_ι (t : I) :
    targetIn σ a M₁ N₁ e t ≫ targetι σ a M₁ N₁ e = FiniteSeed.targetι σ a M₁ N₁ (e t) := rfl

/-- The initial source maps to the common sum via any specified member. -/
def initialSource (t : I) : (M₁ : Cpx R) ⟶ source M₁ e :=
  FiniteSeed.initialSource M₁ (e t) ≫ sourceIn M₁ e t

/-- The initial target maps to the common sum via any specified member. -/
def initialTarget (t : I) : (N₁ : Cpx S) ⟶ target σ a M₁ N₁ e :=
  FiniteSeed.initialTarget σ a M₁ N₁ (e t) ≫ targetIn σ a M₁ N₁ e t

@[reassoc (attr := simp)]
theorem initialSource_ι (t : I) : initialSource M₁ e t ≫ sourceι M₁ e = M₁.arrow := by
  simp [initialSource]

@[reassoc (attr := simp)]
theorem initialTarget_ι (t : I) : initialTarget σ a M₁ N₁ e t ≫ targetι σ a M₁ N₁ e = N₁.arrow := by
  simp [initialTarget]

/-- These maps are independent of which witness is used to express the initial inclusion. -/
theorem initialSource_eq (t t' : I) : initialSource M₁ e t = initialSource M₁ e t' := by
  apply (cancel_mono (sourceι M₁ e)).mp
  simp

theorem initialTarget_eq (t t' : I) :
    initialTarget σ a M₁ N₁ e t = initialTarget σ a M₁ N₁ e t' := by
  apply (cancel_mono (targetι σ a M₁ N₁ e)).mp
  simp

/-- Compatibility with `a` is preserved by the simultaneous sum. -/
theorem map_mem (i : ℤ) (x : M.X i)
    (hx : x ∈ terms M (fun t ↦ sourceTerms M₁ (e t)) i) :
    (a.f i).hom x ∈ terms N (fun t ↦ targetTerms σ a M₁ N₁ (e t)) i := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hy
      exact le_terms N _ t i (FiniteSeed.map_mem σ a M₁ N₁ (e t) i y ht)
  | zero => simpa only [map_zero] using (terms N (fun t ↦ targetTerms σ a M₁ N₁ (e t)) i).zero_mem
  | add y z _ _ hy hz =>
      simpa only [map_add] using (terms N (fun t ↦ targetTerms σ a M₁ N₁ (e t)) i).add_mem hy hz
  | smul r y _ hy =>
      rw [map_smul]
      change (σ r) • (show N.X i from (a.f i).hom y) ∈
        terms N (fun t ↦ targetTerms σ a M₁ N₁ (e t)) i
      exact (terms N (fun t ↦ targetTerms σ a M₁ N₁ (e t)) i).smul_mem (σ r) hy

/-- The restriction of the original map to the common sums, given by the same formula. -/
def map : source M₁ e ⟶ (restrictionComplex σ).obj (target σ a M₁ N₁ e) where
  f i := ModuleCat.ofHom (X := terms M (fun t ↦ sourceTerms M₁ (e t)) i)
    (Y := ((ModuleCat.restrictScalars σ).obj
      (ModuleCat.of S (terms N (fun t ↦ targetTerms σ a M₁ N₁ (e t)) i)) : Type u))
    { toFun := fun x ↦ ⟨(a.f i).hom x, map_mem σ a M₁ N₁ e i x x.property⟩
      map_add' := fun x y ↦ Subtype.ext ((a.f i).hom.map_add x y)
      map_smul' := fun r x ↦ Subtype.ext ((a.f i).hom.map_smul r x) }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : M.X i ⟶ ((restrictionComplex σ).obj N).X j ↦
      f.hom (x : terms M (fun t ↦ sourceTerms M₁ (e t)) i).val) (a.comm i j)

@[reassoc (attr := simp)]
theorem map_targetι :
    map σ a M₁ N₁ e ≫ (restrictionComplex σ).map (targetι σ a M₁ N₁ e) = sourceι M₁ e ≫ a := by
  ext i x
  rfl

/-- The finite witness comparisons commute with the actual maps into the common sum. -/
theorem map_naturality (t : I) :
    sourceIn M₁ e t ≫ map σ a M₁ N₁ e =
      FiniteSeed.map σ a M₁ N₁ (e t) ≫ (restrictionComplex σ).map (targetIn σ a M₁ N₁ e t) := by
  ext i x
  rfl

/-- Package the common ambient sums in the unchanged public interface. -/
def enlargement
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a))
    (t : I) : Enlargement σ a M₁ N₁ h₁ where
  source := Subobject.mk (sourceι M₁ e)
  target := Subobject.mk (targetι σ a M₁ N₁ e)
  source_le := by
    simpa only [Subobject.mk_arrow] using
      Subobject.mk_le_mk_of_comm (initialSource M₁ e t) (initialSource_ι M₁ e t)
  target_le := by
    simpa only [Subobject.mk_arrow] using
      Subobject.mk_le_mk_of_comm (initialTarget σ a M₁ N₁ e t) (initialTarget_ι σ a M₁ N₁ e t)
  compatible := by
    rw [Subobject.mk_factors_iff]
    refine ⟨(Subobject.underlyingIso (sourceι M₁ e)).hom ≫ map σ a M₁ N₁ e ≫
      (restrictionComplex σ).map (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv, ?_⟩
    change ((Subobject.underlyingIso (sourceι M₁ e)).hom ≫ map σ a M₁ N₁ e ≫
      (restrictionComplex σ).map (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv) ≫
        (restrictionComplex σ).map (Subobject.mk (targetι σ a M₁ N₁ e)).arrow =
          (Subobject.mk (sourceι M₁ e)).arrow ≫ a
    simp only [Category.assoc, ← Functor.map_comp, Subobject.underlyingIso_arrow, map_targetι]
    rw [← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

/-- The chosen index only expresses the initial inclusion; the subobjects are the same sum. -/
theorem initialSource_to_enlargement
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) (t : I) :
    Subobject.ofLE M₁ (enlargement σ a M₁ N₁ e h₁ t).source
        (enlargement σ a M₁ N₁ e h₁ t).source_le =
      initialSource M₁ e t ≫ (Subobject.underlyingIso (sourceι M₁ e)).inv := by
  apply (cancel_mono (enlargement σ a M₁ N₁ e h₁ t).source.arrow).mp
  change _ = (initialSource M₁ e t ≫ (Subobject.underlyingIso (sourceι M₁ e)).inv) ≫
    (Subobject.mk (sourceι M₁ e)).arrow
  rw [Subobject.ofLE_arrow, Category.assoc, Subobject.underlyingIso_arrow, initialSource_ι]

theorem initialTarget_to_enlargement
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) (t : I) :
    Subobject.ofLE N₁ (enlargement σ a M₁ N₁ e h₁ t).target
        (enlargement σ a M₁ N₁ e h₁ t).target_le =
      initialTarget σ a M₁ N₁ e t ≫ (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv := by
  apply (cancel_mono (enlargement σ a M₁ N₁ e h₁ t).target.arrow).mp
  change _ = (initialTarget σ a M₁ N₁ e t ≫ (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv) ≫
    (Subobject.mk (targetι σ a M₁ N₁ e)).arrow
  rw [Subobject.ofLE_arrow, Category.assoc, Subobject.underlyingIso_arrow, initialTarget_ι]

/-- The packaged restriction is the literal restriction under the canonical subobject isos. -/
theorem map_to_enlargement
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) (t : I) :
    (Subobject.underlyingIso (sourceι M₁ e)).inv ≫
        restrict σ (enlargement σ a M₁ N₁ e h₁ t).source
          (enlargement σ a M₁ N₁ e h₁ t).target a (enlargement σ a M₁ N₁ e h₁ t).compatible =
      map σ a M₁ N₁ e ≫ (restrictionComplex σ).map (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv := by
  apply (cancel_mono ((restrictionComplex σ).map
    (enlargement σ a M₁ N₁ e h₁ t).target.arrow)).mp
  simp only [Category.assoc, restrict_arrow]
  change (Subobject.underlyingIso (sourceι M₁ e)).inv ≫
      (Subobject.mk (sourceι M₁ e)).arrow ≫ a =
    map σ a M₁ N₁ e ≫ (restrictionComplex σ).map (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv ≫
      (restrictionComplex σ).map (Subobject.mk (targetι σ a M₁ N₁ e)).arrow
  rw [← Category.assoc, Subobject.underlyingIso_arrow, ← Functor.map_comp,
    Subobject.underlyingIso_arrow, map_targetι]

/-- Elementwise coverage of module maps is precisely inclusion of their image subobjects. -/
theorem image_le_of_pointwise {U V W : ModuleCat.{u} S} (f : U ⟶ W) (g : V ⟶ W)
    (h : ∀ y : U, ∃ x : V, g x = f y) : imageSubobject f ≤ imageSubobject g := by
  have hr {T : ModuleCat.{u} S} (b : T ⟶ W) :
      (ModuleCat.subobjectModule W) (imageSubobject b) = LinearMap.range b.hom := by
    change LinearMap.range (imageSubobject b).arrow.hom = LinearMap.range b.hom
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (factorThruImageSubobject b)).mp inferInstance w
      exact ⟨x, (ConcreteCategory.congr_hom (imageSubobject_arrow_comp b) x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨factorThruImageSubobject b x, ConcreteCategory.congr_hom (imageSubobject_arrow_comp b) x⟩
  apply (ModuleCat.subobjectModule W).le_iff_le.mp
  rw [hr, hr]
  rintro z ⟨y, rfl⟩
  exact h y

/-- Literal kernel vanishing and target coverage transport to the public enlargement. -/
theorem controls_of_pointwise
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) (t : I)
    (hK : ∀ i (x : (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i) : ModuleCat S)),
      ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
        ((ModuleCat.derivedExtensionOfScalars σ).map (DerivedCategory.Q.map (initialSource M₁ e t))))
          ((kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow x) = 0)
    (hI : ∀ i (y : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
        (DerivedCategory.Q.obj (N₁ : Cpx S))),
      ∃ x : (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
          ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj (source M₁ e))),
        ((DerivedCategory.homologyFunctor (ModuleCat S) i).map (comparison σ (map σ a M₁ N₁ e))) x =
          ((DerivedCategory.homologyFunctor (ModuleCat S) i).map
            (DerivedCategory.Q.map (initialTarget σ a M₁ N₁ e t))) y)
    (hcard : CardinalBound (mapCardinal σ) (enlargement σ a M₁ N₁ e h₁ t)) :
    Controls (mapCardinal σ) (enlargement σ a M₁ N₁ e h₁ t) := by
  let E := enlargement σ a M₁ N₁ e h₁ t
  refine ⟨?_, ?_, hcard⟩
  · intro i
    dsimp only [CategoryTheory.ModuleCat.DerivedExtension.sourceMap]
    rw [initialSource_to_enlargement]
    simp only [Functor.map_comp]
    have hz : (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow ≫
        (DerivedCategory.homologyFunctor (ModuleCat S) i).map
          ((ModuleCat.derivedExtensionOfScalars σ).map
            (DerivedCategory.Q.map (initialSource M₁ e t))) = 0 := by
      ext x
      exact hK i x
    rw [← Category.assoc, hz, zero_comp]
  · intro i
    let H := DerivedCategory.homologyFunctor (ModuleCat S) i
    apply image_le_of_pointwise
    intro y
    obtain ⟨x, hx⟩ := hI i y
    refine ⟨H.map ((ModuleCat.derivedExtensionOfScalars σ).map
      (DerivedCategory.Q.map (Subobject.underlyingIso (sourceι M₁ e)).inv)) x, ?_⟩
    have hc := congrArg H.map (comparison_naturality σ (map σ a M₁ N₁ e)
      (restrict σ E.source E.target a E.compatible)
      (Subobject.underlyingIso (sourceι M₁ e)).inv
      (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv
      (map_to_enlargement σ a M₁ N₁ e h₁ t))
    simp only [Functor.map_comp] at hc
    change (H.map ((ModuleCat.derivedExtensionOfScalars σ).map
      (DerivedCategory.Q.map (Subobject.underlyingIso (sourceι M₁ e)).inv)) ≫
        H.map (comparison σ (restrict σ E.source E.target a E.compatible))) x = _
    rw [hc]
    change H.map (DerivedCategory.Q.map (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv)
      (H.map (comparison σ (map σ a M₁ N₁ e)) x) = _
    rw [hx, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    change H.map (DerivedCategory.Q.map
      (initialTarget σ a M₁ N₁ e t ≫ (Subobject.underlyingIso (targetι σ a M₁ N₁ e)).inv)) y = _
    rw [← initialTarget_to_enlargement]
    rfl

/-- Bound the common sum by the same cardinal as the initial pair, provided the entire
index type satisfies that bound. -/
theorem enlargement_cardinalBound
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) (t : I)
    (hI : Cardinal.lift.{u + 1, u} (Cardinal.mk I) ≤
      max (mapCardinal σ) (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S)))) :
    CardinalBound (mapCardinal σ) (enlargement σ a M₁ N₁ e h₁ t) := by
  let κ : Cardinal.{u} := max (Cardinal.mk R) (max (Cardinal.mk S)
    (max Cardinal.aleph0
      (Cardinal.mk (Σ i : ℤ, (M₁ : Cpx R).X i) +
        Cardinal.mk (Σ i : ℤ, (N₁ : Cpx S).X i))))
  have hκ : Cardinal.lift.{u + 1, u} κ = max (mapCardinal σ)
      (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S))) := by
    simp [κ, mapCardinal, pairCardinal, CochainComplex.totalCardinal,
      Cardinal.lift_max, Cardinal.lift_add, max_assoc]
  have hidx : Cardinal.mk I ≤ κ := Cardinal.lift_le.mp (hI.trans_eq hκ.symm)
  have hR : Cardinal.mk R ≤ κ := le_max_left _ _
  have hS : Cardinal.mk S ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hω : Cardinal.aleph0 ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpair : Cardinal.mk (Σ i : ℤ, (M₁ : Cpx R).X i) +
      Cardinal.mk (Σ i : ℤ, (N₁ : Cpx S).X i) ≤ κ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM (i : ℤ) : Cardinal.mk ((M₁ : Cpx R).X i) ≤ κ :=
    (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun i : ℤ ↦ (M₁ : Cpx R).X i) i).injective).trans
        (self_le_add_right _ _ |>.trans hpair)
  have hN (i : ℤ) : Cardinal.mk ((N₁ : Cpx S).X i) ≤ κ :=
    (Cardinal.mk_le_of_injective (Function.Embedding.sigmaMk
      (β := fun i : ℤ ↦ (N₁ : Cpx S).X i) i).injective).trans
        (self_le_add_left _ _ |>.trans hpair)
  have hsrc : Cardinal.mk (Σ i : ℤ, (source M₁ e).X i) ≤ κ :=
    sigma_cardinal_le κ hω (terms_cardinal_le M _ κ hω hR hidx
      (fun j ↦ sourceTerms_cardinal_le M₁ (e j) κ hω hR hM))
  have htgt : Cardinal.mk (Σ i : ℤ, (target σ a M₁ N₁ e).X i) ≤ κ :=
    sigma_cardinal_le κ hω (terms_cardinal_le N _ κ hω hS hidx
      (fun j ↦ targetTerms_cardinal_le σ a M₁ N₁ (e j) κ hω hR hS hM hN))
  have hsum : Cardinal.mk (Σ i : ℤ, (source M₁ e).X i) +
      Cardinal.mk (Σ i : ℤ, (target σ a M₁ N₁ e).X i) ≤ κ := by
    simpa only [Cardinal.add_eq_self hω] using add_le_add hsrc htgt
  change pairCardinal (M := (Subobject.mk (sourceι M₁ e) : Cpx R))
      (N := (Subobject.mk (targetι σ a M₁ N₁ e) : Cpx S)) ≤ _
  unfold pairCardinal
  rw [totalCardinal_eq_of_iso (Subobject.underlyingIso (sourceι M₁ e)),
    totalCardinal_eq_of_iso (Subobject.underlyingIso (targetι σ a M₁ N₁ e))]
  apply le_trans _ hκ.le
  simpa only [CochainComplex.totalCardinal, Cardinal.mk_uLift,
    Cardinal.lift_id, ← Cardinal.lift_add] using Cardinal.lift_le.mpr hsum

end Merge

end FiniteSeed

/-- The approximation property at a specified cardinal bound. -/
@[stacks 0GYI "cardinally bounded derived base-change approximation at a bound"]
def ApproximationAt (σ : R →+* S) (κ : Cardinal.{u + 1}) : Prop :=
  ∀ {M : Cpx R} {N : Cpx S}
      (a : M ⟶ (restrictionComplex σ).obj N)
      [IsIso (comparison σ a)]
      (M₁ : Subobject M) (N₁ : Subobject N)
      (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors
        (M₁.arrow ≫ a)),
      ∃ E : Enlargement σ a M₁ N₁ h₁, Controls κ E

/-- The source-facing cardinal approximation property for a derived base-change map. -/
@[stacks 0GYI "cardinally bounded derived base-change approximation"]
def Approximation (σ : R →+* S) : Prop :=
  ∃ κ : Cardinal.{u + 1}, ApproximationAt σ κ

/-- Canonical-bound companion for the cardinal approximation theorem. -/
@[stacks 0GYI "derived base-change approximation at the canonical bound"]
theorem approximation_at (σ : R →+* S) : ApproximationAt σ (mapCardinal σ) := by
  classical
  intro M N a _ M₁ N₁ h₁
  let K := Σ i : ℤ, (kernelSubobject (homologyMap σ M₁ N₁ a h₁ i) : ModuleCat S)
  let T := Σ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat S) i).obj
    (DerivedCategory.Q.obj (N₁ : Cpx S))
  have hk (z : K) := FiniteSeed.kernel_finite_witness σ a M₁ N₁ h₁ z.1 z.2
  choose ek hek using hk
  have ht (z : T) := FiniteSeed.target_finite_witness σ a M₁ N₁ z.1 z.2
  choose et xt hct het using ht
  let e : K ⊕ T → FiniteSeed.Seeds M N := Sum.elim ek et
  let t₀ : K ⊕ T := Sum.inr ⟨0, 0⟩
  refine ⟨FiniteSeed.Merge.enlargement σ a M₁ N₁ e h₁ t₀, ?_⟩
  apply FiniteSeed.Merge.controls_of_pointwise
  · intro i x
    let t : K ⊕ T := Sum.inl ⟨i, x⟩
    let F := DerivedCategory.Q ⋙ ModuleCat.derivedExtensionOfScalars σ ⋙
      DerivedCategory.homologyFunctor (ModuleCat S) i
    have hz := (hek ⟨i, x⟩).2
    change F.map (FiniteSeed.initialSource M₁ (e t))
      ((kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow x) = 0 at hz
    rw [FiniteSeed.Merge.initialSource_eq M₁ e t₀ t]
    change F.map (FiniteSeed.initialSource M₁ (e t) ≫ FiniteSeed.Merge.sourceIn M₁ e t)
      ((kernelSubobject (homologyMap σ M₁ N₁ a h₁ i)).arrow x) = 0
    rw [Functor.map_comp, ModuleCat.comp_apply, hz, map_zero]
  · intro i y
    let t : K ⊕ T := Sum.inr ⟨i, y⟩
    let H := DerivedCategory.homologyFunctor (ModuleCat S) i
    let F := DerivedCategory.Q ⋙ ModuleCat.derivedExtensionOfScalars σ ⋙ H
    refine ⟨F.map (FiniteSeed.Merge.sourceIn M₁ e t) (xt ⟨i, y⟩), ?_⟩
    have hc := congrArg H.map
      (comparison_naturality σ (FiniteSeed.map σ a M₁ N₁ (e t))
        (FiniteSeed.Merge.map σ a M₁ N₁ e)
        (FiniteSeed.Merge.sourceIn M₁ e t) (FiniteSeed.Merge.targetIn σ a M₁ N₁ e t)
        (FiniteSeed.Merge.map_naturality σ a M₁ N₁ e t))
    simp only [Functor.map_comp] at hc
    change (H.map ((ModuleCat.derivedExtensionOfScalars σ).map
      (DerivedCategory.Q.map (FiniteSeed.Merge.sourceIn M₁ e t))) ≫
      H.map (comparison σ (FiniteSeed.Merge.map σ a M₁ N₁ e))) (xt ⟨i, y⟩) = _
    rw [hc]
    change H.map (DerivedCategory.Q.map (FiniteSeed.Merge.targetIn σ a M₁ N₁ e t))
      (H.map (comparison σ (FiniteSeed.map σ a M₁ N₁ (e t))) (xt ⟨i, y⟩)) = _
    have hy := het ⟨i, y⟩
    change H.map (comparison σ (FiniteSeed.map σ a M₁ N₁ (e t))) (xt ⟨i, y⟩) =
      H.map (DerivedCategory.Q.map (FiniteSeed.initialTarget σ a M₁ N₁ (e t))) y at hy
    rw [hy, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rw [FiniteSeed.Merge.initialTarget_eq σ a M₁ N₁ e t₀ t]
    rfl
  · apply FiniteSeed.Merge.enlargement_cardinalBound
    simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
      FiniteSeed.initial_kernel_target_cardinal_le σ a M₁ N₁ h₁

/-- Lemma 15.103.5 (0GYI): every commutative-ring map has a cardinally bounded derived
base-change approximation. -/
@[stacks 0GYI "derived base-change approximation theorem"]
theorem approximation (σ : R →+* S) : Approximation σ :=
  ⟨mapCardinal σ, approximation_at σ⟩

end ModuleCat.DerivedExtension

end CategoryTheory
