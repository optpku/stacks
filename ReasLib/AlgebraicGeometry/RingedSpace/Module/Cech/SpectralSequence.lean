module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.SpectralSequence.Functoriality
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Construction
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration.InitialPages.Second
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialRescale.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech-to-cohomology spectral sequences for modules

The original pointwise system is retained. Its natural-bidegree comparisons alone do not impose
first-quadrant support. `SpectralSequenceSystem.IsCech` refines it by fixing the filtered complex
to the actual zero-extended Čech–injective total. First-quadrant support then follows from this
anchor and association, rather than being an additional unsupported field. The strict coefficient
family below applies the explicit spectral-sequence functor to the functorial Čech totals. Its E2
and abutment comparisons are induced by cochain homology and the specified sections augmentation.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} (U : Opens X.carrier)
variable {ι : Type u} (cover : ι → Over U)
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [hExt : HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
variable [HasInjectiveResolutions X.Modules]

/-- The original pointwise Cech-to-cohomology system, with page-two and abutment
identifications in natural degrees. Use `IsCech` to require the actual Čech filtered total and
hence support in the first quadrant. -/
@[stacks 01ES "module Cech-to-cohomology spectral sequence system"]
structure SpectralSequenceSystem (F : X.Modules) where
  /-- The filtered complex whose spectral sequence is used. -/
  filteredComplex : FilteredComplex (ModuleCat (sectionsRingOnOpen X U))
  /-- The associated cohomological spectral sequence. -/
  spectralSequence :
    CohomologicalSpectralSequence (ModuleCat (sectionsRingOnOpen X U)) 0
  /-- The spectral sequence is associated to the stored filtered complex. -/
  associated : FilteredComplex.IsAssociated filteredComplex spectralSequence
  /-- The second page is Cech cohomology of the module-valued cohomology presheaves. -/
  pageTwoIso (p q : ℕ) :
    (spectralSequence.page 2).X (Int.ofNat p, Int.ofNat q) ≅
      presheafCohomology U cover
        (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F) p
  /-- The filtered-complex cohomology is ordinary module cohomology on `U`. -/
  abutmentIso (n : ℕ) :
    filteredComplex.underlying.homology (Int.ofNat n) ≅
      moduleCohomologyAtOpen U F n
  /-- The spectral sequence is bounded. -/
  bounded : spectralSequence.IsBounded
  /-- The induced cohomology filtration is finite. -/
  filtrationFinite : FilteredComplex.Cohomology.Filtration.IsFinite filteredComplex
  /-- The spectral sequence converges to the filtered-complex cohomology. -/
  converges : FilteredComplex.Cohomology.Convergence.Converges
    filteredComplex spectralSequence

/-- A pointwise system uses the Čech construction when its filtered complex is the actual
Čech-degree-filtered total of the injective resolution used in `Comparison`. The equality fixes
both the underlying complex and the filtration; it cannot be satisfied by attaching an unrelated
negative-degree summand to a system with the same natural-bidegree comparisons. -/
def SpectralSequenceSystem.IsCech {F : X.Modules} (S : SpectralSequenceSystem U cover F) : Prop :=
  S.filteredComplex = cechFilteredComplex U cover F

omit hExt in
/-- First-quadrant support is a consequence of the actual Čech filtered total and association.
It holds on every page and at all integer bidegrees. -/
theorem SpectralSequenceSystem.IsCech.firstQuadrant {F : X.Modules}
    {S : SpectralSequenceSystem U cover F} (hS : S.IsCech U cover)
    (r : ℕ) (p q : ℤ) (h : p < 0 ∨ q < 0) :
    IsZero ((S.spectralSequence.page r).X (p, q)) := by
  apply cechFilteredComplex_firstQuadrant U cover F S.spectralSequence _ r p q h
  rw [← hS]
  exact S.associated

/-! The source-facing family uses the explicit representative-quotient construction. -/

omit hExt

section CoefficientSupport

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [HasInjectiveResolutions X.Modules]

/-- The actual spectral-sequence functor of the strict Čech–injective totals. -/
abbrev coefficientSpectralSequenceFunctor :
    X.Modules ⥤ CohomologicalSpectralSequence (ModuleCat (sectionsRingOnOpen X U)) 0 :=
  coefficientFilteredFunctor U cover ⋙ FilteredComplex.ExplicitSpectralSequence.functorFromZero

/-- Concrete association, including all successor representative compatibilities. -/
def coefficientSpectralSequenceAssociation (F : X.Modules) :
    FilteredComplex.Association ((coefficientFilteredFunctor U cover).obj F)
      ((coefficientSpectralSequenceFunctor U cover).obj F) :=
  FilteredComplex.ExplicitSpectralSequence.associationFromZero _

/-- The spectral-sequence map is induced by the specified filtered coefficient map. -/
def coefficientSpectralSequenceAssociationMap {F G : X.Modules} (f : F ⟶ G) :
    FilteredComplex.Association.Hom (coefficientSpectralSequenceAssociation U cover F)
      (coefficientSpectralSequenceAssociation U cover G)
      ((coefficientFilteredFunctor U cover).map f) :=
  FilteredComplex.ExplicitSpectralSequence.associationMapFromZero _

/-- The map exposed by the coefficient family is exactly the hom component of the
canonical association morphism.  Keeping this as a named computation rule makes the
connection between the strict filtered functor and the all-page spectral-sequence
functor explicit to downstream users. -/
@[simp]
theorem coefficientSpectralSequenceFunctor_map_eq_associationMap_hom
    {F G : X.Modules} (f : F ⟶ G) :
    (coefficientSpectralSequenceFunctor U cover).map f =
      (coefficientSpectralSequenceAssociationMap U cover f).hom := rfl

/-- First-quadrant support for the actual family, in all integer bidegrees and on all pages. -/
theorem coefficientSpectralSequence_firstQuadrant (F : X.Modules)
    (r : ℕ) (p q : ℤ) (h : p < 0 ∨ q < 0) :
    IsZero ((((coefficientSpectralSequenceFunctor U cover).obj F).page r).X (p, q)) :=
  coefficientFilteredFunctor_firstQuadrant U cover F _
    ⟨coefficientSpectralSequenceAssociation U cover F⟩ r p q h

/-- Boundedness follows from finite antidiagonal support, without a finite-cover hypothesis. -/
theorem coefficientSpectralSequence_bounded (F : X.Modules) :
    ((coefficientSpectralSequenceFunctor U cover).obj F).IsBounded :=
  FilteredComplex.HasFiniteFiltrations.Convergence.isBounded_of_associated
    (coefficientFilteredFunctor_hasFiniteFiltrations U cover F)
    ⟨coefficientSpectralSequenceAssociation U cover F⟩

/-- The filtration on the abutment is finite in every integer degree. -/
theorem coefficientSpectralSequence_filtrationFinite (F : X.Modules) :
    FilteredComplex.Cohomology.Filtration.IsFinite
      ((coefficientFilteredFunctor U cover).obj F) :=
  FilteredComplex.HasFiniteFiltrations.Cohomology.isFinite
    (coefficientFilteredFunctor_hasFiniteFiltrations U cover F)

/-- Convergence of the actual coefficient family to its filtered-total cohomology. -/
theorem coefficientSpectralSequence_converges (F : X.Modules) :
    FilteredComplex.Cohomology.Convergence.Converges
      ((coefficientFilteredFunctor U cover).obj F)
      ((coefficientSpectralSequenceFunctor U cover).obj F) :=
  FilteredComplex.HasFiniteFiltrations.Convergence.converges
    (coefficientFilteredFunctor_hasFiniteFiltrations U cover F)
    ⟨coefficientSpectralSequenceAssociation U cover F⟩

end CoefficientSupport

/-- The presheaf complex obtained from the specified strict injective resolution. -/
abbrev coefficientPresheafResolution (F : X.Modules) :=
  ((SheafOfModules.forget X.ringCatSheaf).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (coefficientResolution F).cocomplex

/-- Degree-`p` Čech cochains as a functor on presheaf modules. -/
abbrev presheafCochains (p : ℕ) :=
  Presheaf.complex U cover ⋙
    HomologicalComplex.eval (ModuleCat (sectionsRingOnOpen X U)) (ComplexShape.up ℕ) p

/-- Products and restriction of scalars in module categories are exact. This is the precise
homology-preservation obligation for the canonical Čech cochain comparison. -/
theorem presheafCochains_preservesHomology (p : ℕ) :
    (presheafCochains U cover p).PreservesHomology := by
  let h := SheafOfModules.RingedSite.cechComplex_exact X.ringCatSheaf U cover
  letI : PreservesFiniteLimits (Presheaf.complex U cover) := h.1
  letI : PreservesFiniteColimits (Presheaf.complex U cover) := h.2
  infer_instance

/-- A fixed nonnegative Čech degree of the integer bicomplex is the extension of the
corresponding native presheaf-cochain complex. The maps are the extension identifications. -/
def coefficientColumnXIso (F : X.Modules) (p : ℕ) (n : ℤ) :
    ((((integerCechBicomplexFunctor U cover).obj
      (coefficientResolutionFunctor.obj F)).flip.X (p : ℤ)).X n) ≅
      ((((presheafCochains U cover p).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (coefficientPresheafResolution F)).extend ComplexShape.embeddingUpNat).X n :=
  match n with
  | .ofNat k => coefficientBicomplexXIso U cover F k p ≪≫
      ((((presheafCochains U cover p).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (coefficientPresheafResolution F)).extendXIso ComplexShape.embeddingUpNat (i := k) rfl).symm
  | .negSucc k => IsZero.iso
      (coefficientBicomplex_isZero U cover F _ _ (Or.inl (by omega)))
      (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat _
        (by intro m hm; change (m : ℤ) = Int.negSucc k at hm; omega))

/-- The extension identifications respect the resolution differential. -/
theorem coefficientColumnXIso_comm (F : X.Modules) (p : ℕ) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    (coefficientColumnXIso U cover F p i).hom ≫
        ((((presheafCochains U cover p).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (coefficientPresheafResolution F)).extend ComplexShape.embeddingUpNat).d i j =
      (((integerCechBicomplexFunctor U cover).obj
        (coefficientResolutionFunctor.obj F)).flip.X (p : ℤ)).d i j ≫
        (coefficientColumnXIso U cover F p j).hom := sorry

/-- The specified fixed-column comparison as a cochain-complex isomorphism. -/
def coefficientColumnIso (F : X.Modules) (p : ℕ) :
    (((integerCechBicomplexFunctor U cover).obj
      (coefficientResolutionFunctor.obj F)).flip.X (p : ℤ)) ≅
      (((presheafCochains U cover p).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (coefficientPresheafResolution F)).extend ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (coefficientColumnXIso U cover F p)
    (coefficientColumnXIso_comm U cover F p)

/-- The unsigned E1 comparison in nonnegative Čech degree. It uses the canonical
homology comparison for cochains and the specified resolution's derived-functor comparison. -/
def coefficientRowEntryIso (F : X.Modules) (p q : ℕ) :
    (((integerCechBicomplexFunctor U cover).obj
      (coefficientResolutionFunctor.obj F)).flip.X (p : ℤ)).homology (q : ℤ) ≅
      ((Presheaf.complex U cover).obj
        (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F)).X p := by
  letI := presheafCochains_preservesHomology U cover p
  exact HomologicalComplex.homologyMapIso (coefficientColumnIso U cover F p) (q : ℤ) ≪≫
    (((presheafCochains U cover p).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (coefficientPresheafResolution F)).extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫
    ((coefficientPresheafResolution F).sc q).mapHomologyIso (presheafCochains U cover p) ≪≫
    (presheafCochains U cover p).mapIso
      ((coefficientResolution F).isoRightDerivedObj
        (SheafOfModules.forget X.ringCatSheaf) q).symm

/-- The unsigned row comparison also fixes negative Čech degrees by their zero objects. -/
def coefficientRowXIso (F : X.Modules) (q : ℕ) (p : ℤ) :
    (HomologicalComplex₂.First.PageOne.complex
      ((integerCechBicomplexFunctor U cover).obj
        (coefficientResolutionFunctor.obj F)).flip (q : ℤ)).X p ≅
      (((Presheaf.complex U cover).obj
        (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F)).extend
          ComplexShape.embeddingUpNat).X p :=
  match p with
  | .ofNat k => coefficientRowEntryIso U cover F k q ≪≫
      (((Presheaf.complex U cover).obj
        (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F)).extendXIso
          ComplexShape.embeddingUpNat (i := k) rfl).symm
  | .negSucc k => IsZero.iso
      (((((integerCechBicomplexFunctor U cover).obj
        (coefficientResolutionFunctor.obj F)).flip.X (Int.negSucc k)).exactAt_iff_isZero_homology
          (q : ℤ)).mp (HomologicalComplex.ExactAt.of_isZero
            (coefficientBicomplex_isZero U cover F _ _ (Or.inr (by omega)))))
      (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat _
        (by intro m hm; change (m : ℤ) = Int.negSucc k at hm; omega))

/-- The canonical cochain-homology comparisons commute with the Čech differential. -/
theorem coefficientRowXIso_comm (F : X.Modules) (q : ℕ) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    (coefficientRowXIso U cover F q i).hom ≫
        (((Presheaf.complex U cover).obj
          (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F)).extend
            ComplexShape.embeddingUpNat).d i j =
      (HomologicalComplex₂.First.PageOne.complex
        ((integerCechBicomplexFunctor U cover).obj
          (coefficientResolutionFunctor.obj F)).flip (q : ℤ)).d i j ≫
        (coefficientRowXIso U cover F q j).hom := sorry

/-- Remove the standard `(-1)^q` row differential, then apply the specified presheaf
homology comparison. This supplies actual E1 complex data, not an arbitrary E2 isomorphism. -/
def coefficientRowIso (F : X.Modules) (q : ℕ) :
    HomologicalComplex₂.Second.PageOne.complex
      ((integerCechBicomplexFunctor U cover).obj
        (coefficientResolutionFunctor.obj F)) (q : ℤ) ≅
      ((Presheaf.complex U cover).obj
        (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F)).extend
          ComplexShape.embeddingUpNat :=
  CategoryTheory.CochainComplex.rescaleDifferential.iso _ (q : ℤ).negOnePow ≪≫
    HomologicalComplex.Hom.isoOfComponents (coefficientRowXIso U cover F q)
      (coefficientRowXIso_comm U cover F q)

/-- E2 of the actual coefficient family, compared to the presheaf cohomology in Tag 01ES.
The first factor is induced by the existing associated E1-row comparison. -/
def coefficientSpectralSequence_pageTwoIso (F : X.Modules) (p q : ℕ) :
    (((coefficientSpectralSequenceFunctor U cover).obj F).page 2).X (p, q) ≅
      presheafCohomology U cover
        (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F) p :=
  HomologicalComplex₂.Second.Association.Default.pageTwoIso
      (coefficientSpectralSequenceAssociation U cover F) p q ≪≫
    HomologicalComplex.homologyMapIso (coefficientRowIso U cover F q) (p : ℤ) ≪≫
    ((Presheaf.complex U cover).obj
      (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).obj F)).extendHomologyIso
        ComplexShape.embeddingUpNat rfl

/-- E2 comparison is natural for every coefficient map, using the actual all-page map. -/
@[reassoc]
theorem coefficientSpectralSequence_pageTwoIso_naturality {F G : X.Modules}
    (f : F ⟶ G) (p q : ℕ) :
    (((coefficientSpectralSequenceFunctor U cover).map f).hom 2).f (p, q) ≫
        (coefficientSpectralSequence_pageTwoIso U cover G p q).hom =
      (coefficientSpectralSequence_pageTwoIso U cover F p q).hom ≫
        (HomologicalComplex.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X U)) (ComplexShape.up ℕ) p).map
          ((Presheaf.complex U cover).map
            (((SheafOfModules.forget X.ringCatSheaf).rightDerived q).map f)) := sorry

/-- The actual strict resolution followed by sections and extension by zero. -/
abbrev coefficientSectionsComplex (F : X.Modules) :=
  ((((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (coefficientResolution F).cocomplex).extend ComplexShape.embeddingUpNat)

/-- Include the native nonnegative total into the corresponding integer total degree,
using the extension identifications on every summand. -/
def coefficientNativeTotalToInteger (F : X.Modules) (n : ℕ) :
    ((resolutionCechTotalFunctor U cover).obj (coefficientResolution F).cocomplex).X n ⟶
      (((coefficientFilteredFunctor U cover).obj F).underlying).X (n : ℤ) :=
  (resolutionCechBicomplex U cover (coefficientResolution F).cocomplex).totalDesc
    (fun q p h ↦ (coefficientBicomplexXIso U cover F q p).inv ≫
      ((integerCechBicomplexFunctor U cover).obj
        (coefficientResolutionFunctor.obj F)).ιTotal (ComplexShape.up ℤ) q p n (by
          change q + p = n at h
          change (q : ℤ) + (p : ℤ) = n
          exact_mod_cast h))

/-- The integer-total α component comes directly from the existing
`sectionsToCoefficientTotal` map, followed by the canonical extension of total summands. -/
def coefficientSectionsToTotal_f (F : X.Modules) (n : ℤ) :
    (coefficientSectionsComplex U F).X n ⟶
      (((coefficientFilteredFunctor U cover).obj F).underlying).X n :=
  match n with
  | .ofNat k =>
    ((((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (coefficientResolution F).cocomplex).extendXIso ComplexShape.embeddingUpNat (i := k) rfl).hom ≫
      (sectionsToCoefficientTotal U cover F).f k ≫ coefficientNativeTotalToInteger U cover F k
  | .negSucc _ => 0

/-- The integer α components respect the total differential. -/
theorem coefficientSectionsToTotal_f_comm (F : X.Modules) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    coefficientSectionsToTotal_f U cover F i ≫
        (((coefficientFilteredFunctor U cover).obj F).underlying).d i j =
      (coefficientSectionsComplex U F).d i j ≫
        coefficientSectionsToTotal_f U cover F j := sorry

/-- The specified α map to the actual integer total. -/
def coefficientSectionsToTotal (F : X.Modules) :
    coefficientSectionsComplex U F ⟶ ((coefficientFilteredFunctor U cover).obj F).underlying where
  f := coefficientSectionsToTotal_f U cover F
  comm' := coefficientSectionsToTotal_f_comm U cover F

/-- The covering hypothesis makes the specified α invertible on homology by injective-row
Čech acyclicity. Only the unique inverse of this fixed map is used below (D1). -/
theorem coefficientSectionsToTotal_quasiIso
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) : QuasiIso (coefficientSectionsToTotal U cover F) := sorry

/-- The abutment comparison is the inverse on homology of the specified α, followed by the
extension and injective-resolution comparisons with ordinary cohomology on `U`. -/
def coefficientSpectralSequence_abutmentIso
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) (n : ℕ) :
    ((coefficientFilteredFunctor U cover).obj F).underlying.homology (n : ℤ) ≅
      moduleCohomologyAtOpen U F n := by
  letI := coefficientSectionsToTotal_quasiIso U cover hcover F
  exact (asIso (HomologicalComplex.homologyMap (coefficientSectionsToTotal U cover F) (n : ℤ))).symm ≪≫
    (((moduleSectionsEvaluationFunctor X U).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (coefficientResolution F).cocomplex).extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫
    ((coefficientResolution F).isoRightDerivedObj (moduleSectionsEvaluationFunctor X U) n).symm

/-- Naturality of the abutment comparison for the strict filtered coefficient maps. -/
@[reassoc]
theorem coefficientSpectralSequence_abutmentIso_naturality
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    {F G : X.Modules} (f : F ⟶ G) (n : ℕ) :
    HomologicalComplex.homologyMap
        (FilteredComplex.underlyingMap ((coefficientFilteredFunctor U cover).map f)) (n : ℤ) ≫
        (coefficientSpectralSequence_abutmentIso U cover hcover G n).hom =
      (coefficientSpectralSequence_abutmentIso U cover hcover F n).hom ≫
        (moduleCohomologyAtOpenFunctor X U n).map f := sorry

/-- The E2 target functor appearing in the source, retaining presheaf coefficients. -/
abbrev coefficientPageTwoTarget (p q : ℕ) :=
  (SheafOfModules.forget X.ringCatSheaf).rightDerived q ⋙
    Presheaf.complex U cover ⋙
    HomologicalComplex.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) (ComplexShape.up ℕ) p

/-- E2 comparison as an actual natural isomorphism on the entire coefficient category. -/
def coefficientPageTwoComparison (p q : ℕ) :
    coefficientSpectralSequenceFunctor U cover ⋙
        SpectralSequence.pageFunctor (ModuleCat (sectionsRingOnOpen X U)) _ 0 2 ⋙
        HomologicalComplex.eval _ _ ((p : ℤ), (q : ℤ)) ≅
      coefficientPageTwoTarget U cover p q :=
  NatIso.ofComponents (fun F ↦ coefficientSpectralSequence_pageTwoIso U cover F p q)
    (fun f ↦ coefficientSpectralSequence_pageTwoIso_naturality U cover f p q)

/-- Abutment comparison as an actual natural isomorphism, using homology of the filtered maps. -/
def coefficientAbutmentComparison
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover) (n : ℕ) :
    coefficientFilteredFunctor U cover ⋙ FilteredComplex.underlyingFunctor ⋙
        HomologicalComplex.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) (ComplexShape.up ℤ) n ≅
      moduleCohomologyAtOpenFunctor X U n :=
  NatIso.ofComponents (fun F ↦ coefficientSpectralSequence_abutmentIso U cover hcover F n)
    (fun f ↦ coefficientSpectralSequence_abutmentIso_naturality U cover hcover f n)

/-- The actual coefficient family as a pointwise instance of the retained legacy API. -/
def coefficientSpectralSequenceSystem
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) : SpectralSequenceSystem U cover F where
  filteredComplex := (coefficientFilteredFunctor U cover).obj F
  spectralSequence := (coefficientSpectralSequenceFunctor U cover).obj F
  associated := ⟨coefficientSpectralSequenceAssociation U cover F⟩
  pageTwoIso := coefficientSpectralSequence_pageTwoIso U cover F
  abutmentIso := coefficientSpectralSequence_abutmentIso U cover hcover F
  bounded := coefficientSpectralSequence_bounded U cover F
  filtrationFinite := coefficientSpectralSequence_filtrationFinite U cover F
  converges := coefficientSpectralSequence_converges U cover F

include hExt in
/-- The source-facing existence statement anchored to the actual nonnegative Čech–injective
construction. This remains proposition-valued: it supplies no data selected from a deferred
existence proof. -/
@[stacks 01ES "existence anchored to the Cech filtered total"]
theorem exists_cechSpectralSequenceSystem
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) :
    ∃ S : SpectralSequenceSystem U cover F, S.IsCech U cover := sorry

include hExt in
/-- Lemma 20.11.5 (01ES): a covering family gives a Cech-to-cohomology spectral-sequence system
for every module sheaf. -/
@[stacks 01ES "existence of the module Cech spectral sequence"]
theorem spectralSequenceSystem_nonempty
    (hcover : ((Opens.grothendieckTopology X.carrier).over U).CoversTop cover)
    (F : X.Modules) :
    Nonempty (SpectralSequenceSystem U cover F) := by
  exact ⟨coefficientSpectralSequenceSystem U cover hcover F⟩

include hExt in
/-- Open-family form of the Cech-to-cohomology spectral-sequence existence theorem. -/
@[stacks 01ES "module Cech spectral sequence for an indexed open cover"]
theorem spectralSequenceSystem_nonempty_of_iSup_eq
    (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U) (F : X.Modules) :
    Nonempty
      (SpectralSequenceSystem U (Opens.Cover.overFamily U 𝒰 h𝒰) F) := by
  exact spectralSequenceSystem_nonempty U _ (Opens.Cover.coversTop_overFamily U 𝒰 h𝒰) F

end AlgebraicGeometry.RingedSpace.ModuleCech
