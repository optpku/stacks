module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Bounded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Bounded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections
public import ReasLib.CategoryTheory.Sites.Cech.Refinement
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain

/-! @stack 08BN -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DerivedCategory.TStructure
open ComplexShape HomologicalComplex₂

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {ι : Type u}

/- Domain-style sampling for Lemma 20.25.1:
- primary domain: Čech-to-derived-global-sections comparison for bounded-below complexes of
  `𝒪_X`-modules on a ringed space, with the natural target owner level
  `ModuleCat (globalSectionsRing X)`;
- sampled owner declarations:
  `RingedSpace.hasFiniteProducts_over`,
  `moduleGlobalSectionsFunctor`,
  `ModuleCech.Presheaf.complex`,
  `ModuleCech.Presheaf.cohomology`,
  `sectionsRingOnOpen`,
  `moduleSectionsEvaluation_additive`,
  `ObjectProperty.lift`,
  `FilteredComplex`,
  `IsAssociatedToFilteredComplex`,
  `DerivedCategory.Plus.Q`,
  `Functor.RightDerived.Bounded.functor`;
- best owner abstraction: the bounded-below comparison should be centered on the
  `Γ(X, 𝒪_X)`-module-valued owners `moduleGlobalSectionsFunctor`,
  `ModuleCech.Presheaf.complex (⊤ : Opens X.carrier)`, and
  `Module.Derived.GlobalSections.Bounded.functor X`; the source-facing comparison should target
  the canonical composite from bounded-below complexes into that owner, with forgetting to
  `AddCommGrpCat` treated only as a bridge/view;
- primitive data: the ringed space `X`, the indexed family of opens `𝒰`, and a bounded-below
  complex `K : CochainComplex.Plus (RingedSpace.Modules X)`;
- derived API: the bounded-below total Čech functor, the bounded-below derived global-sections
  functor, the comparison natural transformation, and the resulting spectral-sequence existence
  theorem.

Source/core/bridge triage:
- `source-facing`: existence of a Čech-to-derived-global-sections comparison with the injective-
  case isomorphism property, and the spectral-sequence existence theorem
  `exists_moduleCechToDerivedGlobalSectionsSpectralSequence`;
- `core/canonical`: `moduleGlobalSectionsFunctor`, `ModuleCech.Presheaf.complex`,
  `ModuleCech.Presheaf.cohomology`, `sectionsRingOnOpen`, `ObjectProperty.lift`,
  `FilteredComplex`,
  `IsAssociatedToFilteredComplex`, `DerivedCategory.Plus.Q`,
  `Functor.RightDerived.Bounded.functor`, and `FilteredComplex.convergesToCohomology`;
- `bridge/view`: forgetting the resulting `Γ(X, 𝒪_X)`-module-valued constructions to
  `AddCommGrpCat`.

This file keeps only the local bounded-below comparison layer; the public owners now stay at the
canonical `Γ(X, 𝒪_X)`-module level, with additive forgetting left to existing bridge
functors. -/

/-- The total Čech complex functor on cochain complexes of `𝒪_X`-modules, valued in
cochain complexes of `Γ(X, 𝒪_X)`-modules, built from the Chapter 20 Čech owner
`ModuleCech.Presheaf.complex`. -/
abbrev moduleCechDoubleFunctor (X : RingedSpace.{u}) (𝒰 : ι → Opens X.carrier) :
    CochainComplex (RingedSpace.Modules X) ℤ ⥤
      HomologicalComplex₂ (ModuleCat.{u} (globalSectionsRing X)) (up ℤ) (up ℤ) :=
  (ModuleCech.extended X 𝒰).mapHomologicalComplex (up ℤ)

/-- The total Čech complex functor on cochain complexes of `𝒪_X`-modules, valued in
cochain complexes of `Γ(X, 𝒪_X)`-modules, built from the Chapter 20 Čech owner
`ModuleCech.Presheaf.complex`. -/
abbrev moduleTotalCechComplexFunctor (X : RingedSpace.{u}) (𝒰 : ι → Opens X.carrier) :
    CochainComplex (RingedSpace.Modules X) ℤ ⥤
      HomologicalComplex (ModuleCat.{u} (globalSectionsRing X)) (up ℤ) :=
  moduleCechDoubleFunctor X 𝒰 ⋙
    (totalFunctor (ModuleCat.{u} (globalSectionsRing X)) (up ℤ) (up ℤ) (up ℤ) :
      HomologicalComplex₂ (ModuleCat.{u} (globalSectionsRing X)) (up ℤ) (up ℤ) ⥤
        HomologicalComplex (ModuleCat.{u} (globalSectionsRing X)) (up ℤ))

-- Proof sketch: the Čech direction is supported in nonnegative degrees, and the input complex is
-- bounded below, so only finitely many summands contribute to sufficiently negative total degrees.
-- Hence the total complex remains bounded below.
/-- The total Čech complex of a bounded-below complex of `𝒪_X`-modules is again bounded
below. -/
theorem moduleTotalCechComplex_obj_mem (X : RingedSpace.{u}) (𝒰 : ι → Opens X.carrier)
    (K : CochainComplex.Plus (RingedSpace.Modules X)) :
    CochainComplex.plus (ModuleCat.{u} (globalSectionsRing X))
      ((moduleTotalCechComplexFunctor X 𝒰).obj K.obj) := sorry

/-- The canonical bounded-below lift of the total Čech complex functor on
`𝒪_X`-modules, built from the Chapter 20 Čech owner
`ModuleCech.Presheaf.complex`. -/
abbrev moduleTotalCechComplexToPlus (X : RingedSpace.{u}) (𝒰 : ι → Opens X.carrier) :
    CochainComplex.Plus (RingedSpace.Modules X) ⥤
      CochainComplex.Plus (ModuleCat.{u} (globalSectionsRing X)) :=
  (CochainComplex.plus (ModuleCat.{u} (globalSectionsRing X))).lift
    (CochainComplex.Plus.ι (RingedSpace.Modules X) ⋙ moduleTotalCechComplexFunctor X 𝒰)
    (moduleTotalCechComplex_obj_mem X 𝒰)

section DerivedComparison

variable (X)

local notation "ΓModX" => ModuleCat (globalSectionsRing X)
local notation "KplusMod" => CochainComplex.Plus (RingedSpace.Modules X)
local notation "DplusΓX" => DerivedCategory.Plus ΓModX
local notation "HΓX" => DerivedCategory.Plus.homologyFunctor ΓModX
local notation "KplusToDplusModX" =>
  (DerivedCategory.Plus.Q : KplusMod ⥤ DerivedCategory.Plus (RingedSpace.Modules X))
local notation "RΓplus" => Module.Derived.GlobalSections.Bounded.functor X

/-- The bounded-below derived functor represented by total Čech complexes for the family `𝒰`. -/
abbrev moduleCechDerivedFunctor (𝒰 : ι → Opens X.carrier) :
    KplusMod ⥤ DplusΓX :=
  moduleTotalCechComplexToPlus X 𝒰 ⋙ DerivedCategory.Plus.Q

/-- The degree-zero Čech restriction, with its canonical product of intersection sections. -/
def moduleCechAugmentationZero (𝒰 : ι → Opens X.carrier) (M : X.Modules) :
    (moduleGlobalSectionsFunctor X).obj M ⟶
      ((ModuleCech.complex (⊤ : Opens X.carrier)
        (fun i ↦ Over.mk (Opens.leTop (𝒰 i)))).obj M).X 0 := by
  change (moduleGlobalSectionsFunctor X).obj M ⟶
    ∏ᶜ fun σ : Fin 1 → ι ↦
      ((ModuleCech.Presheaf.sections (⊤ : Opens X.carrier)).obj M.val).obj
        (op (∏ᶜ fun a : Fin 1 ↦
          (Over.mk (Opens.leTop (𝒰 (σ a))) : Over (⊤ : Opens X.carrier))))
  exact Pi.lift fun σ ↦ M.val.map
    (Opens.leTop ((∏ᶜ fun a : Fin 1 ↦
      (Over.mk (Opens.leTop (𝒰 (σ a))) : Over (⊤ : Opens X.carrier))).left)).op

/-- The 07M9 component: restriction into the `(n, 0)` summand, with all positive Čech
components zero. The extension isomorphism has an explicit inverse in mathlib. -/
def moduleTotalCechAugmentationComponent (𝒰 : ι → Opens X.carrier)
    (K : KplusMod) (n : ℤ) :
    ((moduleGlobalSectionsFunctor X).mapCochainComplexPlus.obj K).obj.X n ⟶
      ((moduleTotalCechComplexToPlus X 𝒰).obj K).obj.X n :=
  moduleCechAugmentationZero X 𝒰 (K.obj.X n) ≫
    (((ModuleCech.complex (⊤ : Opens X.carrier)
      (fun i ↦ Over.mk (Opens.leTop (𝒰 i)))).obj (K.obj.X n)).extendXIso
        ComplexShape.embeddingUpNat (i' := (0 : ℤ)) (i := (0 : ℕ)) rfl).inv ≫
    ((moduleCechDoubleFunctor X 𝒰).obj K.obj).ιTotal (up ℤ) n 0 n (by simp)

/-- The explicit restriction components of 07M9 commute with the total differential.
This uses naturality of restriction and the Čech zero-cocycle identity. -/
theorem moduleTotalCechAugmentationComponent_comm (𝒰 : ι → Opens X.carrier)
    (K : KplusMod) (i j : ℤ) (h : (up ℤ).Rel i j) :
    moduleTotalCechAugmentationComponent X 𝒰 K i ≫
        ((moduleTotalCechComplexToPlus X 𝒰).obj K).obj.d i j =
      ((moduleGlobalSectionsFunctor X).mapCochainComplexPlus.obj K).obj.d i j ≫
        moduleTotalCechAugmentationComponent X 𝒰 K j := sorry

/-- The canonical bounded-below module-valued augmentation of 07M9. -/
def moduleTotalCechAugmentation (𝒰 : ι → Opens X.carrier) (K : KplusMod) :
    (moduleGlobalSectionsFunctor X).mapCochainComplexPlus.obj K ⟶
      (moduleTotalCechComplexToPlus X 𝒰).obj K :=
  ObjectProperty.homMk
    { f := moduleTotalCechAugmentationComponent X 𝒰 K
      comm' := moduleTotalCechAugmentationComponent_comm X 𝒰 K }

/-- The canonical 08BM refinement on the extended module-valued Čech rows, obtained from
the coefficient-independent formal-coproduct refinement owner. -/
abbrev moduleCechRefinementRow {κ : Type u} (𝒰 : ι → Opens X.carrier)
    (𝒱 : κ → Opens X.carrier) (t : κ → ι) (ht : ∀ j, 𝒱 j ≤ 𝒰 (t j)) :
    ModuleCech.extended X 𝒰 ⟶ ModuleCech.extended X 𝒱 :=
  Functor.whiskerRight
    (Functor.whiskerLeft
      (SheafOfModules.forget X.ringCatSheaf ⋙
        ModuleCech.Presheaf.sections (⊤ : Opens X.carrier))
      (cechComplexRefinementNatTrans
        (fun j ↦ Over.mk (Opens.leTop (𝒱 j)))
        (fun i ↦ Over.mk (Opens.leTop (𝒰 i)))
        { f := t, φ := fun j ↦ Over.homMk (homOfLE (ht j)) }))
    (ComplexShape.embeddingUpNat.extendFunctor ΓModX)

/-- The module-valued 08BM map, totalized and localized in the same owners as the comparison. -/
def moduleCechDerivedRefinement {κ : Type u} (𝒰 : ι → Opens X.carrier)
    (𝒱 : κ → Opens X.carrier) (t : κ → ι) (ht : ∀ j, 𝒱 j ≤ 𝒰 (t j))
    (K : KplusMod) :
    (moduleCechDerivedFunctor X 𝒰).obj K ⟶ (moduleCechDerivedFunctor X 𝒱).obj K :=
  DerivedCategory.Plus.Q.map (ObjectProperty.homMk
    (HomologicalComplex₂.total.map
      ((NatTrans.mapHomologicalComplex (moduleCechRefinementRow X 𝒰 𝒱 t ht)
        (up ℤ)).app K.obj) (up ℤ)))

/-- A Čech comparison is normalized by the canonical augmentation (07M9) and compatible
with refinement (08BM), in addition to computing derived sections on termwise injectives.
The comparison on the refined family is quantified independently of the refinement function:
any augmentation-normalized natural transformation must make the same square commute. -/
def IsModuleCechToDerivedGlobalSectionsComparison
    (𝒰 : ι → Opens X.carrier)
    (τ : moduleCechDerivedFunctor X 𝒰 ⟶ KplusToDplusModX ⋙ RΓplus) : Prop :=
  (∀ K : KplusMod,
    (∀ q : ℤ, Injective (K.obj.X q)) → IsIso (τ.app K)) ∧
  (∀ K : KplusMod,
    DerivedCategory.Plus.Q.map (moduleTotalCechAugmentation X 𝒰 K) ≫ τ.app K =
      Functor.RightDerived.Bounded.fromCochainMap (moduleGlobalSectionsFunctor X)
        (𝟙 ((moduleGlobalSectionsFunctor X).mapCochainComplexPlus.obj K))) ∧
  (∀ (κ : Type u) (𝒱 : κ → Opens X.carrier)
    (τ𝒱 : moduleCechDerivedFunctor X 𝒱 ⟶ KplusToDplusModX ⋙ RΓplus),
    (∀ K : KplusMod,
      DerivedCategory.Plus.Q.map (moduleTotalCechAugmentation X 𝒱 K) ≫ τ𝒱.app K =
        Functor.RightDerived.Bounded.fromCochainMap (moduleGlobalSectionsFunctor X)
          (𝟙 ((moduleGlobalSectionsFunctor X).mapCochainComplexPlus.obj K))) →
    ∀ (t : κ → ι) (ht : ∀ j, 𝒱 j ≤ 𝒰 (t j)) (K : KplusMod),
      moduleCechDerivedRefinement X 𝒰 𝒱 t ht K ≫ τ𝒱.app K = τ.app K)

/-- A comparison with the injective-case computation property is an isomorphism on any bounded-
below complex whose terms are injective `𝒪_X`-modules. -/
theorem IsModuleCechToDerivedGlobalSectionsComparison.isIso_app
    {𝒰 : ι → Opens X.carrier}
    {τ : moduleCechDerivedFunctor X 𝒰 ⟶ KplusToDplusModX ⋙ RΓplus}
    (hτ : IsModuleCechToDerivedGlobalSectionsComparison X 𝒰 τ)
    (K : KplusMod) (hK : ∀ q : ℤ, Injective (K.obj.X q)) :
    IsIso (τ.app K) := hτ.1 K hK

/-- Augmenting a normalized comparison recovers the canonical map to derived sections. -/
theorem IsModuleCechToDerivedGlobalSectionsComparison.augmentation
    {𝒰 : ι → Opens X.carrier}
    {τ : moduleCechDerivedFunctor X 𝒰 ⟶ KplusToDplusModX ⋙ RΓplus}
    (hτ : IsModuleCechToDerivedGlobalSectionsComparison X 𝒰 τ) (K : KplusMod) :
    DerivedCategory.Plus.Q.map (moduleTotalCechAugmentation X 𝒰 K) ≫ τ.app K =
      Functor.RightDerived.Bounded.fromCochainMap (moduleGlobalSectionsFunctor X)
        (𝟙 ((moduleGlobalSectionsFunctor X).mapCochainComplexPlus.obj K)) :=
  hτ.2.1 K

/-- The comparisons on two covers commute with every selected refinement map of 08BM. -/
theorem IsModuleCechToDerivedGlobalSectionsComparison.refinement
    {κ : Type u} {𝒰 : ι → Opens X.carrier} {𝒱 : κ → Opens X.carrier}
    {τ : moduleCechDerivedFunctor X 𝒰 ⟶ KplusToDplusModX ⋙ RΓplus}
    {τ𝒱 : moduleCechDerivedFunctor X 𝒱 ⟶ KplusToDplusModX ⋙ RΓplus}
    (hτ : IsModuleCechToDerivedGlobalSectionsComparison X 𝒰 τ)
    (hτ𝒱 : IsModuleCechToDerivedGlobalSectionsComparison X 𝒱 τ𝒱)
    (t : κ → ι) (ht : ∀ j, 𝒱 j ≤ 𝒰 (t j)) (K : KplusMod) :
    moduleCechDerivedRefinement X 𝒰 𝒱 t ht K ≫ τ𝒱.app K = τ.app K :=
  hτ.2.2 κ 𝒱 τ𝒱 hτ𝒱.2.1 t ht K

-- Proof sketch: choose a bounded-below injective resolution of the input complex, form the
-- rowwise Čech double complex on that injective resolution, and compare both the total Čech
-- complex and the derived global-sections complex with the total complex of the double complex.
-- Injective sheaf modules are Čech-acyclic on an open cover, so the resulting comparison is a
-- quasi-isomorphism and is natural in the input complex.
/-- Lemma 20.25.1: for an open covering `𝒰 : X = ⋃ i, U_i` of a ringed space `X`, there is a
comparison natural transformation from the total Čech complex functor on bounded-below complexes
of `𝒪_X`-modules to the bounded-below derived global-sections functor `RΓ(X, -)` which is an
isomorphism on bounded-below complexes of injective `𝒪_X`-modules, and is compatible with
the canonical augmentation (07M9) and every refinement map (08BM). -/
@[stacks 08BN]
theorem exists_moduleCechToDerivedGlobalSections
    (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = ⊤) :
    ∃ τ : moduleCechDerivedFunctor X 𝒰 ⟶ KplusToDplusModX ⋙ RΓplus,
      IsModuleCechToDerivedGlobalSectionsComparison X 𝒰 τ := sorry

-- Use the proved site-generic resolution instance for local cohomology.
attribute [local instance 2000] SheafOfModules.LargeSite.injectiveResolutions

/-- The local-cohomology presheaf functor preserves zero morphisms. -/
theorem moduleCechLocalCohomology_preservesZeroMorphisms (q : ℕ) :
    ((SheafOfModules.forget X.ringCatSheaf).rightDerived q).PreservesZeroMorphisms where
  map_zero M N := by
    rw [Functor.rightDerived_map_eq _ q (0 : M ⟶ N)
      (P := injectiveResolution M) (Q := injectiveResolution N) 0 (by simp)]
    simp
    rfl

/-- The total Čech complex of the termwise local-cohomology presheaves
`U ↦ H^q(U, K^r)`. The right derived functor of the sheaf-to-presheaf inclusion is
the local-cohomology presheaf functor (Stacks, Lemma 20.12.1). -/
abbrev moduleCechLocalCohomologyTotalFunctor (𝒰 : ι → Opens X.carrier) (q : ℕ) :
    CochainComplex X.Modules ℤ ⥤
      CochainComplex (ModuleCat.{u} (globalSectionsRing X)) ℤ := by
  let F := (SheafOfModules.forget X.ringCatSheaf).rightDerived q
  let G := ModuleCech.Presheaf.complex (⊤ : Opens X.carrier)
    (fun i ↦ Over.mk (Opens.leTop (𝒰 i)))
  let H := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} (globalSectionsRing X))
  letI : F.PreservesZeroMorphisms :=
    moduleCechLocalCohomology_preservesZeroMorphisms X q
  letI : G.PreservesZeroMorphisms :=
    ModuleCech.Presheaf.complex_preservesZeroMorphisms _ _
  letI : H.PreservesZeroMorphisms := inferInstanceAs
    (ComplexShape.embeddingUpNat.extendFunctor
      (ModuleCat.{u} (globalSectionsRing X))).PreservesZeroMorphisms
  letI : (F ⋙ G ⋙ H).PreservesZeroMorphisms :=
    ⟨fun M N ↦ by
      change H.map (G.map (F.map (0 : M ⟶ N))) = 0
      rw [F.map_zero, G.map_zero]
      exact H.map_zero _ _⟩
  exact ((F ⋙ G ⋙ H).mapHomologicalComplex (up ℤ)) ⋙
    (totalFunctor (ModuleCat.{u} (globalSectionsRing X)) (up ℤ) (up ℤ) (up ℤ) :
      HomologicalComplex₂ (ModuleCat.{u} (globalSectionsRing X)) (up ℤ) (up ℤ) ⥤
        CochainComplex (ModuleCat.{u} (globalSectionsRing X)) ℤ)

-- Proof sketch: choose a Cartan-Eilenberg resolution of the bounded-below complex `K`, apply the
-- Čech construction rowwise to obtain a triple complex, reinterpret it as a double complex, and
-- then take the first spectral sequence. Its `E₁^{n,q}` terms are the sums of
-- `Čech^a(𝒰, U ↦ H^q(U, K^r))` over `a + r = n`. Thus `E₂` is the cohomology of
-- this total complex, and convergence follows from the boundedness of the Cartan-Eilenberg model.
/-- A bounded-below Čech-to-hypercohomology spectral sequence for an open cover of a ringed space.
The first index is the total Čech/internal degree and may be negative; the second is the
nonnegative local-cohomology degree. Coefficients are the local-cohomology presheaves of
the individual terms, with their induced differential, as in Stacks 08BN.
-/
theorem exists_moduleCechToDerivedGlobalSectionsSpectralSequence
    (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = ⊤)
    (K : KplusMod) :
    ∃ (filteredComplex : FilteredComplex ΓModX)
      (spectralSequence : CohomologicalSpectralSequence ΓModX 0)
      (associated : FilteredComplex.IsAssociated filteredComplex spectralSequence)
      (pageTwoIso : ∀ p : ℤ, ∀ q : ℕ,
        (spectralSequence.page 2).X (p, Int.ofNat q) ≅
          ((moduleCechLocalCohomologyTotalFunctor X 𝒰 q).obj K.obj).homology p)
      (pageTwo_isZero_of_neg : ∀ p q : ℤ, q < 0 →
        IsZero ((spectralSequence.page 2).X (p, q)))
      (targetIso : ∀ n : ℤ,
        filteredComplex.underlying.homology n ≅
          (HΓX n).obj
            ((RΓplus).obj ((KplusToDplusModX).obj K))),
      CohomologicalSpectralSequence.IsBounded spectralSequence ∧
        FilteredComplex.Cohomology.Filtration.IsFinite filteredComplex ∧
        FilteredComplex.Cohomology.Convergence.Converges
          filteredComplex spectralSequence := sorry

end DerivedComparison

end AlgebraicGeometry.RingedSpace
