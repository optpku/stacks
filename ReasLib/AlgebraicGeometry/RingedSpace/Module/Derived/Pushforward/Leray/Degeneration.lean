module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Leray.Degeneration
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Underlying.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degeneration of the ringed-space Leray spectral sequence

These are the opens-ringed-site specializations of the single-row and single-column
Grothendieck degeneration criteria.  Their surface uses the canonical underlying-sheaf global
cohomology and higher-direct-image owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpace.Hom
open RingedSpace.Module.Derived.Sections.Underlying

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleLeray.Degeneration

variable {X Y : RingedSpace.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
variable [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u})]

/-- The single-row Leray degeneration criterion in its canonical right-derived vanishing form. -/
@[stacks 01F4 "single-row Leray degeneration from derived vanishing"]
theorem rowOfVanishes (f : X ⟶ Y) (F : X.Modules)
    (hRq : Functor.RightDerived.Vanishes.aboveZero (pushforward f) F)
    (p : ℕ) :
    IsIsomorphic (globalCohomology F p)
      (globalCohomology ((pushforward f).obj F) p) := sorry

/-- Lemma 20.13.6 (1): if all positive higher direct images vanish, source global cohomology is
isomorphic to global cohomology of the ordinary direct image. -/
@[stacks 01F4 "single-row Leray degeneration"]
theorem row (f : X ⟶ Y) (F : X.Modules)
    (hRq : ∀ q : ℕ, 0 < q → IsZero (higherDirectImageModule f F q))
    (p : ℕ) :
    IsIsomorphic (globalCohomology F p)
      (globalCohomology ((pushforward f).obj F) p) := sorry

/-- Lemma 20.13.6 (2): if every higher direct image has vanishing positive target cohomology,
source global cohomology is isomorphic to degree-zero cohomology of that higher direct image. -/
@[stacks 01F4 "single-column Leray degeneration"]
theorem column (f : X ⟶ Y) (F : X.Modules)
    (hHp : ∀ q p : ℕ, 0 < p →
      IsZero (globalCohomology (higherDirectImageModule f F q) p))
    (q : ℕ) :
    IsIsomorphic (globalCohomology F q)
      (globalCohomology (higherDirectImageModule f F q) 0) := sorry

section

omit [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [HasExt (Sheaf (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u})]

-- Use the proved generic evaluation limit witness when constructing the kernel lift,
-- rather than the ringed-space compatibility instance whose proof is deferred.
local instance : PreservesFiniteLimits (moduleSectionsEvaluationFunctor Y ⊤) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits Y.ringCatSheaf (Opposite.op ⊤)

local instance : (moduleSectionsAsAbelianFunctor Y ⊤).Additive := ⟨by intros; rfl⟩

/-! The following data fix the ordinary single-column map before any vanishing
hypothesis is imposed. On cycles it is evaluation followed by the homology quotient. -/

/-- Evaluation sends a section cycle to a section of the cycle sheaf, by the
kernel universal property. -/
def sectionsCycles (K : CochainComplex Y.Modules ℕ) (q : ℕ) :
    (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).cycles q ⟶
        (moduleSectionsAsAbelianFunctor Y ⊤).obj (K.cycles q) :=
  (KernelFork.IsLimit.lift'
    (KernelFork.mapIsLimit _ (K.cyclesIsKernel q (q + 1) (by simp))
      (moduleSectionsAsAbelianFunctor Y ⊤))
    (HomologicalComplex.iCycles
      (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K) q)
    (HomologicalComplex.iCycles_d _ q (q + 1))).1

set_option maxHeartbeats 1000000 in
@[reassoc (attr := simp)]
theorem sectionsCycles_i (K : CochainComplex Y.Modules ℕ) (q : ℕ) :
    sectionsCycles K q ≫ (moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q) =
      HomologicalComplex.iCycles
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K) q :=
  (KernelFork.IsLimit.lift'
    (KernelFork.mapIsLimit _ (K.cyclesIsKernel q (q + 1) (by simp))
      (moduleSectionsAsAbelianFunctor Y ⊤))
    (HomologicalComplex.iCycles
      (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K) q)
    (HomologicalComplex.iCycles_d _ q (q + 1))).2

/-- The inverse kernel comparison is the lift of the evaluated cycle inclusion.
This construction uses only left exactness of sections. -/
def sectionsCyclesInv (K : CochainComplex Y.Modules ℕ) (q : ℕ) :
    (moduleSectionsAsAbelianFunctor Y ⊤).obj (K.cycles q) ⟶
      (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K).cycles q :=
  (KernelFork.IsLimit.lift'
    ((((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).cyclesIsKernel q (q + 1) (by simp))
    ((moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q)) (by
      change (moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q) ≫
        (moduleSectionsAsAbelianFunctor Y ⊤).map (K.d q (q + 1)) = 0
      rw [← Functor.map_comp, HomologicalComplex.iCycles_d, Functor.map_zero])).1

@[reassoc (attr := simp)]
theorem sectionsCyclesInv_i (K : CochainComplex Y.Modules ℕ) (q : ℕ) :
    sectionsCyclesInv K q ≫ HomologicalComplex.iCycles
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K) q =
      (moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q) := by
  exact (KernelFork.IsLimit.lift'
    ((((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).cyclesIsKernel q (q + 1) (by simp))
    ((moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q)) (by
      change (moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q) ≫
        (moduleSectionsAsAbelianFunctor Y ⊤).map (K.d q (q + 1)) = 0
      rw [← Functor.map_comp, HomologicalComplex.iCycles_d, Functor.map_zero])).2

/-- Sections preserve cycles in every degree, by the two kernel universal properties. -/
def sectionsCyclesIso (K : CochainComplex Y.Modules ℕ) (q : ℕ) :
    (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).cycles q ≅
        (moduleSectionsAsAbelianFunctor Y ⊤).obj (K.cycles q) where
  hom := sectionsCycles K q
  inv := sectionsCyclesInv K q
  hom_inv_id := by
    apply (cancel_mono (HomologicalComplex.iCycles
      (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K) q)).mp
    simp only [Category.assoc, sectionsCyclesInv_i, sectionsCycles_i, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono ((moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q))).mp
    simp only [Category.assoc, sectionsCycles_i, sectionsCyclesInv_i, Category.id_comp]

/-- Boundaries evaluate to boundaries in the sheaf complex. -/
@[reassoc]
theorem toCycles_sectionsCycles (K : CochainComplex Y.Modules ℕ) (i q : ℕ) :
    HomologicalComplex.toCycles
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K) i q ≫ sectionsCycles K q =
      (moduleSectionsAsAbelianFunctor Y ⊤).map (K.toCycles i q) := by
  apply (cancel_mono ((moduleSectionsAsAbelianFunctor Y ⊤).map (K.iCycles q))).mp
  simp only [Category.assoc, sectionsCycles_i, HomologicalComplex.toCycles_i,
    ← Functor.map_comp]
  rfl

/-- The map from homology of sections to sections of homology is induced by the
cycle-sheaf quotient. No right-exactness of sections is used. -/
def sectionsHomology (K : CochainComplex Y.Modules ℕ) (q : ℕ) :
    (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).homology q ⟶
        (moduleSectionsAsAbelianFunctor Y ⊤).obj (K.homology q) :=
  (HomologicalComplex.sc
    (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K) q).descHomology
    (sectionsCycles K q ≫ (moduleSectionsAsAbelianFunctor Y ⊤).map (K.homologyπ q)) (by
      change HomologicalComplex.toCycles
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K) ((ComplexShape.up ℕ).prev q) q ≫
        (sectionsCycles K q ≫ _) = 0
      rw [← Category.assoc, toCycles_sectionsCycles, ← Functor.map_comp,
        K.toCycles_comp_homologyπ, Functor.map_zero])

/-- Forward computation on every cycle, including degree zero. -/
@[reassoc (attr := simp)]
theorem homologyπ_sectionsHomology (K : CochainComplex Y.Modules ℕ) (q : ℕ) :
    HomologicalComplex.homologyπ
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K) q ≫ sectionsHomology K q =
      sectionsCycles K q ≫ (moduleSectionsAsAbelianFunctor Y ⊤).map (K.homologyπ q) :=
  ShortComplex.π_descHomology _ _ _

/-- In degree zero the quotient comparison is already invertible for every
nonnegative complex: there are no incoming boundaries. No Leray vanishing is needed. -/
theorem sectionsHomology_zero_isIso (K : CochainComplex Y.Modules ℕ) :
    IsIso (sectionsHomology K 0) := by
  letI : IsIso (sectionsCycles K 0) := (sectionsCyclesIso K 0).isIso_hom
  haveI : IsIso (HomologicalComplex.homologyπ
      (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K) 0 ≫ sectionsHomology K 0) := by
    rw [homologyπ_sectionsHomology]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (HomologicalComplex.homologyπ
      (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K) 0) (sectionsHomology K 0)

/-- The kernel comparison commutes with cochain maps. -/
@[reassoc]
theorem sectionsCycles_naturality {K L : CochainComplex Y.Modules ℕ}
    (a : K ⟶ L) (q : ℕ) :
    HomologicalComplex.cyclesMap
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).map a) q ≫ sectionsCycles L q =
      sectionsCycles K q ≫ (moduleSectionsAsAbelianFunctor Y ⊤).map
        (HomologicalComplex.cyclesMap a q) := by
  apply (cancel_mono ((moduleSectionsAsAbelianFunctor Y ⊤).map (L.iCycles q))).mp
  rw [Category.assoc, sectionsCycles_i, HomologicalComplex.cyclesMap_i]
  rw [Category.assoc, ← (moduleSectionsAsAbelianFunctor Y ⊤).map_comp,
    HomologicalComplex.cyclesMap_i, (moduleSectionsAsAbelianFunctor Y ⊤).map_comp]
  erw [sectionsCycles_i_assoc]
  rfl

/-- The quotient comparison commutes with cochain maps. -/
@[reassoc]
theorem sectionsHomology_naturality {K L : CochainComplex Y.Modules ℕ}
    (a : K ⟶ L) (q : ℕ) :
    HomologicalComplex.homologyMap
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).map a) q ≫ sectionsHomology L q =
      sectionsHomology K q ≫ (moduleSectionsAsAbelianFunctor Y ⊤).map
        (HomologicalComplex.homologyMap a q) := by
  apply (cancel_epi (HomologicalComplex.homologyπ
    (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K) q)).mp
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_sectionsHomology, homologyπ_sectionsHomology_assoc,
    ← Category.assoc, sectionsCycles_naturality]
  change sectionsCycles K q ≫ (moduleSectionsAsAbelianFunctor Y ⊤).map
      (HomologicalComplex.cyclesMap a q ≫ L.homologyπ q) =
    sectionsCycles K q ≫ (moduleSectionsAsAbelianFunctor Y ⊤).map (K.homologyπ q) ≫
      (moduleSectionsAsAbelianFunctor Y ⊤).map (HomologicalComplex.homologyMap a q)
  rw [← (moduleSectionsAsAbelianFunctor Y ⊤).map_comp,
    HomologicalComplex.homologyπ_naturality]


/-- The actual pushforward complex of the selected module injective resolution. -/
abbrev pushforwardResolution (f : X ⟶ Y) (F : X.Modules) : CochainComplex Y.Modules ℕ :=
  ((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex

/-- On underlying additive groups, global sections before and after pushforward
are identified by restriction along the equality `f⁻¹(⊤) = ⊤`. -/
def globalSectionsPushforwardIso (f : X ⟶ Y) :
    moduleSectionsAsAbelianFunctor X ⊤ ≅
      pushforward f ⋙ moduleSectionsAsAbelianFunctor Y ⊤ :=
  NatIso.ofComponents
    (fun F => ((moduleUnderlyingSheaf X).obj F).obj.mapIso
      (eqToIso (show preimageOpen f ⊤ = ⊤ by ext; simp)).op)
    (by intro F G a; exact (((moduleUnderlyingSheaf X).map a).hom.naturality _).symm)

/-- The degreewise sections identity on complexes, including composition of the
pushforward and sections functors. -/
def sourceComplexIso (f : X ⟶ Y) :
    (moduleSectionsAsAbelianFunctor X ⊤).mapHomologicalComplex (ComplexShape.up ℕ) ≅
      (pushforward f).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        (moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex (ComplexShape.up ℕ) :=
  NatIso.mapHomologicalComplex (globalSectionsPushforwardIso f) (ComplexShape.up ℕ) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl
      (pushforward f ⋙ moduleSectionsAsAbelianFunctor Y ⊤)) (ComplexShape.up ℕ)).symm

/-- Identify source ordinary cohomology with homology of sections of the
pushforward resolution, using the degreewise sections identity. -/
def sourceResolutionIso (f : X ⟶ Y) (F : X.Modules) (q : ℕ) :
    globalCohomology F q ≅
      (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (pushforwardResolution f F)).homology q :=
  ((ordinaryAbIso ⊤ q).app F).symm ≪≫ ordinaryAbResolutionIso ⊤ F q ≪≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) q).mapIso
      ((sourceComplexIso f).app (injectiveResolution F).cocomplex)

/-- The standard resolution model of the higher direct image, fixed in the
ringed-space module category so scheme clients use the same resolution instance. -/
def targetResolutionIso (f : X ⟶ Y) (F : X.Modules) (q : ℕ) :
    higherDirectImageModule f F q ≅ (pushforwardResolution f F).homology q :=
  (injectiveResolution F).isoRightDerivedObj (pushforward f) q

/-- The designated ordinary Leray comparison. Its forward map is the cycle
quotient of sections of `f_* I•`, transported by the standard resolution models. -/
def columnSectionsMap (f : X ⟶ Y) (F : X.Modules) (q : ℕ) :
    globalCohomology F q ⟶
      (moduleSectionsAsAbelianFunctor Y ⊤).obj (higherDirectImageModule f F q) :=
  (sourceResolutionIso f F q).hom ≫ sectionsHomology (pushforwardResolution f F) q ≫
    (moduleSectionsAsAbelianFunctor Y ⊤).map
      ((injectiveResolution F).isoRightDerivedObj (pushforward f) q).inv

/-- The forward comparison, computed on a cycle in the pushforward sections model. -/
@[reassoc]
theorem columnSectionsMap_cycles (f : X ⟶ Y) (F : X.Modules) (q : ℕ) :
    HomologicalComplex.homologyπ
        (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (pushforwardResolution f F)) q ≫
        (sourceResolutionIso f F q).inv ≫ columnSectionsMap f F q =
      sectionsCycles (pushforwardResolution f F) q ≫
        (moduleSectionsAsAbelianFunctor Y ⊤).map
          ((pushforwardResolution f F).homologyπ q) ≫
        (moduleSectionsAsAbelianFunctor Y ⊤).map
          ((injectiveResolution F).isoRightDerivedObj (pushforward f) q).inv := by
  simp [columnSectionsMap]

/-- The source model comparison is natural along the actual comparison map
between the selected injective resolutions. -/
@[reassoc]
theorem sourceResolutionIso_naturality (f : X ⟶ Y) {F G : X.Modules}
    (a : F ⟶ G) (q : ℕ) :
    (cohomologyFunctor ⊤ q).map a ≫ (sourceResolutionIso f G q).hom =
      (sourceResolutionIso f F q).hom ≫
        HomologicalComplex.homologyMap
          (((moduleSectionsAsAbelianFunctor Y ⊤).mapHomologicalComplex
            (ComplexShape.up ℕ)).map
              (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map
                (InjectiveResolution.desc a (injectiveResolution G)
                  (injectiveResolution F)))) q := by
  let b := InjectiveResolution.desc a (injectiveResolution G) (injectiveResolution F)
  have hb : (injectiveResolution F).ι.f 0 ≫ b.f 0 =
      a ≫ (injectiveResolution G).ι.f 0 := by simp [b]
  simp only [sourceResolutionIso, ordinaryAbResolutionIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  erw [(ordinaryAbIso ⊤ q).inv.naturality_assoc a,
    InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc a
      (injectiveResolution F) (injectiveResolution G) b hb
        (moduleSectionsAsAbelianFunctor X ⊤) q]
  have hn := congrArg ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
    (ComplexShape.up ℕ) q).map) ((sourceComplexIso f).hom.naturality b)
  simpa only [Functor.map_comp, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyMap_comp, Iso.app_hom, Iso.app_inv, Category.assoc, b] using
    congrArg (fun t => (ordinaryAbIso ⊤ q).inv.app F ≫
      ((injectiveResolution F).isoRightDerivedObj
        (moduleSectionsAsAbelianFunctor X ⊤) q).hom ≫ t) hn


/-- Naturality of the designated Leray map in the coefficient module. -/
@[reassoc]
theorem columnSectionsMap_naturality (f : X ⟶ Y) {F G : X.Modules}
    (a : F ⟶ G) (q : ℕ) :
    (cohomologyFunctor ⊤ q).map a ≫ columnSectionsMap f G q =
      columnSectionsMap f F q ≫
        (moduleSectionsAsAbelianFunctor Y ⊤).map (higherDirectImageModuleMap f a q) := by
  let b := InjectiveResolution.desc a (injectiveResolution G) (injectiveResolution F)
  have hb : (injectiveResolution F).ι.f 0 ≫ b.f 0 =
      a ≫ (injectiveResolution G).ι.f 0 := by simp [b]
  simp only [columnSectionsMap, Category.assoc]
  erw [sourceResolutionIso_naturality_assoc]
  erw [Category.assoc, sectionsHomology_naturality_assoc]
  have hn := congrArg (moduleSectionsAsAbelianFunctor Y ⊤).map
    (InjectiveResolution.isoRightDerivedObj_inv_naturality a
      (injectiveResolution F) (injectiveResolution G) b hb (pushforward f) q).symm
  simpa only [Functor.map_comp, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    sourceResolutionIso, ordinaryAbResolutionIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, pushforwardResolution,
    higherDirectImageModuleMap, higherDirectImageModuleFunctor, Category.assoc, b] using
    congrArg (fun t => (sourceResolutionIso f F q).hom ≫
      sectionsHomology (pushforwardResolution f F) q ≫ t) hn


/-- Degree-zero invertibility of the fixed map does not require affine,
quasicoherent, or positive-cohomology vanishing hypotheses. -/
theorem columnSectionsMap_zero_isIso (f : X ⟶ Y) (F : X.Modules) :
    IsIso (columnSectionsMap f F 0) := by
  letI := sectionsHomology_zero_isIso (pushforwardResolution f F)
  unfold columnSectionsMap
  infer_instance

/-- In degree zero the designated map extends the identity on global sections,
with `R⁰f_*` identified by the ordinary right-derived augmentation. -/
theorem columnSectionsMap_zero (f : X ⟶ Y) (F : X.Modules) :
    columnSectionsMap f F 0 =
      (degreeZeroIso F ⊤).hom ≫ (globalSectionsPushforwardIso f).hom.app F ≫
        (moduleSectionsAsAbelianFunctor Y ⊤).map
          ((pushforward f).toRightDerivedZero.app F) := sorry

end

/-- The fixed comparison is invertible under single-column Leray vanishing.
The remaining proof obligation is acyclic dimension shifting for `f_* I•`;
this theorem provides only the inverse of the already constructed map. -/
theorem columnSectionsMap_isIso (f : X ⟶ Y) (F : X.Modules)
    (hHp : ∀ j p : ℕ, 0 < p →
      IsZero (globalCohomology (higherDirectImageModule f F j) p)) (q : ℕ) :
    IsIso (columnSectionsMap f F q) := by
  cases q with
  | zero => exact columnSectionsMap_zero_isIso f F
  | succ q => sorry

/-- The unique inverse of the designated cycle-quotient comparison. -/
def columnSectionsIso (f : X ⟶ Y) (F : X.Modules)
    (hHp : ∀ j p : ℕ, 0 < p →
      IsZero (globalCohomology (higherDirectImageModule f F j) p)) (q : ℕ) :
    globalCohomology F q ≅
      (moduleSectionsAsAbelianFunctor Y ⊤).obj (higherDirectImageModule f F q) := by
  letI := columnSectionsMap_isIso f F hHp q
  exact asIso (columnSectionsMap f F q)

@[simp]
theorem columnSectionsIso_hom (f : X ⟶ Y) (F : X.Modules)
    (hHp : ∀ j p : ℕ, 0 < p →
      IsZero (globalCohomology (higherDirectImageModule f F j) p)) (q : ℕ) :
    (columnSectionsIso f F hHp q).hom = columnSectionsMap f F q := rfl


end AlgebraicGeometry.RingedSpace.ModuleLeray.Degeneration
