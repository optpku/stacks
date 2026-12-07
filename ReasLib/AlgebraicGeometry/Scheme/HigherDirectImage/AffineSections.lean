module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelianYoneda
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Leray.Degeneration

/-! # Ordinary affine-target Leray comparison

The ordinary comparison is fixed on the sections complex of an injective
resolution. Its invertibility over an affine target uses quasicoherence of
higher direct images and affine cohomology vanishing. The degree-zero sections
comparison and affine zero detection also give ordinary dimension bounds.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HigherDirectImage.AffineSections

/-- Ordinary cohomology over an affine target is degree-zero cohomology
of the higher direct image. Quasicoherence of every higher direct image is
supplied by the qcqs preservation theorem. -/
theorem comparison {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    IsIsomorphic
      (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊤)
      (((SheafOfModules.toSheaf S.ringCatSheaf).obj
        (higherDirectImageModule f.toShHom F q)).H' 0 ⊤) := by
  apply RingedSpace.ModuleLeray.Degeneration.column f.toShHom F
  intro j p hp
  exact Scheme.higherCohomology_isZero_of_isAffine
    (higherDirectImageModule f.toShHom F j) p hp

/-- Vanishing of source cohomology is equivalent to vanishing of degree-zero
cohomology of the corresponding higher direct image. This statement is purely
propositional and makes no choice of comparison data. -/
theorem isZero_degreeZero_iff {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    IsZero (((SheafOfModules.toSheaf S.ringCatSheaf).obj
        (higherDirectImageModule f.toShHom F q)).H' 0 ⊤) ↔
      IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊤) := by
  obtain ⟨e⟩ := comparison f F q
  exact ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- Degree-zero ordinary cohomology is the additive group of ordinary global
sections. This is the composite of `Ext⁰ = Hom` with the additive free-abelian
Yoneda/sheafification adjunction; no Leray isomorphism is chosen. -/
def degreeZeroSectionsIso {S : Scheme.{u}} (G : S.Modules) :
    (((SheafOfModules.toSheaf S.ringCatSheaf).obj G).H' 0 ⊤) ≅
      (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).obj G :=
  (Abelian.Ext.addEquiv₀.trans
    (GrothendieckTopology.FreeAbelianYoneda.homAddEquiv
      (_root_.Opens.grothendieckTopology S.carrier) ⊤
      ((SheafOfModules.toSheaf S.ringCatSheaf).obj G))).toAddCommGrpIso

/-- The forward comparison sends an Ext class to the section classified by its
corresponding morphism from the free abelian representable. -/
@[simp]
theorem degreeZeroSectionsIso_hom_apply {S : Scheme.{u}} (G : S.Modules)
    (x : ((SheafOfModules.toSheaf S.ringCatSheaf).obj G).H' 0 ⊤) :
    (degreeZeroSectionsIso G).hom x =
      GrothendieckTopology.FreeAbelianYoneda.homAddEquiv
        (_root_.Opens.grothendieckTopology S.carrier) ⊤
        ((SheafOfModules.toSheaf S.ringCatSheaf).obj G) (Abelian.Ext.addEquiv₀ x) := rfl

/-- The inverse represents the morphism classified by a section as an Ext⁰ class. -/
@[simp]
theorem degreeZeroSectionsIso_inv_apply {S : Scheme.{u}} (G : S.Modules)
    (s : (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).obj G) :
    (degreeZeroSectionsIso G).inv s =
      Abelian.Ext.mk₀ ((GrothendieckTopology.FreeAbelianYoneda.homAddEquiv
        (_root_.Opens.grothendieckTopology S.carrier) ⊤
        ((SheafOfModules.toSheaf S.ringCatSheaf).obj G)).symm s) := rfl

/-- The designated comparison in every nonnegative degree. The map itself is
defined for every scheme morphism and every module; affine qcqs hypotheses are
needed only for invertibility. -/
def comparisonMap {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (q : ℕ) :
    (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊤) ⟶
      (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).obj
        (higherDirectImageModule f.toShHom F q) :=
  RingedSpace.ModuleLeray.Degeneration.columnSectionsMap f.toShHom F q

/-- Naturality in all module coefficients, without quasicoherence restrictions. -/
@[reassoc]
theorem comparisonMap_naturality {X S : Scheme.{u}} (f : X ⟶ S)
    {F G : X.Modules} (a : F ⟶ G) (q : ℕ) :
    (RingedSpace.Module.Derived.Sections.Underlying.cohomologyFunctor
        (X := X.toRingedSpace) ⊤ q).map a ≫ comparisonMap f G q =
      comparisonMap f F q ≫
        (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).map
          (higherDirectImageModuleMap f.toShHom a q) :=
  RingedSpace.ModuleLeray.Degeneration.columnSectionsMap_naturality f.toShHom a q

/-- Invertibility is a property of the specified map. The vanishing hypothesis
is supplied by qcqs quasicoherence and affine target vanishing. -/
theorem comparisonMap_isIso {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) : IsIso (comparisonMap f F q) := by
  apply RingedSpace.ModuleLeray.Degeneration.columnSectionsMap_isIso f.toShHom F
  intro j p hp
  exact Scheme.higherCohomology_isZero_of_isAffine
    (higherDirectImageModule f.toShHom F j) p hp

/-- The affine-target isomorphism with the unique inverse of `comparisonMap`. -/
def sectionsComparisonIso {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊤) ≅
      (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).obj
        (higherDirectImageModule f.toShHom F q) := by
  letI := comparisonMap_isIso f F q
  exact asIso (comparisonMap f F q)

@[simp]
theorem sectionsComparisonIso_hom {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    (sectionsComparisonIso f F q).hom = comparisonMap f F q := rfl

/-- Forward computation on the pushforward resolution: the section of `R^qf_*`
is the image of the represented cycle under the cycle-sheaf homology quotient. -/
@[reassoc]
theorem comparisonMap_cycles {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (q : ℕ) :
    HomologicalComplex.homologyπ
        (((RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj
            (RingedSpace.ModuleLeray.Degeneration.pushforwardResolution f.toShHom F)) q ≫
      (RingedSpace.ModuleLeray.Degeneration.sourceResolutionIso f.toShHom F q).inv ≫
        comparisonMap f F q =
      RingedSpace.ModuleLeray.Degeneration.sectionsCycles
          (RingedSpace.ModuleLeray.Degeneration.pushforwardResolution f.toShHom F) q ≫
        (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).map
          ((RingedSpace.ModuleLeray.Degeneration.pushforwardResolution f.toShHom F).homologyπ q) ≫
        (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).map
          (RingedSpace.ModuleLeray.Degeneration.targetResolutionIso f.toShHom F q).inv :=
  RingedSpace.ModuleLeray.Degeneration.columnSectionsMap_cycles f.toShHom F q

/-- The zero-degree comparison agrees with the existing explicit `H′⁰ = Γ`
map and the augmentation identifying ordinary pushforward with `R⁰f_*`. -/
theorem comparisonMap_zero {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) :
    comparisonMap f F 0 =
      (degreeZeroSectionsIso F).hom ≫
        (RingedSpace.ModuleLeray.Degeneration.globalSectionsPushforwardIso f.toShHom).hom.app F ≫
        (RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).map
          ((pushforward f.toShHom).toRightDerivedZero.app F) :=
  RingedSpace.ModuleLeray.Degeneration.columnSectionsMap_zero f.toShHom F

/-- On an affine scheme, ordinary global sections detect the zero object among
quasi-coherent modules. The proof uses the proved tilde counit on the canonical
spectrum, including when the spectrum is empty. -/
theorem isZero_of_sections_isZero {S : Scheme.{u}} [IsAffine S]
    (G : S.Modules) [G.IsQuasicoherent]
    (h : IsZero ((RingedSpace.moduleSectionsAsAbelianFunctor
      S.toRingedSpace ⊤).obj G)) : IsZero G := by
  let N := G.restrict S.isoSpec.inv
  have hNsections : IsZero (AddCommGrpCat.of (N.val.obj (Opposite.op ⊤))) := by
    apply h.of_iso
    exact G.restrictAppIso S.isoSpec.inv ⊤ ≪≫
      (G.presheaf.mapIso (eqToIso (show S.isoSpec.inv ''ᵁ ⊤ = ⊤ by simp)).op).symm
  haveI : Subsingleton (moduleSpecΓFunctor.obj N) :=
    AddCommGrpCat.subsingleton_of_isZero hNsections
  have hN : IsZero N :=
    ((tilde.functor _).map_isZero
      (ModuleCat.isZero_of_subsingleton (moduleSpecΓFunctor.obj N))).of_iso
        (asIso N.fromTildeΓ).symm
  have hback := (Modules.restrictFunctor S.isoSpec.hom).map_isZero hN
  apply hback.of_iso
  exact (Modules.restrictFunctorId (X := S)).symm.app G ≪≫
    (Modules.restrictFunctorCongr S.isoSpec.hom_inv_id).symm.app G ≪≫
    (Modules.restrictFunctorComp S.isoSpec.hom S.isoSpec.inv).app G

/-- The ordinary sections version of the affine-target Leray comparison.
This is a proposition: it does not select a Leray comparison morphism. -/
theorem sections_isIsomorphic {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    IsIsomorphic
      (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊤)
      ((RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).obj
        (higherDirectImageModule f.toShHom F q)) := by
  obtain ⟨e⟩ := comparison f F q
  exact ⟨e ≪≫ degreeZeroSectionsIso _⟩

/-- On an affine target, vanishing source ordinary cohomology detects vanishing
of the higher direct image itself. Quasicoherence of that image comes from qcqs. -/
theorem isZero_higherDirectImage_iff {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    IsZero (higherDirectImageModule f.toShHom F q) ↔
      IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊤) := by
  obtain ⟨e⟩ := sections_isIsomorphic f F q
  constructor
  · intro h
    exact ((RingedSpace.moduleSectionsAsAbelianFunctor S.toRingedSpace ⊤).map_isZero h).of_iso e
  · intro h
    exact isZero_of_sections_isZero _ (h.of_iso e.symm)

/-- Source ordinary cohomology vanishing forces the higher direct image to be
zero, with no positivity restriction on the degree. -/
theorem isZero_higherDirectImage_of_cohomology_isZero
    {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ)
    (h : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊤)) :
    IsZero (higherDirectImageModule f.toShHom F q) :=
  (isZero_higherDirectImage_iff f F q).2 h

/-- A uniform higher-direct-image bound over an affine target gives the same
bound for the ordinary right-derived global sections functor on quasi-coherent
coefficients. The integral bound also covers degree zero and negative bounds. -/
theorem hasCohomologicalDimensionLEOn_of_uniform_vanishing
    {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S] (d : ℤ)
    (h : ∀ (q : ℕ), d < (q : ℤ) → ∀ (F : X.Modules), F.IsQuasicoherent →
      IsZero (higherDirectImageModule f.toShHom F q)) :
    (RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace ⊤).HasCohomologicalDimensionLEOn (SheafOfModules.isQuasicoherent X.ringCatSheaf) d := by
  intro q hq F hF
  letI := hF
  have hc := (isZero_higherDirectImage_iff f F q).1 (h q hq F hF)
  have hf := hc.of_iso (Modules.moduleCohomologyAtOpenForgetIso ⊤ F q)
  letI : Subsingleton (Modules.moduleCohomologyAtOpen ⊤ F q) :=
    AddCommGrpCat.subsingleton_of_isZero hf
  exact ModuleCat.isZero_of_subsingleton _

/-- The same uniform bound for ordinary additive global sections. This uses
only ordinary right derivation and the exact forgetful functor to abelian groups. -/
theorem hasCohomologicalDimensionLEOn_additive_of_uniform_vanishing
    {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S] (d : ℤ)
    (h : ∀ (q : ℕ), d < (q : ℤ) → ∀ (F : X.Modules), F.IsQuasicoherent →
      IsZero (higherDirectImageModule f.toShHom F q)) :
    (RingedSpace.moduleSectionsAsAbelianFunctor X.toRingedSpace ⊤).HasCohomologicalDimensionLEOn
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) d := by
  intro q hq F hF
  have hm := hasCohomologicalDimensionLEOn_of_uniform_vanishing f d h q hq hF
  exact ((forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊤))
    AddCommGrpCat).map_isZero hm).of_iso
      (Functor.RightDerived.postcompObjIso
        (RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace ⊤)
        (forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊤))
          AddCommGrpCat) q F)

end AlgebraicGeometry.Scheme.HigherDirectImage.AffineSections
