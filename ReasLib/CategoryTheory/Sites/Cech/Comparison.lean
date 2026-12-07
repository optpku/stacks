module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat.Homology
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Cech.Sheaf
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Cech.Total
public import ReasLib.CategoryTheory.Sites.Cech.Refinement
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Cech-to-site cohomology comparisons

The primary datum is one natural transformation of bounded-below derived-category-valued
coefficient functors.  Its source homology identification is canonical; a degree system requires the
target identifications to respect the actual augmented total-complex diagram in every degree.  Keeping one derived morphism in the
public bundle prevents unrelated maps in different degrees from being mistaken for one comparison.

`Canonical.stage` constructs the stage map directly from the Čech augmentation and an injective
resolution, with the existing Hom-complex/Ext target. The supplied-data API remains available.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w} [HasFiniteProducts (Over U)]
variable [HasProducts AddCommGrpCat.{v}]
variable [HasWeakSheafify J AddCommGrpCat.{v}]
variable [HasSheafify J AddCommGrpCat.{v}]
variable
  [(siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus.comp
      DerivedCategory.Plus.Qh |>.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))]

/-- The nonnegative Cech complex, extended by zero and localized in
`D⁺(AddCommGrpCat)`, functorially in the coefficient sheaf. -/
@[stacks 03AX "derived Cech source"]
abbrev derivedSource (J : GrothendieckTopology C) (U : C)
    [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U)
    [HasProducts AddCommGrpCat.{v}] :
    Sheaf J AddCommGrpCat.{v} ⥤ DerivedCategory.Plus AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙
    cechComplexOnPresheaves U family ⋙
    CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙
    DerivedCategory.Plus.Q

/-- Derived sections over `U`, restricted to coefficient sheaves placed in degree zero. -/
@[stacks 03AX "derived site-cohomology target"]
abbrev derivedTarget (J : GrothendieckTopology C) (U : C)
    [HasWeakSheafify J AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [Functor.HasRightDerivedFunctor
      ((siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh)
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))] :
    Sheaf J AddCommGrpCat.{v} ⥤ DerivedCategory.Plus AddCommGrpCat.{v} :=
  sheafToBoundedBelowDerivedSectionsFunctor J U

namespace Canonical

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open ComplexShape

omit [HasFiniteProducts (Over U)] in
/-- The presheaf resolution used in the augmented Čech double complex. -/
abbrev presheafResolution {F : Sheaf J AddCommGrpCat.{v}} (I : InjectiveResolution F) :
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℕ :=
  ((sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex (up ℕ)).obj I.cocomplex

omit [HasFiniteProducts (Over U)] in
/-- The actual map `Γ(U,I) → Tot Čech(I)` from the Čech augmentation. -/
def alpha (family : ι → Over U) [HasIteratedFiberProducts family] {F : Sheaf J AddCommGrpCat.{v}}
    (I : InjectiveResolution F) :
    ((siteAbelianSectionsFunctor J U).mapHomologicalComplex (up ℕ)).obj I.cocomplex ⟶
      Total.Augmentation.total family (presheafResolution I) :=
  ((NatIso.mapHomologicalComplex
    (sheafSectionsNatIsoEvaluation (J := J) (A := AddCommGrpCat.{v}) (X := U))
    (up ℕ)).app I.cocomplex).hom ≫
      Total.Augmentation.alpha family (presheafResolution I)

omit [HasFiniteProducts (Over U)] in
/-- The actual map `Čech(F) → Tot Čech(I)` induced by `F → I⁰`. -/
def beta (family : ι → Over U) [HasIteratedFiberProducts family] {F : Sheaf J AddCommGrpCat.{v}}
    (I : InjectiveResolution F) :
    (Total.Augmentation.cochain family).obj F.obj ⟶
      Total.Augmentation.total family (presheafResolution I) :=
  Total.Augmentation.beta family (presheafResolution I) (I.ι.f 0).hom (by
    change (I.ι.f 0).hom ≫ (I.cocomplex.d 0 1).hom = 0
    exact congrArg (fun f ↦ f.hom) I.ι_f_zero_comp_complex_d)

omit [HasFiniteProducts (Over U)] in
/-- The fixed target identification is induced by the right-derived unit on the actual
injective resolution. All inverses are justified by Mathlib's injective computation. -/
def targetResolutionIso [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
    {F : Sheaf J AddCommGrpCat.{v}} (I : InjectiveResolution F) :
    (derivedTarget J U).obj F ≅
      (CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙ DerivedCategory.Plus.Q).obj
        (((siteAbelianSectionsFunctor J U).mapHomologicalComplex (up ℕ)).obj I.cocomplex) := by
  let S := siteAbelianSectionsFunctor J U
  let K : CochainComplex.Plus (Sheaf J AddCommGrpCat.{v}) :=
    (CochainComplex.Plus.extendNat _).obj I.cocomplex
  let k : (DerivedCategory.Plus.singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj F ⟶
      DerivedCategory.Plus.Q.obj K :=
    ObjectProperty.homMk (DerivedCategory.Q.map I.ι')
  letI : IsIso (DerivedCategory.Plus.ι.map k) := by
    change IsIso (DerivedCategory.Q.map I.ι')
    infer_instance
  letI : IsIso k := isIso_of_reflects_iso k DerivedCategory.Plus.ι
  let η := (S.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))
  let hK := (HomotopyCategory.Plus.quotient _).obj K
  letI : ∀ n : ℤ, Injective (hK.obj.as.X n) := fun n ↦
    inferInstanceAs (Injective (I.cochainComplex.X n))
  letI : IsIso (η.app hK) := by infer_instance
  let e : DerivedCategory.Plus.Q.obj (S.mapCochainComplexPlus.obj K) ≅
      DerivedCategory.Plus.Qh.obj (S.mapHomotopyCategoryPlus.obj hK) :=
    DerivedCategory.Plus.Qh.mapIso
      ((HomotopyCategory.plus AddCommGrpCat.{v}).isoMk
        ((S.mapHomotopyCategoryFactors (up ℤ)).app I.cochainComplex).symm)
  exact asIso ((siteAbelianSectionsBoundedBelowDerived J U).map k) ≪≫
    (asIso (η.app hK)).symm ≪≫ e.symm ≪≫
    (DerivedCategory.Plus.Q.mapIso
      (CochainComplex.Plus.mapExtendNatIsoApp S I.cocomplex)).symm

end Canonical

namespace FixedTarget

/-- The Čech cochain functor using only the products of tuples in the selected family.
This is the `familyCech` construction, with an arbitrary additive coefficient universe. -/
abbrev cochainOnPresheaves (U : C) {ι : Type w} (family : ι → Over U)
    [HasIteratedFiberProducts family] {A : Type*} [Category A]
    [Preadditive A] [HasProducts.{w} A] :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ :=
  restrictPresheafToOver U ⋙ FormalCoproduct.cochainComplexFunctor (familyCech family)

/-- The selected-cover Čech complex in the bounded-below derived category, natural in
coefficients. No products of unrelated objects in `Over U` are used. -/
@[stacks 03AX "fixed-target derived Cech source"]
abbrev derivedSource (J : GrothendieckTopology C) (U : C)
    {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    [HasProducts AddCommGrpCat.{v}] :
    Sheaf J AddCommGrpCat.{v} ⥤ DerivedCategory.Plus AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙ cochainOnPresheaves U family ⋙
    CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙ DerivedCategory.Plus.Q

/-- Čech cohomology on sheaves for a selected family with its iterated fibre products. -/
abbrev cohomologyOnSheaves (J : GrothendieckTopology C) {U : C}
    {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    [HasProducts AddCommGrpCat.{v}] (p : ℕ) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙ cochainOnPresheaves U family ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℕ) p

/-- A coefficient-natural derived arrow characterized by the actual augmented diagram.
Only the selected family's iterated fibre products are required. -/
@[stacks 03AX "fixed-target derived Cech-to-site comparison"]
structure DerivedComparison (J : GrothendieckTopology C) (U : C)
    {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    [HasProducts AddCommGrpCat.{v}]
    [HasWeakSheafify J AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [(siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus.comp
        DerivedCategory.Plus.Qh |>.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))] where
  /-- The comparison, natural in the coefficient sheaf. -/
  hom : derivedSource J U family ⟶ Cech.derivedTarget J U
  /-- Its degree-zero homology component is invertible. -/
  homologyZero_isIso (F : Sheaf J AddCommGrpCat.{v}) :
    IsIso ((Functor.whiskerRight hom
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} 0)).app F)
  /-- Enough injectives makes the resolution diagram available for every coefficient. -/
  enoughInjectives : EnoughInjectives (Sheaf J AddCommGrpCat.{v})
  /-- The derived arrow is the actual span `β · α⁻¹`, using the standard derived unit
  to identify the target. This equality fixes all degrees at once. -/
  augmentation_fac : letI := enoughInjectives
    ∀ (F : Sheaf J AddCommGrpCat.{v}) (I : InjectiveResolution F),
      hom.app F ≫ (Canonical.targetResolutionIso I).hom ≫
        (CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙ DerivedCategory.Plus.Q).map
          (Canonical.alpha family I) =
        (CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙ DerivedCategory.Plus.Q).map
          (Canonical.beta family I)

omit [HasFiniteProducts (Over U)] in
/-- 03AX for a selected covering family. The source-category limit requirement concerns only
its iterated fibre products. -/
@[stacks 03AX "existence of a fixed-target derived Cech-to-site comparison"]
theorem derivedComparison_nonempty (family : ι → Over U)
    [HasIteratedFiberProducts family] (hfamily : (J.over U).CoversTop family) :
    Nonempty (DerivedComparison J U family) := sorry

/-- Homology of the selected-cover derived source is its ordinary Čech cohomology functor. -/
noncomputable def derivedSourceHomologyIso (family : ι → Over U)
    [HasIteratedFiberProducts family] (p : ℕ) :
    derivedSource J U family ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ) ≅
      cohomologyOnSheaves J family p :=
  Functor.isoWhiskerLeft
    (sheafToPresheaf J AddCommGrpCat.{v} ⋙ cochainOnPresheaves U family)
    (CochainComplex.Plus.extendNatDerivedHomologyIso AddCommGrpCat.{v} p)

namespace DerivedComparison

/-- The comparison in any degree is induced by the same natural derived morphism. -/
noncomputable def homology {family : ι → Over U} [HasIteratedFiberProducts family]
    (alpha : DerivedComparison J U family) (n : ℤ) :
    derivedSource J U family ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} n ⟶
      Cech.derivedTarget J U ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} n :=
  Functor.whiskerRight alpha.hom
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} n)

omit [HasFiniteProducts (Over U)] in
/-- A supplied target identification must be the standard identification computed by the
right-derived unit and the Hom-complex/Ext comparison, on every injective resolution. -/
def IsTargetIdentification [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    {family : ι → Over U} [HasIteratedFiberProducts family]
    (alpha : DerivedComparison J U family) (p : ℕ)
    (targetIso : Cech.derivedTarget J U ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ) ≅
      Sheaf.cohomologyPresheafFunctor J p ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)) : Prop :=
  letI := alpha.enoughInjectives
  ∀ (F : Sheaf J AddCommGrpCat.{v}) (I : InjectiveResolution F),
    targetIso.hom.app F ≫
        (Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F p).inv ≫
        (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom =
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ)).map
          (Canonical.targetResolutionIso I).hom ≫
        (CochainComplex.Plus.extendNatDerivedHomologyIso AddCommGrpCat.{v} p).hom.app
          (((siteAbelianSectionsFunctor J U).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex)

/-- Apply the canonical source identification and a normalized target identification to the
selected-cover derived map. The result is natural in coefficients. -/
noncomputable def degreeComparison [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    {family : ι → Over U} [HasIteratedFiberProducts family]
    (alpha : DerivedComparison J U family) (p : ℕ)
    (targetIso : Cech.derivedTarget J U ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ) ≅
      Sheaf.cohomologyPresheafFunctor J p ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U))
    (_htarget : alpha.IsTargetIdentification p targetIso) :
    cohomologyOnSheaves J family p ⟶
      Sheaf.cohomologyPresheafFunctor J p ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U) :=
  (derivedSourceHomologyIso (J := J) family p).inv ≫
    alpha.homology (p : ℤ) ≫ targetIso.hom

omit [HasFiniteProducts (Over U)] in
/-- In degree zero the induced selected-cover comparison is an isomorphism. -/
theorem degreeComparison_zero_isIso_app [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    {family : ι → Over U} [HasIteratedFiberProducts family]
    (alpha : DerivedComparison J U family)
    (targetIso : Cech.derivedTarget J U ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (0 : ℤ) ≅
      Sheaf.cohomologyPresheafFunctor J 0 ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U))
    (htarget : alpha.IsTargetIdentification 0 targetIso)
    (F : Sheaf J AddCommGrpCat.{v}) :
    IsIso ((alpha.degreeComparison 0 targetIso htarget).app F) := by
  letI := alpha.homologyZero_isIso F
  dsimp [degreeComparison, homology]
  infer_instance

end DerivedComparison

end FixedTarget

/-- A Čech-to-site comparison is a coefficient-natural derived arrow satisfying the actual
augmented total-complex diagram with the canonical injective-resolution target identification. -/
@[stacks 03AX "derived Cech-to-site comparison"]
structure DerivedComparison (J : GrothendieckTopology C) (U : C)
    [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U)
    [HasProducts AddCommGrpCat.{v}]
    [HasWeakSheafify J AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [(siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus.comp
        DerivedCategory.Plus.Qh |>.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))] where
  /-- The comparison, natural in the coefficient sheaf. -/
  hom : derivedSource J U family ⟶ derivedTarget J U
  /-- The induced degree-zero comparison is an isomorphism. -/
  homologyZero_isIso (F : Sheaf J AddCommGrpCat.{v}) :
    IsIso ((Functor.whiskerRight hom
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} 0)).app F)
  /-- Enough injectives makes the resolution diagram available for every coefficient. -/
  enoughInjectives : EnoughInjectives (Sheaf J AddCommGrpCat.{v})
  /-- The derived arrow is the actual span `β · α⁻¹`, using the standard derived unit
  to identify the target. This equality fixes all degrees at once. -/
  augmentation_fac : letI := enoughInjectives
    ∀ (F : Sheaf J AddCommGrpCat.{v}) (I : InjectiveResolution F),
      hom.app F ≫ (Canonical.targetResolutionIso I).hom ≫
        (CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙ DerivedCategory.Plus.Q).map
          (Canonical.alpha family I) =
        (CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙ DerivedCategory.Plus.Q).map
          (Canonical.beta family I)

/-- Lemma 21.10.3 (03AX): a covering family admits a Cech-to-site comparison natural in
abelian-sheaf coefficients. -/
@[stacks 03AX "existence of a derived Cech-to-site comparison"]
theorem derivedComparison_nonempty (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family) :
    Nonempty (DerivedComparison J U family) := by
  obtain ⟨alpha⟩ := FixedTarget.derivedComparison_nonempty family hfamily
  exact ⟨{ hom := alpha.hom
           homologyZero_isIso := alpha.homologyZero_isIso
           enoughInjectives := alpha.enoughInjectives
           augmentation_fac := alpha.augmentation_fac }⟩

namespace DerivedComparison

/-- Forget the ambient slice products; the derived arrow and its augmentation equation
are unchanged. -/
def toFixedTarget {family : ι → Over U} (alpha : DerivedComparison J U family) :
    FixedTarget.DerivedComparison J U family where
  hom := alpha.hom
  homologyZero_isIso := alpha.homologyZero_isIso
  enoughInjectives := alpha.enoughInjectives
  augmentation_fac := alpha.augmentation_fac

/-- Applying degree-`n` homology to a derived comparison gives a natural transformation of
coefficient functors. -/
noncomputable def homology {family : ι → Over U}
    (alpha : DerivedComparison J U family) (n : ℤ) :
    derivedSource J U family ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} n ⟶
      derivedTarget J U ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} n :=
  Functor.whiskerRight alpha.hom
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} n)

end DerivedComparison

/-- In nonnegative degree, homology of the derived Cech source canonically recovers the ordinary
Cech cohomology functor on sheaves. -/
@[stacks 03AX "homology of the derived Cech source"]
noncomputable def derivedSourceHomologyIso (family : ι → Over U) (p : ℕ) :
    derivedSource J U family ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ) ≅
      cechCohomologyOnSheaves J family p :=
  Functor.isoWhiskerLeft
    (sheafToPresheaf J AddCommGrpCat.{v} ⋙ cechComplexOnPresheaves U family)
    (CochainComplex.Plus.extendNatDerivedHomologyIso AddCommGrpCat.{v} p)

omit [HasFiniteProducts (Over U)] [HasProducts AddCommGrpCat.{v}] in
/-- In nonnegative degree, homology of the derived target recovers objectwise site cohomology. -/
@[stacks 03AX "homology of the derived site-cohomology target"]
theorem derivedTarget_homology_isIsomorphic
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] (p : ℕ) :
    IsIsomorphic
      (derivedTarget J U ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ))
      (Sheaf.cohomologyPresheafFunctor J p ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)) := sorry

/-- A degree-`p` Cech-to-site comparison is a coefficient-natural morphism from ordinary Cech
cohomology to site cohomology over `U`. -/
@[stacks 03AX "degreewise Cech-to-site comparison"]
abbrev DegreeComparison (J : GrothendieckTopology C) (U : C)
    [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U)
    [HasProducts AddCommGrpCat.{v}]
    [HasWeakSheafify J AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] (p : ℕ) :=
  cechCohomologyOnSheaves J family p ⟶
    Sheaf.cohomologyPresheafFunctor J p ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)

namespace Canonical

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open ComplexShape

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w} [HasFiniteProducts (Over U)]
variable [HasProducts AddCommGrpCat.{v}]
variable [HasSheafify J AddCommGrpCat.{v}]

/-- The actual augmented sections map commutes with a map of resolutions. -/
@[reassoc]
theorem alpha_naturality (family : ι → Over U)
    {F G : Sheaf J AddCommGrpCat.{v}} (I : InjectiveResolution F)
    (I' : InjectiveResolution G) (φ : I.cocomplex ⟶ I'.cocomplex) :
    ((siteAbelianSectionsFunctor J U).mapHomologicalComplex (up ℕ)).map φ ≫
        alpha family I' =
      alpha family I ≫ Total.Augmentation.map family
        (((sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex (up ℕ)).map φ) := by
  let e := NatIso.mapHomologicalComplex
    (sheafSectionsNatIsoEvaluation (J := J) (A := AddCommGrpCat.{v}) (X := U)) (up ℕ)
  dsimp only [alpha]
  erw [← Category.assoc, e.hom.naturality φ, Category.assoc]
  change e.hom.app I.cocomplex ≫
      (((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)).mapHomologicalComplex (up ℕ)).map
        (((sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex (up ℕ)).map φ) ≫
      Total.Augmentation.alpha family (presheafResolution I') =
    (e.hom.app I.cocomplex ≫ Total.Augmentation.alpha family (presheafResolution I)) ≫ _
  rw [Total.Augmentation.alpha_naturality, Category.assoc]

/-- The actual Čech map commutes with an augmentation-preserving map of resolutions. -/
@[reassoc]
theorem beta_naturality (family : ι → Over U)
    {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G)
    (φ : I.cocomplex ⟶ I'.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ I'.ι.f 0) :
    (cechComplexOnPresheaves U family).map f.hom ≫ beta family I' =
      beta family I ≫ Total.Augmentation.map family
        (((sheafToPresheaf J AddCommGrpCat.{v}).mapHomologicalComplex (up ℕ)).map φ) := by
  exact Total.Augmentation.beta_naturality family _ f.hom _ _ _ _
    (congrArg (fun k ↦ k.hom) comm)

/-- For a covering family, injective Čech acyclicity makes the specified augmentation `α`
a quasi-isomorphism. This theorem concerns that fixed map, not the existence of a comparison. -/
theorem alpha_quasiIso (family : ι → Over U) (hfamily : (J.over U).CoversTop family)
    {F : Sheaf J AddCommGrpCat.{v}} (I : InjectiveResolution F) :
    QuasiIso (alpha family I) := sorry

variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]

/-- The stage map into the existing ordinary right-derived sections model, computed using any
injective resolution. The only inverse is that of the specified augmented map `Hᵖ(α)`. -/
def stageToRightDerived (family : ι → Over U) (hfamily : (J.over U).CoversTop family)
    {F : Sheaf J AddCommGrpCat.{v}} (I : InjectiveResolution F) (p : ℕ) :
    (cechCohomologyOnSheaves J family p).obj F ⟶
      ((siteAbelianSectionsFunctor J U).rightDerived p).obj F := by
  letI := alpha_quasiIso family hfamily I
  exact HomologicalComplex.homologyMap (beta family I) p ≫
    inv (HomologicalComplex.homologyMap (alpha family I) p) ≫
      (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).inv

/-- The stage map is characterized by the actual augmented total-complex diagram. -/
theorem stageToRightDerived_fac (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family) {F : Sheaf J AddCommGrpCat.{v}}
    (I : InjectiveResolution F) (p : ℕ) :
    stageToRightDerived family hfamily I p ≫
        (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom ≫
        HomologicalComplex.homologyMap (alpha family I) p =
      HomologicalComplex.homologyMap (beta family I) p := by
  letI := alpha_quasiIso family hfamily I
  simp only [stageToRightDerived, Category.assoc, Iso.inv_hom_id_assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- The augmented total-complex diagram determines the stage map uniquely. -/
theorem stageToRightDerived_unique (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family) {F : Sheaf J AddCommGrpCat.{v}}
    (I : InjectiveResolution F) (p : ℕ)
    (f : (cechCohomologyOnSheaves J family p).obj F ⟶
      ((siteAbelianSectionsFunctor J U).rightDerived p).obj F)
    (hf : f ≫ (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom ≫
      HomologicalComplex.homologyMap (alpha family I) p =
        HomologicalComplex.homologyMap (beta family I) p) :
    f = stageToRightDerived family hfamily I p := by
  letI := alpha_quasiIso family hfamily I
  rw [← cancel_mono (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom,
    ← cancel_mono (HomologicalComplex.homologyMap (alpha family I) p)]
  simpa only [Category.assoc] using
    hf.trans (stageToRightDerived_fac family hfamily I p).symm

/-- The stage into right-derived sections is natural for every augmentation-preserving
map of injective resolutions. -/
@[reassoc]
theorem stageToRightDerived_naturality (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family) {F G : Sheaf J AddCommGrpCat.{v}}
    (f : F ⟶ G) (I : InjectiveResolution F) (I' : InjectiveResolution G)
    (φ : I.cocomplex ⟶ I'.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ I'.ι.f 0) (p : ℕ) :
    (cechCohomologyOnSheaves J family p).map f ≫
        stageToRightDerived family hfamily I' p =
      stageToRightDerived family hfamily I p ≫
        ((siteAbelianSectionsFunctor J U).rightDerived p).map f := by
  have ha := congrArg (fun k ↦ HomologicalComplex.homologyMap k p)
    (alpha_naturality family I I' φ)
  have hb := congrArg (fun k ↦ HomologicalComplex.homologyMap k p)
    (beta_naturality family f I I' φ comm)
  simp only [HomologicalComplex.homologyMap_comp] at ha hb
  letI := alpha_quasiIso family hfamily I'
  rw [← cancel_mono (I'.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom,
    ← cancel_mono (HomologicalComplex.homologyMap (alpha family I') p)]
  simp only [Category.assoc, stageToRightDerived_fac]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc
    f I I' φ comm (siteAbelianSectionsFunctor J U) p]
  change HomologicalComplex.homologyMap ((cechComplexOnPresheaves U family).map f.hom) p ≫
      HomologicalComplex.homologyMap (beta family I') p =
    stageToRightDerived family hfamily I p ≫
      (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom ≫
      HomologicalComplex.homologyMap
        (((siteAbelianSectionsFunctor J U).mapHomologicalComplex (up ℕ)).map φ) p ≫
      HomologicalComplex.homologyMap (alpha family I') p
  rw [ha, hb, ← stageToRightDerived_fac family hfamily I p]
  simp only [Category.assoc]

/-- The construction is independent of the resolution used to compute the right-derived target.
In particular the chosen resolution below introduces no extra comparison datum. -/
theorem stageToRightDerived_independent (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family) {F : Sheaf J AddCommGrpCat.{v}}
    (I I' : InjectiveResolution F) (p : ℕ) :
    stageToRightDerived family hfamily I p = stageToRightDerived family hfamily I' p := by
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using
    (stageToRightDerived_naturality family hfamily (𝟙 F) I I'
      (InjectiveResolution.desc (𝟙 F) I' I)
      (InjectiveResolution.desc_commutes_zero (𝟙 F) I' I) p).symm

/-- The stage into right-derived sections respects the actual Čech refinement map. -/
@[reassoc]
theorem stageToRightDerived_refinement {κ : Type w}
    (family : ι → Over U) (refinement : κ → Over U)
    (hfamily : (J.over U).CoversTop family)
    (hrefinement : (J.over U).CoversTop refinement)
    (σ : (FormalCoproduct.mk κ refinement : FormalCoproduct (Over U)) ⟶
      (FormalCoproduct.mk ι family : FormalCoproduct (Over U)))
    {F : Sheaf J AddCommGrpCat.{v}} (I : InjectiveResolution F) (p : ℕ) :
    HomologicalComplex.homologyMap
        (cechComplexMapOfRefinement U family refinement σ F.obj) p ≫
      stageToRightDerived refinement hrefinement I p =
        stageToRightDerived family hfamily I p := by
  let t := Total.Augmentation.refinementMap family refinement σ (presheafResolution I)
  have ha : alpha family I ≫ t = alpha refinement I := by
    dsimp only [alpha, t]
    rw [Category.assoc, Total.Augmentation.alpha_refinement]
  have hb : cechComplexMapOfRefinement U family refinement σ F.obj ≫
      beta refinement I = beta family I ≫ t :=
    Total.Augmentation.beta_refinement family refinement σ _ _ _
  have haH := congrArg (fun k ↦ HomologicalComplex.homologyMap k p) ha
  have hbH := congrArg (fun k ↦ HomologicalComplex.homologyMap k p) hb
  simp only [HomologicalComplex.homologyMap_comp] at haH hbH
  letI := alpha_quasiIso refinement hrefinement I
  rw [← cancel_mono (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom,
    ← cancel_mono (HomologicalComplex.homologyMap (alpha refinement I) p)]
  simp only [Category.assoc, stageToRightDerived_fac]
  rw [← haH, hbH, ← stageToRightDerived_fac family hfamily I p]
  simp only [Category.assoc]

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- The canonical stage map to objectwise sheaf cohomology. It is `Hᵖ(β) Hᵖ(α)⁻¹`,
followed by the existing Hom-complex/Ext identification. There is no supplied comparison or
supplied target isomorphism, and no selection from an admitted comparison-existence theorem. -/
@[stacks 03AX "canonical augmented Cech-to-cohomology stage map"]
def stage (family : ι → Over U) (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{v}) (p : ℕ) :
    (cechCohomologyOnSheaves J family p).obj F ⟶ F.H' p U :=
  stageToRightDerived family hfamily (injectiveResolution F) p ≫
    (Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F p).hom

/-- Naturality in the coefficient sheaf of the canonical stage map. -/
@[reassoc]
theorem stage_naturality (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family) {F G : Sheaf J AddCommGrpCat.{v}}
    (f : F ⟶ G) (p : ℕ) :
    (cechCohomologyOnSheaves J family p).map f ≫ stage family hfamily G p =
      stage family hfamily F p ≫ ((Sheaf.cohomologyPresheafFunctor J p).map f).app (op U) := by
  dsimp only [stage]
  rw [← Category.assoc,
    stageToRightDerived_naturality family hfamily f (injectiveResolution F)
      (injectiveResolution G) (InjectiveResolution.desc f _ _)
      (InjectiveResolution.desc_commutes_zero f _ _) p,
    Category.assoc,
    Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime_naturality]
  simp only [Category.assoc]

/-- The canonical stage maps packaged as a coefficient-natural transformation. -/
def stageNatTrans (family : ι → Over U) (hfamily : (J.over U).CoversTop family) (p : ℕ) :
    cechCohomologyOnSheaves J family p ⟶
      Sheaf.cohomologyPresheafFunctor J p ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U) where
  app F := stage family hfamily F p
  naturality := fun _ _ f ↦ stage_naturality family hfamily f p

/-- The degree-zero map sends the Čech class of the restrictions of a section to that section's
standard degree-zero sheaf-cohomology class. This fixes the normalization, including its sign. -/
theorem stage_zero_normalization (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family) (F : Sheaf J AddCommGrpCat.{v}) :
    (sheafSectionsNatIsoEvaluation (J := J) (A := AddCommGrpCat.{v}) (X := U)).hom.app F ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
        (F.obj.obj (op U))).inv ≫
      HomologicalComplex.homologyMap (Total.Augmentation.augmentation family F.obj) 0 ≫
      stage family hfamily F 0 =
    (siteAbelianSectionsFunctor J U).toRightDerivedZero.app F ≫
      (Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F 0).hom := by
  let I := injectiveResolution F
  let S := siteAbelianSectionsFunctor J U
  let E := sheafSectionsNatIsoEvaluation (J := J) (A := AddCommGrpCat.{v}) (X := U)
  let K := (S.mapHomologicalComplex (up ℕ)).obj I.cocomplex
  let γ : (CochainComplex.single₀ AddCommGrpCat.{v}).obj (S.obj F) ⟶ K :=
    (CochainComplex.fromSingle₀Equiv K (S.obj F)).symm
      ⟨S.map (I.ι.f 0), by
        change S.map (I.ι.f 0) ≫ S.map (I.cocomplex.d 0 1) = 0
        rw [← S.map_comp, I.ι_f_zero_comp_complex_d, S.map_zero]⟩
  have hγ :
      (HomologicalComplex.singleObjHomologySelfIso (up ℕ) 0 (S.obj F)).inv ≫
          HomologicalComplex.homologyMap γ 0 =
        I.toRightDerivedZero' S ≫ (CochainComplex.isoHomologyπ₀ K).hom := by
    change _ = I.toRightDerivedZero' S ≫ K.homologyπ 0
    rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ,
      Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    congr 1
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
    change (HomologicalComplex.singleObjXSelf (up ℕ) 0 (S.obj F)).inv ≫ γ.f 0 =
      I.toRightDerivedZero' S ≫
        ((S.mapHomologicalComplex (up ℕ)).obj I.cocomplex).iCycles 0
    rw [InjectiveResolution.toRightDerivedZero'_comp_iCycles]
    change 𝟙 (S.obj F) ≫ γ.f 0 = S.map (I.ι.f 0)
    simp only [Category.id_comp, γ, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  have ht : (CochainComplex.single₀ AddCommGrpCat.{v}).map (E.hom.app F) ≫
      Total.Augmentation.augmentation family F.obj ≫ beta family I = γ ≫ alpha family I := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
      Total.Augmentation.augmentation_f_zero]
    change E.hom.app F ≫ Total.Augmentation.restriction family F.obj 0 ≫
        (((cechComplexOnPresheaves U family).map (I.ι.f 0).hom).f 0 ≫ _) =
      γ.f 0 ≫ E.hom.app (I.cocomplex.X 0) ≫
        Total.Augmentation.restriction family (I.cocomplex.X 0).obj 0 ≫ _
    rw [← Category.assoc (Total.Augmentation.restriction family F.obj 0)]
    erw [← Total.Augmentation.restriction_naturality]
    simp only [γ, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    have he : E.hom.app F ≫ (I.ι.f 0).hom.app (op U) =
        S.map (I.ι.f 0) ≫ E.hom.app (I.cocomplex.X 0) := by
      exact (E.hom.naturality (I.ι.f 0)).symm
    simpa only [Category.assoc] using congrArg
      (fun k ↦ k ≫ Total.Augmentation.restriction family (I.cocomplex.X 0).obj 0 ≫
        (Total.Augmentation.double family (presheafResolution I)).ιTotal (up ℕ) 0 0 0 rfl)
      he
  have hz : E.hom.app F ≫
      (HomologicalComplex.singleObjHomologySelfIso (up ℕ) 0 (F.obj.obj (op U))).inv ≫
      HomologicalComplex.homologyMap (Total.Augmentation.augmentation family F.obj) 0 ≫
      stageToRightDerived family hfamily I 0 = S.toRightDerivedZero.app F := by
    letI := alpha_quasiIso family hfamily I
    rw [← cancel_mono (I.isoRightDerivedObj S 0).hom,
      ← cancel_mono (HomologicalComplex.homologyMap (alpha family I) 0)]
    have hfac := stageToRightDerived_fac family hfamily I 0
    change stageToRightDerived family hfamily I 0 ≫
      (I.isoRightDerivedObj S 0).hom ≫ HomologicalComplex.homologyMap (alpha family I) 0 =
        HomologicalComplex.homologyMap (beta family I) 0 at hfac
    simp only [Category.assoc]
    rw [hfac]
    have hn := HomologicalComplex.singleObjHomologySelfIso_inv_naturality (up ℕ) 0
      (E.hom.app F)
    change (HomologicalComplex.singleObjHomologySelfIso (up ℕ) 0 (S.obj F)).inv ≫
        HomologicalComplex.homologyMap
          ((CochainComplex.single₀ AddCommGrpCat.{v}).map (E.hom.app F)) 0 =
      E.hom.app F ≫
        (HomologicalComplex.singleObjHomologySelfIso (up ℕ) 0 (F.obj.obj (op U))).inv at hn
    have htH := congrArg (fun k ↦ HomologicalComplex.homologyMap k 0) ht
    simp only [HomologicalComplex.homologyMap_comp] at htH
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← hn,
      Category.assoc, Category.assoc, htH,
      ← Category.assoc, hγ, I.toRightDerivedZero_eq S]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  dsimp only [stage]
  simpa only [Category.assoc] using congrArg
    (fun k ↦ k ≫
      (Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F 0).hom) hz

/-- Refinement acts by the actual Čech cochain refinement map; the target stage map is fixed.
No refinement-comparison data are required. -/
@[reassoc]
theorem stage_refinement {κ : Type w} (family : ι → Over U) (refinement : κ → Over U)
    (hfamily : (J.over U).CoversTop family)
    (hrefinement : (J.over U).CoversTop refinement)
    (σ : (FormalCoproduct.mk κ refinement : FormalCoproduct (Over U)) ⟶
      (FormalCoproduct.mk ι family : FormalCoproduct (Over U)))
    (F : Sheaf J AddCommGrpCat.{v}) (p : ℕ) :
    HomologicalComplex.homologyMap
        (cechComplexMapOfRefinement U family refinement σ F.obj) p ≫
      stage refinement hrefinement F p = stage family hfamily F p := by
  dsimp only [stage]
  rw [← Category.assoc, stageToRightDerived_refinement]

end Canonical

namespace DerivedComparison

/-- For a covering family the actual augmented diagram determines the derived
transformation uniquely, with its sign fixed by `β`. -/
theorem hom_unique (family : ι → Over U) (hfamily : (J.over U).CoversTop family)
    (a b : DerivedComparison J U family) : a.hom = b.hom := by
  letI := a.enoughInjectives
  apply NatTrans.ext
  funext F
  let I := injectiveResolution F
  let T := CochainComplex.Plus.extendNat AddCommGrpCat.{v} ⋙ DerivedCategory.Plus.Q
  letI := Canonical.alpha_quasiIso family hfamily I
  letI : IsIso (DerivedCategory.Plus.ι.map (T.map (Canonical.alpha family I))) := by
    change IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap (Canonical.alpha family I) ComplexShape.embeddingUpNat))
    infer_instance
  letI : IsIso (T.map (Canonical.alpha family I)) :=
    isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  apply (cancel_mono (Canonical.targetResolutionIso I).hom).mp
  apply (cancel_mono (T.map (Canonical.alpha family I))).mp
  simpa only [Category.assoc] using
    (a.augmentation_fac F I).trans (b.augmentation_fac F I).symm

/-- A supplied derived morphism and target identifications, anchored in every degree
by the actual augmented total-complex diagram. The source identification is canonical. -/
@[stacks 03AX "degreewise Cech-to-site comparison system"]
structure DegreeSystem (J : GrothendieckTopology C) (U : C)
    [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U)
    [HasProducts AddCommGrpCat.{v}]
    [HasWeakSheafify J AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [(siteAbelianSectionsFunctor J U).mapHomotopyCategoryPlus.comp
        DerivedCategory.Plus.Qh |>.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{v}))]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] where
  /-- The comparison in the bounded-below derived category. -/
  comparison : DerivedComparison J U family
  /-- Identification of derived-target homology with site cohomology over `U`. -/
  targetIso (p : ℕ) :
    derivedTarget J U ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ) ≅
      Sheaf.cohomologyPresheafFunctor J p ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)

  /-- The target identifications themselves are fixed by the standard right-derived unit,
  also away from the image of the Čech comparison. -/
  targetIso_normalization (p : ℕ) :
    comparison.toFixedTarget.IsTargetIdentification p (targetIso p)

  /-- A resolution model for computing the prescribed augmented diagram. -/
  resolutionModel : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})
  /-- The selected family is a covering. -/
  coversTop : (J.over U).CoversTop family
  /-- In every degree and every resolution, the supplied identifications carry the
  derived morphism to the actual augmented total-complex diagram `β = f α`. -/
  augmentation_fac : letI := resolutionModel
    ∀ (F : Sheaf J AddCommGrpCat.{v}) (p : ℕ) (I : InjectiveResolution F),
      (((derivedSourceHomologyIso (J := J) family p).inv ≫
          Functor.whiskerRight comparison.hom
            (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (p : ℤ)) ≫
          (targetIso p).hom).app F) ≫
        (Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F p).inv ≫
        (I.isoRightDerivedObj (siteAbelianSectionsFunctor J U) p).hom ≫
        HomologicalComplex.homologyMap (Canonical.alpha family I) p =
      HomologicalComplex.homologyMap (Canonical.beta family I) p

namespace DegreeSystem

/-- The ordinary degree-`p` comparison induced by a fixed derived comparison system. -/
noncomputable def degreeComparison [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    {family : ι → Over U} (S : DegreeSystem J U family) (p : ℕ) :
    DegreeComparison J U family p :=
  (derivedSourceHomologyIso (J := J) family p).inv ≫
    S.comparison.homology (p : ℤ) ≫
    (S.targetIso p).hom

/-- The degree-zero comparison of a normalized system is invertible at every coefficient sheaf. -/
theorem degreeComparison_zero_isIso_app [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    {family : ι → Over U} (S : DegreeSystem J U family)
    (F : Sheaf J AddCommGrpCat.{v}) :
    IsIso ((S.degreeComparison 0).app F) := by
  letI := S.comparison.homologyZero_isIso F
  change IsIso (((derivedSourceHomologyIso (J := J) family 0).app F).inv ≫
    (Functor.whiskerRight S.comparison.hom
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} 0)).app F ≫
    ((S.targetIso 0).app F).hom)
  infer_instance

end DegreeSystem

/-- A covering family admits one comparison system in all nonnegative degrees. -/
theorem degreeSystem_nonempty (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family)
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] :
    Nonempty (DegreeSystem J U family) := sorry

end DerivedComparison

/-- A comparison is the canonical augmented stage map for a covering family.
The existential resolution model keeps this predicate independent of a supplied model;
the stage construction is independent of the resolution used to compute it. -/
@[stacks 03AX "Cech-to-site comparison map"]
def IsComparison [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (family : ι → Over U) (p : ℕ) (F : Sheaf J AddCommGrpCat.{v})
    (f : (cechCohomologyOnSheaves J family p).obj F ⟶ F.H' p U) : Prop :=
  ∃ (resolutionModel : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})),
    letI := resolutionModel
    ∃ hfamily : (J.over U).CoversTop family, f = Canonical.stage family hfamily F p

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The component of a degreewise comparison is a Cech-to-site comparison map. -/
theorem DerivedComparison.DegreeSystem.isComparison
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    {family : ι → Over U} (S : DerivedComparison.DegreeSystem J U family) (p : ℕ)
    (F : Sheaf J AddCommGrpCat.{v}) :
    IsComparison family p F ((S.degreeComparison p).app F) := by
  letI := S.resolutionModel
  refine ⟨S.resolutionModel, S.coversTop, ?_⟩
  have h := Canonical.stageToRightDerived_unique family S.coversTop
    (injectiveResolution F) p
    ((S.degreeComparison p).app F ≫
      (Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F p).inv)
    (by simpa only [Category.assoc, DerivedComparison.DegreeSystem.degreeComparison,
      DerivedComparison.homology] using S.augmentation_fac F p (injectiveResolution F))
  rw [← cancel_mono
    (Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F p).inv]
  simpa only [Canonical.stage, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

/-- A covering family has a Cech-to-site comparison map in every nonnegative degree. -/
theorem comparison_exists (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family)
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (p : ℕ) (F : Sheaf J AddCommGrpCat.{v}) :
    ∃ f : (cechCohomologyOnSheaves J family p).obj F ⟶ F.H' p U,
      IsComparison family p F f := sorry

end CategoryTheory.Cech

