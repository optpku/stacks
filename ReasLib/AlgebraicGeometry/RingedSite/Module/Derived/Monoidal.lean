module

public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.TensorBifunctor

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat.Coproduct
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.TermwiseFlat
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The canonical derived tensor product on a commutative ringed site

This file assembles the K-flat localization model for derived module sheaves over a commutative
ring sheaf `O` on a site `J`. A general `RingedSite` has only a sheaf of possibly noncommutative
rings, so its module category does not carry this tensor product canonically. The public API is
therefore indexed by the canonical presentation `RingedSite.ofCommRingSheaf J O`.

The tensor construction keeps its three structural conditions explicit. K-flat localization
is proved from the canonical resolution owner below, without installing a global localization
instance; the smaller termwise-flat localization still has a deferred proof.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

set_option checkBinderAnnotations false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

namespace KFlat

/-- The condition that totalized tensoring over `O` descends from cochain complexes of module
sheaves to their homotopy category. -/
@[stacks 0FPT "commutative ringed-site homotopy tensor-descends condition"]
abbrev HomotopyTensorDescends : Prop :=
  HomotopyCategory.Koszul.TensorDescends
    (C := ringedSiteModuleCategory.{u, v, w, w} J O)

/-- The condition that tensoring K-flat homotopy objects over `O` preserves the restricted
quasi-isomorphisms. -/
@[stacks 0FPT "commutative ringed-site K-flat tensor-descends condition"]
abbrev TensorDescends [HomotopyTensorDescends O] : Prop :=
  HomotopyCategory.KFlat.TensorDescends
    (C := ringedSiteModuleCategory.{u, v, w, w} J O)

/-- The condition that K-flat homotopy objects over `O` localize to the derived category of
module sheaves. -/
@[stacks 0FPT "commutative ringed-site K-flat localization condition"]
abbrev IsLocalization : Prop :=
  @CategoryTheory.DerivedCategory.KFlat.IsLocalization
    (ringedSiteModuleCategory.{u, v, w, w} J O) _ _
    (moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)) _ _

/-- The canonical K-flat homotopy models of module sheaves present their derived category.
The generic localization proof uses right fractions; the geometric input is the existing
cell-replacement resolution owner. This theorem is not a global localization instance. -/
@[stacks 0FPT "canonical ringed-site K-flat localization"]
theorem localizationIsLocalization : IsLocalization O := by
  exact CategoryTheory.DerivedCategory.KFlat.localizationIsLocalization
    (C := ringedSiteModuleCategory.{u, v, w, w} J O)

namespace TermwiseFlat

/-- The canonical functor from K-flat, termwise-flat homotopy models of `O`-modules to their
derived category. -/
@[stacks 06YS "ringed-site good flat model localization"]
noncomputable abbrev localizationFunctor :
    HomotopyCategory.KFlat.TermwiseFlat
        (ringedSiteModuleCategory.{u, v, w, w} J O) ⥤
      ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O) :=
  @CategoryTheory.DerivedCategory.KFlat.TermwiseFlat.localizationFunctor
    (ringedSiteModuleCategory.{u, v, w, w} J O) _ _
    (moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)) _ _

/-- The good-flat-model localization agrees with inclusion in the homotopy category followed by
the standard localization of module complexes. -/
@[stacks 06YS "ringed-site good flat model localization comparison"]
noncomputable def localizationFunctorIso :
    localizationFunctor O ≅
      (HomotopyCategory.KFlat.termwiseFlat
        (ringedSiteModuleCategory.{u, v, w, w} J O)).ι ⋙
        moduleLocalization.{w} (RingedSite.ofCommRingSheaf J O) :=
  @CategoryTheory.DerivedCategory.KFlat.TermwiseFlat.localizationFunctorIso
    (ringedSiteModuleCategory.{u, v, w, w} J O) _ _
    (moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)) _ _

/-- The condition that good flat homotopy models of `O`-modules present their derived
category. -/
@[stacks 06YS "ringed-site good flat model localization condition"]
abbrev IsLocalization : Prop :=
  @CategoryTheory.DerivedCategory.KFlat.TermwiseFlat.IsLocalization
    (ringedSiteModuleCategory.{u, v, w, w} J O) _ _
    (moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)) _ _

/-- K-flat complexes of `O`-modules with flat terms form a localization model for the derived
category. This remains a theorem rather than an instance so its deferred proof cannot select
downstream localization data. -/
@[stacks 06YS "ringed-site good flat models present the derived category"]
theorem localizationIsLocalization : IsLocalization O := sorry

end TermwiseFlat

end KFlat

/-- The derived category of modules over `O` carries the tensor product obtained by localizing
K-flat complexes. -/
@[stacks 0FPT "derived tensor product", implicit_reducible]
noncomputable def monoidalCategory
    [KFlat.HomotopyTensorDescends O] [KFlat.TensorDescends O]
    [KFlat.IsLocalization O] :
    MonoidalCategory (ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O)) :=
  @CategoryTheory.DerivedCategory.KFlat.monoidalCategory
    (ringedSiteModuleCategory.{u, v, w, w} J O) _ _
    (moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)) _ _ _ _ _ _ _ _ _ _

/-- The K-flat derived tensor product of module sheaves over `O` is symmetric. -/
@[stacks 0FPT "symmetric derived tensor product", implicit_reducible]
noncomputable def symmetricCategory
    [KFlat.HomotopyTensorDescends O] [KFlat.TensorDescends O]
    [KFlat.IsLocalization O] :
    SymmetricCategory (ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O)) :=
  @CategoryTheory.DerivedCategory.KFlat.symmetricCategory
    (ringedSiteModuleCategory.{u, v, w, w} J O) _ _
    (moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)) _ _ _ _ _ _ _ _ _ _

section TensorCounit

variable [KFlat.HomotopyTensorDescends O]
variable [CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
  (C := ringedSiteModuleCategory.{u, v, w, w} J O)]

set_option backward.isDefEq.respectTransparency false in
/-- The tensor counit evaluated along two specified augmentations. In particular,
this computes the actual counit on any chosen pair of good K-flat representatives;
neither a replacement object nor an arbitrary comparison iso is selected here. -/
@[reassoc]
theorem tensorCounit_augmentation
    {P K Q L : ModuleHomotopy.{w} (RingedSite.ofCommRingSheaf J O)}
    (εP : P ⟶ K) (εQ : Q ⟶ L) :
    ((CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.localization
        (C := ringedSiteModuleCategory.{u, v, w, w} J O)) ⋙
      CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.functor).map
        ((Prod.mk εP εQ) : (P, Q) ⟶ (K, L)) ≫
      CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.counitApp K L =
    CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.counitApp P Q ≫
      CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor.map
        ((Prod.mk εP εQ) : (P, Q) ⟶ (K, L)) :=
  CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.counit.naturality
    ((Prod.mk εP εQ) : (P, Q) ⟶ (K, L))

end TensorCounit

section KFlatTensorModel

variable [KFlat.HomotopyTensorDescends O]
variable [KFlat.TensorDescends O]
variable [KFlat.IsLocalization O]
variable [CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
  (C := ringedSiteModuleCategory.{u, v, w, w} J O)]

attribute [local instance] monoidalCategory

noncomputable abbrev kFlatLocalization :
    HomotopyCategory.KFlat (ringedSiteModuleCategory.{u, v, w, w} J O) ⥤
      ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O) :=
  CategoryTheory.DerivedCategory.KFlat.localizationFunctor

noncomputable abbrev kFlatDerivedTensor :
    (HomotopyCategory.KFlat (ringedSiteModuleCategory.{u, v, w, w} J O) ×
      HomotopyCategory.KFlat (ringedSiteModuleCategory.{u, v, w, w} J O)) ⥤
        ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O) :=
  (kFlatLocalization O).prod (kFlatLocalization O) ⋙
    CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.functor

noncomputable abbrev kFlatTensorModel :
    (HomotopyCategory.KFlat (ringedSiteModuleCategory.{u, v, w, w} J O) ×
      HomotopyCategory.KFlat (ringedSiteModuleCategory.{u, v, w, w} J O)) ⥤
        ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O) :=
  MonoidalCategory.tensor
      (C := HomotopyCategory.KFlat
        (ringedSiteModuleCategory.{u, v, w, w} J O)) ⋙ kFlatLocalization O

noncomputable def kFlatCounitTransport
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    (kFlatDerivedTensor O).obj (P, Q) ⟶
      (kFlatLocalization O).obj P ⊗ (kFlatLocalization O).obj Q :=
  CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.counitApp P.obj Q.obj ≫
    (CategoryTheory.DerivedCategory.KFlat.mapTensorIso P Q).inv

@[simp]
theorem kFlatCounitTransport_eq
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    kFlatCounitTransport O P Q =
      CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.counitApp P.obj Q.obj ≫
        (CategoryTheory.DerivedCategory.KFlat.mapTensorIso P Q).inv := rfl

/-- The only deferred fact in the specified representative comparison: the actual derived
tensor counit is invertible on two K-flat inputs. -/
theorem kFlatCounit_isIso
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    IsIso (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.counitApp P.obj Q.obj) := by
  exact CategoryTheory.DerivedCategory.KFlat.counitApp_isIso_of_kFlat P Q

theorem kFlatCounitTransport_isIso
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    IsIso (kFlatCounitTransport O P Q) := by
  exact IsIso.comp_isIso'
    (kFlatCounit_isIso O P Q)
    (Iso.isIso_inv (CategoryTheory.DerivedCategory.KFlat.mapTensorIso P Q))

/-- The canonical comparison from the actual two-variable derived tensor to the tensor
constructed by `ModuleDerived.monoidalCategory`, on specified K-flat representatives. -/
noncomputable def kFlatTensorComparison
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    (kFlatDerivedTensor O).obj (P, Q) ≅
      (kFlatTensorModel O).obj (P, Q) := by
  letI := kFlatCounitTransport_isIso O P Q
  exact asIso (kFlatCounitTransport O P Q) ≪≫
    CategoryTheory.DerivedCategory.KFlat.mapTensorIso P Q

/-- The target of `kFlatTensorComparison` is the tensor of the canonical
`ModuleDerived.monoidalCategory`, rather than an independently chosen tensor model. -/
noncomputable def kFlatTensorModel_canonicalIso
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    (kFlatTensorModel O).obj (P, Q) ≅
      (kFlatLocalization O).obj P ⊗ (kFlatLocalization O).obj Q :=
  (CategoryTheory.DerivedCategory.KFlat.mapTensorIso P Q).symm

/-- The hom of the specified K-flat tensor comparison is the actual derived tensor counit,
followed by the canonical K-flat tensorator. -/
@[simp, reassoc]
theorem kFlatTensorComparison_hom
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    (kFlatTensorComparison O P Q).hom =
      kFlatCounitTransport O P Q ≫
        (CategoryTheory.DerivedCategory.KFlat.mapTensorIso P Q).hom := by
  letI := kFlatCounitTransport_isIso O P Q
  rfl

/-- Removing the canonical tensorator from the K-flat comparison recovers the actual
two-variable derived tensor counit. -/
@[simp, reassoc]
theorem kFlatTensorComparison_hom_counit
    (P Q : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)) :
    (kFlatTensorComparison O P Q).hom ≫
        (CategoryTheory.DerivedCategory.KFlat.mapTensorIso P Q).inv =
      kFlatCounitTransport O P Q := by
  letI := kFlatCounitTransport_isIso O P Q
  simp [kFlatTensorComparison, kFlatCounitTransport]

/-- The specified K-flat comparison is natural along the two augmentation maps. -/
@[reassoc]
theorem kFlatTensorComparison_naturality
    {P P' Q Q' : HomotopyCategory.KFlat
      (ringedSiteModuleCategory.{u, v, w, w} J O)}
    (f : P ⟶ P') (g : Q ⟶ Q') :
    (kFlatDerivedTensor O).map (Prod.mkHom f g) ≫
        (kFlatTensorComparison O P' Q').hom =
      (kFlatTensorComparison O P Q).hom ≫
        (kFlatTensorModel O).map (Prod.mkHom f g) := by
  simpa [kFlatDerivedTensor, kFlatTensorModel, kFlatLocalization,
    kFlatTensorComparison, kFlatCounitTransport,
    CategoryTheory.DerivedCategory.KFlat.comparisonApp,
    CategoryTheory.DerivedCategory.KFlat.counitTransport] using
    (CategoryTheory.DerivedCategory.KFlat.comparisonApp_naturality f g)

end KFlatTensorModel

end RingedSite.Hom.ModuleDerived
