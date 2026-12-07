module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Homology.Shift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Hypercohomology
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.KInjective.Equivalence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.KInjective.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.KInjective.Resolution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Kernel
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.BaseChange.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Derived differential graded module sheaves

This entry point re-exports the DG derived category, its localization, kernel, K-injective, and
limit APIs, and its cohomology functors with their canonical shift sequence. Import a leaf
directly when only one layer is needed.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace RingedSite.Hom.DGModule

open SheafOfModules.RingedSite

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasWeakSheafify J' AddCommGrpCat.{max u v}]
variable [J'.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {𝒪' : Sheaf J' CommRingCat.{max u v}}
variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf J 𝒪)
  (RingedSite.ofCommRingSheaf J' 𝒪'))
variable [(PresheafOfModules.pushforward.{max u v} f.structureSheafMap.hom).IsRightAdjoint]
variable [HasBinaryBiproducts (SheafOfModules.RingedSite.ringedSiteModuleCategory J 𝒪)]
variable [HasBinaryBiproducts (SheafOfModules.RingedSite.ringedSiteModuleCategory J' 𝒪')]

open SheafOfModules.RingedSite.DifferentialGradedModule

/-- The right-derived direct image of DG modules along a ringed-site morphism.

The concrete homotopy direct image is the specified geometric functor determined by `(f, φ)`;
`RightDerived.functor` then supplies its canonical extension along DG quasi-isomorphisms. -/
noncomputable def derivedPushforward {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    DifferentialGradedModule.DerivedCategory A ⥤ DifferentialGradedModule.DerivedCategory B :=
  DifferentialGradedModule.Functor.RightDerived.functor A
    (pushforwardHomotopy f φ ⋙ DifferentialGradedModule.DerivedCategory.Qh B)

/-- The left-derived inverse image of DG modules along a ringed-site morphism.

The source is the geometric homotopy pullback determined by `(f, φ)`, followed by
localization in the target. Left derivability is an explicit hypothesis; constructing
good/K-flat resolutions to discharge it is a separate task. -/
noncomputable def derivedPullback {A : DGA(𝒪)} {B : DGA(𝒪')}
    [HasSheafify J' AddCommGrpCat.{max u v}]
    (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A)
    [(pullbackHomotopy f φ ⋙ DifferentialGradedModule.DerivedCategory.Qh A).HasLeftDerivedFunctor
      (DifferentialGradedModule.Homotopy.quasiIso B)] :
    DifferentialGradedModule.DerivedCategory B ⥤ DifferentialGradedModule.DerivedCategory A :=
  (pullbackHomotopy f φ ⋙ DifferentialGradedModule.DerivedCategory.Qh A).totalLeftDerived
    (DifferentialGradedModule.DerivedCategory.Qh B) (DifferentialGradedModule.Homotopy.quasiIso B)

end RingedSite.Hom.DGModule
