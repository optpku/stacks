module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Associated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Coherator
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # The coherator on affine algebraic spaces -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QCoh

/-- Sections of a quasi-coherent module, using the actual module-sheaf sections functor. -/
def affineGlobalSections {S : Scheme.{u}} (X : AlgebraicSpace S) :
    QCoh X ⥤ ModuleCat.{u} (globalSectionsRing X) :=
  inclusion X ⋙ moduleGlobalSectionsFunctor X

@[simp] theorem affineGlobalSections_obj {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : QCoh X) :
    (affineGlobalSections X).obj F = (moduleGlobalSectionsFunctor X).obj F.obj := rfl

@[simp] theorem affineGlobalSections_map {S : Scheme.{u}} (X : AlgebraicSpace S)
    {F G : QCoh X} (f : F ⟶ G) :
    (affineGlobalSections X).map f = (moduleGlobalSectionsFunctor X).map f.hom := rfl

instance affineGlobalSections_additive {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (affineGlobalSections X).Additive :=
  inferInstanceAs (inclusion X ⋙ moduleGlobalSectionsFunctor X).Additive

set_option backward.isDefEq.respectTransparency false in
/-- Left exactness needs no affine hypothesis: underlying sections are direct image
followed by evaluation, and forgetting the coefficient action reflects limits. -/
instance affineGlobalSections_preservesFiniteLimits {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    CategoryTheory.Limits.PreservesFiniteLimits (affineGlobalSections X) := by
  let U := forget₂ (ModuleCat.{u} (globalSectionsRing X)) AddCommGrpCat.{u}
  letI : CategoryTheory.Limits.PreservesFiniteLimits (moduleGlobalSectionsFunctor X ⋙ U) := by
    change CategoryTheory.Limits.PreservesFiniteLimits
      (Modules.pushforward (toSpecGamma X) ⋙
        SheafOfModules.toSheaf (structureSheaf (specGamma X)) ⋙
        sheafToPresheaf _ AddCommGrpCat.{u} ⋙
        (CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (Opposite.op (specAGlobalEtale X)))
    infer_instance
  letI : CategoryTheory.Limits.PreservesFiniteLimits (moduleGlobalSectionsFunctor X) :=
    CategoryTheory.Limits.preservesFiniteLimits_of_reflects_of_preserves
      (moduleGlobalSectionsFunctor X) U
  exact inferInstanceAs (CategoryTheory.Limits.PreservesFiniteLimits
    (inclusion X ⋙ moduleGlobalSectionsFunctor X))

/-- The actual sections functor preserves the specified kernel comparison. -/
theorem affineGlobalSections_kernelComparison_isIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) {F G : QCoh X} (f : F ⟶ G) :
    IsIso (CategoryTheory.Limits.kernelComparison f (affineGlobalSections X)) := by
  infer_instance

/-- The specified cokernel comparison for affine quasi-coherent sections is invertible. -/
theorem affineGlobalSections_cokernelComparison_isIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] {F G : QCoh X} (f : F ⟶ G) :
    IsIso (CategoryTheory.Limits.cokernelComparison f (affineGlobalSections X)) := by
  sorry

/-- Right exactness of the actual sections functor on affine quasi-coherent modules. -/
instance affineGlobalSections_preservesFiniteColimits {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    CategoryTheory.Limits.PreservesFiniteColimits (affineGlobalSections X) := by
  letI {F G : QCoh X} (f : F ⟶ G) : CategoryTheory.Limits.PreservesColimit
      (CategoryTheory.Limits.parallelPair f 0) (affineGlobalSections X) := by
    letI := affineGlobalSections_cokernelComparison_isIso X f
    exact CategoryTheory.Limits.PreservesCokernel.of_iso_comparison (affineGlobalSections X) f
  exact CategoryTheory.Functor.preservesFiniteColimits_of_preservesCokernels (affineGlobalSections X)

end QCoh

/-- On an affine algebraic space, the coherator is naturally isomorphic to global sections
followed by the associated quasi-coherent module functor. -/
theorem QCoh.affineCoherator_isomorphic {S : Scheme.{u}} {X : AlgebraicSpace S} [IsAffine X] :
    IsIsomorphic (QCoh.coherator X) (moduleGlobalSectionsFunctor X ⋙ QCoh.tensorOX X) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace

