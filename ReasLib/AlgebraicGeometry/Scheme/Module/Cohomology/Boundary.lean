module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Connecting
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Adjunction.Whiskering

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- The additive connecting class: the degree-zero Ext class of a section composed
with the extension class of the underlying short exact sequence. -/
noncomputable def cohomologyBoundaryFromExtAdditive
    (f : X ⟶ Spec (.of A)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (globalSection : globalSectionsMod f S.X₃) :
    RingedSpace.moduleCohomology (X := X.toRingedSpace) S.X₁ 1 :=
  let topology := Opens.grothendieckTopology X.carrier
  let generators := (yoneda.obj (⊤ : Opens X)) ⋙ AddCommGrpCat.free
  let sectionHom :=
    (((sheafificationAdjunction topology AddCommGrpCat).homEquiv generators
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj S.X₃)).trans
      (((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv
          (yoneda.obj (⊤ : Opens X))
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj S.X₃).obj).trans yonedaEquiv)).symm
      globalSection
  let zeroPreserving :
      (SheafOfModules.toSheaf X.ringCatSheaf).PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  let mappedShortExact :
      (@CategoryTheory.ShortComplex.map _ _ _ _ _ _ S
        (SheafOfModules.toSheaf X.ringCatSheaf) zeroPreserving).ShortExact :=
    @CategoryTheory.ShortComplex.ShortExact.map_of_exact _ _ _ _ _ _ _ hS
      (SheafOfModules.toSheaf X.ringCatSheaf) zeroPreserving
      (SheafOfModules.toSheaf_exact X.ringCatSheaf).1
      (SheafOfModules.toSheaf_exact X.ringCatSheaf).2
  (Abelian.Ext.mk₀ sectionHom).comp mappedShortExact.extClass (zero_add 1)

/-- The same connecting class with the affine-base module structure, restored
using the unique inverse of the canonical resolution comparison. -/
noncomputable def cohomologyBoundaryFromExt
    (f : X ⟶ Spec (.of A)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (globalSection : globalSectionsMod f S.X₃) : cohomology f S.X₁ 1 :=
  (cohomologyForgetIso f S.X₁ 1).inv
    (cohomologyBoundaryFromExtAdditive f hS globalSection)

/-- The canonical comparison identifies the module connecting class with its
additive Ext boundary class. -/
theorem cohomologyBoundaryFromExt_compare
    (f : X ⟶ Spec (.of A)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (globalSection : globalSectionsMod f S.X₃) :
    (cohomologyForgetIso f S.X₁ 1).hom (cohomologyBoundaryFromExt f hS globalSection) =
      cohomologyBoundaryFromExtAdditive f hS globalSection := by
  change ((cohomologyForgetIso f S.X₁ 1).inv ≫
    (cohomologyForgetIso f S.X₁ 1).hom) _ = _
  rw [Iso.inv_hom_id]
  rfl

/-- The independent derived boundary of a global section: first use the augmentation
into degree-zero derived sections, then the injective-horseshoe connecting morphism.
Restriction of scalars supplies the affine-base module structure throughout. -/
noncomputable def cohomologyBoundaryFromDerived
    (f : X ⟶ Spec (.of A)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (globalSection : globalSectionsMod f S.X₃) : cohomology f S.X₁ 1 :=
  ((ModuleCat.restrictScalars (globalSectionsMap f)).map
    ((RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace ⊤).toRightDerivedZero.app
        S.X₃ ≫
      RingedSpace.moduleCohomologyAtOpenBoundary ⊤ hS 0)).hom globalSection

/-- In degree `0 → 1`, the Ext construction agrees with the independently
constructed derived connecting morphism on the same global section. This uses
the boundary comparison and its degree-zero normalization, rather than just
cancellation of the comparison isomorphism with its inverse. -/
theorem cohomologyBoundaryFromExt_eq_fromDerived
    (f : X ⟶ Spec (.of A)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (globalSection : globalSectionsMod f S.X₃) :
    cohomologyBoundaryFromExt f hS globalSection =
      cohomologyBoundaryFromDerived f hS globalSection := sorry

end AlgebraicGeometry.Scheme.Hom
