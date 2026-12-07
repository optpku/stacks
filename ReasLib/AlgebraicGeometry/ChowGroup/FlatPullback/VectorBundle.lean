module

public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback.AffineBundle
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.FiniteLocallyFree

/-!
# Flat pullback along finite locally free vector bundles

This file records homotopy invariance of Chow groups for the relative-spectrum model of a
finite locally free vector bundle.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.AssociatedVectorBundle

set_option maxHeartbeats 2000000 in
/-- Flat pullback along the projection of the vector bundle associated to a finite locally free
module of rank `r` is a bijection from `CH_k` of the base to `CH_(k + r)` of the total space. -/
theorem flatPullback_bijective
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (ℰ : X.left.Modules) (r : ℕ) [Scheme.Modules.IsFiniteLocallyFreeOfRank r ℰ]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℰ))
    [Scheme.IsRelativeSpectrumOver P] (k : ℤ) :
    -- Local instance justification (proof-local temporary data): the named local-finite-type proof is installed only within this closed Prop result because flatPullback consumes this class.
    letI : LocallyOfFiniteType
        (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)).hom :=
      Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X ℰ P
    -- Local instance justification (proof-local temporary data): the named flatness proof is installed only within this closed Prop result because flatPullback consumes this class.
    letI : Flat
        (Over.Hom.left (Over.homMk (Scheme.associatedVectorBundleπ ℰ P) :
          Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom) ⟶ X)) :=
      Scheme.AssociatedVectorBundle.overHomFlat X ℰ P
    -- Local instance justification (proof-local temporary data): the named relative-dimension proof is installed only within this closed Prop result because flatPullback consumes this class.
    letI : Scheme.Hom.RelativeDimension
        (Over.Hom.left (Over.homMk (Scheme.associatedVectorBundleπ ℰ P) :
          Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom) ⟶ X)) r :=
      Scheme.AssociatedVectorBundle.overHomRelativeDimension X ℰ r P
    Function.Bijective
      (flatPullback δ (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)) X
        (Over.homMk (Scheme.associatedVectorBundleπ ℰ P) :
          Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom) ⟶ X)
        r k) := by
  exact @flatPullback_bijective_of_localAffineSpace S inferInstance δ inferInstance
    (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)) X
    (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X ℰ P) inferInstance
    (Over.homMk (Scheme.associatedVectorBundleπ ℰ P)) r
    (Scheme.AssociatedVectorBundle.overHomFlat X ℰ P)
    (Scheme.AssociatedVectorBundle.overHomRelativeDimension X ℰ r P)
    (Scheme.AssociatedVectorBundle.localAffineSpace ℰ r P) k

section Inverse

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable (X : Over S) [LocallyOfFiniteType X.hom]
variable (ℰ : X.left.Modules) (r : ℕ) [Scheme.Modules.IsFiniteLocallyFreeOfRank r ℰ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℰ))
variable [Scheme.IsRelativeSpectrumOver P] (k : ℤ)

/-- The degree-`k` vector-bundle isomorphism, with forward map the canonical flat pullback.
The inverse uses only inversion of that specified map, and retains the named local homotopy
invariance proof debt. No trivialization or preimage is selected as input data. -/
noncomputable def pullbackIso :=
  @flatPullbackIsoOfLocalAffineSpace S inferInstance δ inferInstance
    (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)) X
    (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X ℰ P) inferInstance
    (Over.homMk (Scheme.associatedVectorBundleπ ℰ P)) r
    (Scheme.AssociatedVectorBundle.overHomFlat X ℰ P)
    (Scheme.AssociatedVectorBundle.overHomRelativeDimension X ℰ r P)
    (Scheme.AssociatedVectorBundle.localAffineSpace ℰ r P) k

/-- The forward map is exactly flat pullback, with degree shift `k ↦ k + r`. -/
@[simp] theorem pullbackIso_hom :
    (pullbackIso δ X ℰ r P k).hom.hom =
      @ChowGroup.flatPullback S inferInstance δ inferInstance
        (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)) X
        (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X ℰ P) inferInstance
        (Over.homMk (Scheme.associatedVectorBundleπ ℰ P)) r
        (Scheme.AssociatedVectorBundle.overHomFlat X ℰ P)
        (Scheme.AssociatedVectorBundle.overHomRelativeDimension X ℰ r P) k := rfl

/-- The unique inverse from degree `k + r` on the total space to degree `k` on the base. -/
noncomputable def pullbackInverse := (pullbackIso δ X ℰ r P k).inv.hom

/-- Inverse pullback after vector-bundle flat pullback is the identity in each degree. -/
@[simp] theorem pullbackInverse_pullback
    (α : @ChowGroup X.left (LocallyOfFiniteType.isLocallyNoetherian X.hom)
      (X.hom.relativeDimensionFunction δ) inferInstance k) :
    pullbackInverse δ X ℰ r P k ((pullbackIso δ X ℰ r P k).hom α) = α :=
  ConcreteCategory.congr_hom (Iso.hom_inv_id (pullbackIso δ X ℰ r P k)) α

/-- Vector-bundle flat pullback after inverse pullback is the identity in each degree. -/
@[simp] theorem pullback_pullbackInverse
    (β : @ChowGroup (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)).left
      (@LocallyOfFiniteType.isLocallyNoetherian _ _
        (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)).hom
        (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X ℰ P) inferInstance)
      (@Scheme.Hom.relativeDimensionFunction _ _
        (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)).hom
        (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X ℰ P) δ)
      (@Scheme.Hom.instIsDimensionFunctionRelativeDimensionFunction _ _
        (Over.mk (Scheme.associatedVectorBundleπ ℰ P ≫ X.hom)).hom inferInstance
        (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X ℰ P) δ inferInstance)
      (k + (r : ℤ))) :
    (pullbackIso δ X ℰ r P k).hom (pullbackInverse δ X ℰ r P k β) = β :=
  ConcreteCategory.congr_hom (Iso.inv_hom_id (pullbackIso δ X ℰ r P k)) β

end Inverse

end AlgebraicGeometry.ChowGroup.AssociatedVectorBundle
