module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Shift.Adjunction
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Factorization.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleLowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.EtaleFppf
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SmallSites

/-!
# Derived inverse image and lower shriek on quasi-coherent complexes

The lisse-étale and flat-fppf inclusions give exact module
inverse image `g^* = g⁻¹`. Passing to derived categories, restricting to
`D_{LQCoh^{fbc}}` and `D_QCoh` of the small sites, and factoring through the
parasitic Verdier quotient produces mutually inverse functors between
`D_QCoh(𝒪_X)` and small-site `D_QCoh`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits CategoryTheory.ObjectProperty
open ComplexShape RingedSite.Cocontinuous
open CategoryTheory.Adjunction.TotalDerived

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Recover the shift comparison from a specified compatible factorization. -/
private theorem commShiftIso_hom_app_of_factors
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (L : C ⥤ D) (F : C ⥤ E) (F' : D ⥤ E)
    [L.CommShift ℤ] [F.CommShift ℤ] [F'.CommShift ℤ]
    (e : L ⋙ F' ≅ F) [NatTrans.CommShift e.hom ℤ] (n : ℤ) (K : C) :
    (F'.commShiftIso n).hom.app (L.obj K) =
      F'.map ((L.commShiftIso n).inv.app K) ≫ e.hom.app (K⟦n⟧) ≫
        (F.commShiftIso n).hom.app K ≫ (e.inv.app K)⟦n⟧' := by
  have h := NatTrans.shift_app_comm e.hom n K
  rw [Functor.commShiftIso_comp_hom_app] at h
  apply (cancel_epi (F'.map ((L.commShiftIso n).hom.app K))).1
  apply (cancel_mono ((e.hom.app K)⟦n⟧')).1
  simp only [Functor.comp_obj, Functor.id_obj, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Iso.hom_inv_id_app,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc, Functor.map_id,
    Category.id_comp, Category.comp_id]
  erw [F'.map_id, (shiftFunctor E n).map_id]
  simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison uses the same specified factorization. -/
private theorem commShiftIso_inv_app_of_factors
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (L : C ⥤ D) (F : C ⥤ E) (F' : D ⥤ E)
    [L.CommShift ℤ] [F.CommShift ℤ] [F'.CommShift ℤ]
    (e : L ⋙ F' ≅ F) [NatTrans.CommShift e.hom ℤ] (n : ℤ) (K : C) :
    (F'.commShiftIso n).inv.app (L.obj K) =
      (e.hom.app K)⟦n⟧' ≫ (F.commShiftIso n).inv.app K ≫
        e.inv.app (K⟦n⟧) ≫ F'.map ((L.commShiftIso n).hom.app K) := by
  apply (cancel_epi ((F'.commShiftIso n).hom.app (L.obj K))).1
  rw [Iso.hom_inv_id_app, commShiftIso_hom_app_of_factors L F F' e n K]
  simp only [Functor.comp_obj, Functor.id_obj, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Iso.hom_inv_id_app,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc, Functor.map_id,
    Category.id_comp, Category.comp_id]
  erw [(shiftFunctor E n).map_id, Category.id_comp,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
    ← F'.map_comp, Iso.inv_hom_id_app, F'.map_id]

/-- Lisse-étale module inverse image is additive. -/
instance lisseEtaleModuleInverseImage.instAdditive (X : GroupoidsOver S)
    [AlgebraicStack X] :
    (lisseEtaleModuleInverseImage X).Additive :=
  sorry

/-- Lisse-étale module inverse image preserves finite limits. -/
instance lisseEtaleModuleInverseImage.preservesFiniteLimits
    (X : GroupoidsOver S) [AlgebraicStack X] :
    PreservesFiniteLimits (lisseEtaleModuleInverseImage X) :=
  sorry

/-- Lisse-étale module inverse image preserves finite colimits. -/
instance lisseEtaleModuleInverseImage.preservesFiniteColimits
    (X : GroupoidsOver S) [AlgebraicStack X] :
    PreservesFiniteColimits (lisseEtaleModuleInverseImage X) :=
  sorry

/-- Bundled exact underived inverse image along the lisse-étale inclusion. -/
abbrev lisseEtaleModuleInverseImage.exact (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    etaleModules X ⥤ₑ SheafOfModules.{u} (lisseEtaleStructureSheaf X) :=
  ExactFunctor.of (lisseEtaleModuleInverseImage X)

namespace lisseEtaleModuleInverseImage

/-- Derived inverse image `g^* : D(X_étale, 𝒪_X) ⥤ D(𝒪_{X_lisse,étale})`. -/
abbrev derived (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ModuleDerivedEtale X ⥤ ModuleDerivedLisseEtale X :=
  ExactFunctor.mapDerivedCategory (exact X)

/-- Derived lisse-étale inverse image commutes with shifts. -/
instance derived.instCommShift (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derived X).CommShift ℤ :=
  inferInstance

/-- Derived lisse-étale inverse image is a triangulated functor. -/
instance derived.instIsTriangulated (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derived X).IsTriangulated :=
  inferInstance

section ShiftFactors

variable (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The specified cochain factorization of exact derived inverse image. -/
abbrev derived.factors :
    DerivedCategory.Q ⋙ derived X ≅
      (lisseEtaleModuleInverseImage X).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q :=
  (lisseEtaleModuleInverseImage X).mapDerivedCategoryFactors

/-- The specified factorization commutes with every integer shift. -/
instance derived.factors_hom_commShift :
    NatTrans.CommShift (derived.factors X).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (lisseEtaleModuleInverseImage X).mapDerivedCategoryFactors.hom ℤ)

/-- The inverse of the specified factorization also commutes with shifts. -/
instance derived.factors_inv_commShift :
    NatTrans.CommShift (derived.factors X).inv ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (lisseEtaleModuleInverseImage X).mapDerivedCategoryFactors.inv ℤ)

/-- Integer shift on a localization object, expressed using the original
cochain factorization (and the shift of the cochain functor followed by `Q`). -/
theorem derived.commShiftIso_hom_app_Q (n : ℤ)
    (K : CochainComplex (etaleModules X) ℤ) :
    ((derived X).commShiftIso n).hom.app (DerivedCategory.Q.obj K) =
      (derived X).map ((DerivedCategory.Q.commShiftIso n).inv.app K) ≫
        (derived.factors X).hom.app (K⟦n⟧) ≫
          (((lisseEtaleModuleInverseImage X).mapHomologicalComplex (up ℤ) ⋙
            DerivedCategory.Q).commShiftIso n).hom.app K ≫
              ((derived.factors X).inv.app K)⟦n⟧' :=
  commShiftIso_hom_app_of_factors _ _ _ (derived.factors X) n K

/-- Inverse integer-shift comparison on a localization object. -/
theorem derived.commShiftIso_inv_app_Q (n : ℤ)
    (K : CochainComplex (etaleModules X) ℤ) :
    ((derived X).commShiftIso n).inv.app (DerivedCategory.Q.obj K) =
      ((derived.factors X).hom.app K)⟦n⟧' ≫
        (((lisseEtaleModuleInverseImage X).mapHomologicalComplex (up ℤ) ⋙
          DerivedCategory.Q).commShiftIso n).inv.app K ≫
            (derived.factors X).inv.app (K⟦n⟧) ≫
              (derived X).map ((DerivedCategory.Q.commShiftIso n).hom.app K) :=
  commShiftIso_inv_app_of_factors _ _ _ (derived.factors X) n K

end ShiftFactors

end lisseEtaleModuleInverseImage

/-- Derived `g^*` sends étale `LQCoh^{fbc}` cohomology into lisse-étale
quasi-coherent cohomology. -/
theorem lisseEtaleInverseImageDerived_maps_qcoh (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedCategory.cohomologyIn (lqcohFbc X) ≤
      (DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (lisseEtaleStructureSheaf X))).inverseImage
        (lisseEtaleModuleInverseImage.derived X) :=
  sorry

/-- Restricted derived inverse image
`g^* : D_{LQCoh^{fbc}}(X_étale, 𝒪_X) ⥤ D_QCoh(𝒪_{X_lisse,étale})`. -/
abbrev lisseEtaleInverseImageDerivedLQCohFbc (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedLQCohFbcEtale X ⥤ DerivedQCohLisseEtale X :=
  FullSubcategory.restrict (lisseEtaleModuleInverseImage.derived X)
    (lisseEtaleInverseImageDerived_maps_qcoh X)

/-- Restriction of derived lisse-étale `g^*` whiskers with the inclusions to
the unrestricted derived functor. -/
abbrev lisseEtaleInverseImageDerivedLQCohFbc_comp_inclusion
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    lisseEtaleInverseImageDerivedLQCohFbc X ⋙
        DerivedQCohLisseEtale.inclusion X ≅
      DerivedLQCohFbcEtale.inclusion X ⋙
        lisseEtaleModuleInverseImage.derived X :=
  FullSubcategory.restrict.compιIso (lisseEtaleModuleInverseImage.derived X)
    (lisseEtaleInverseImageDerived_maps_qcoh X)

/-- Restricted derived lisse-étale `g^*` commutes with shifts. -/
instance lisseEtaleInverseImageDerivedLQCohFbc.instCommShift
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleInverseImageDerivedLQCohFbc X).CommShift ℤ :=
  Functor.CommShift.ofComp
    (lisseEtaleInverseImageDerivedLQCohFbc_comp_inclusion X) ℤ

/-- Restricted derived lisse-étale `g^*` is triangulated. -/
instance lisseEtaleInverseImageDerivedLQCohFbc.instIsTriangulated
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleInverseImageDerivedLQCohFbc X).IsTriangulated :=
  sorry

/-- Derived `g^*` of an étale `D_{LQCoh^{fbc}}` object vanishes iff the object
has parasitic cohomology. Here `P_X` is `derivedParasiticEtale`. -/
theorem lisseEtaleInverseImageDerived_isZero_iff_derivedParasitic
    {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] (F : DerivedLQCohFbcEtale X) :
    IsZero ((lisseEtaleModuleInverseImage.derived X).obj
        ((DerivedLQCohFbcEtale.inclusion X).obj F)) ↔
      derivedParasiticEtale X F :=
  sorry

/-- Derived `Lg_!` sends lisse-étale quasi-coherent cohomology into étale
`LQCoh^{fbc}` cohomology. -/
theorem lisseEtaleLowerShriekDerived_maps_lqcohFbc (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (lisseEtaleStructureSheaf X)) ≤
      (DerivedCategory.cohomologyIn (lqcohFbc X)).inverseImage
        (lisseEtaleModuleLowerShriek.derived X hL) :=
  sorry

/-- Restricted derived lower shriek
`Lg_! : D_QCoh(𝒪_{X_lisse,étale}) ⥤ D_{LQCoh^{fbc}}(X_étale, 𝒪_X)`. -/
abbrev lisseEtaleLowerShriekDerivedQCoh (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    DerivedQCohLisseEtale X ⥤ DerivedLQCohFbcEtale X :=
  FullSubcategory.restrict (lisseEtaleModuleLowerShriek.derived X hL)
    (lisseEtaleLowerShriekDerived_maps_lqcohFbc X hL)

/-- Restriction of derived lisse-étale `Lg_!` whiskers with the inclusions to
the unrestricted derived functor. -/
abbrev lisseEtaleLowerShriekDerivedQCoh_comp_inclusion
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    lisseEtaleLowerShriekDerivedQCoh X hL ⋙ DerivedLQCohFbcEtale.inclusion X ≅
      DerivedQCohLisseEtale.inclusion X ⋙
        lisseEtaleModuleLowerShriek.derived X hL :=
  FullSubcategory.restrict.compιIso (lisseEtaleModuleLowerShriek.derived X hL)
    (lisseEtaleLowerShriekDerived_maps_lqcohFbc X hL)

/-- Homotopy-to-derived lisse-étale inverse image has a total right-derived
functor. -/
instance lisseEtaleModuleInverseImage.toDerived.hasRightDerived
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ((lisseEtaleModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (etaleModules X) (up ℤ)) :=
  sorry

/-- Exact derived lisse-étale inverse image is a right-derived functor of its
homotopy presentation. -/
instance lisseEtaleModuleInverseImage.derived.isRightDerived
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleModuleInverseImage.derived X).IsRightDerivedFunctor
      (lisseEtaleModuleInverseImage X).mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso (etaleModules X) (up ℤ)) :=
  sorry

/-- The homotopy lisse-étale lower-shriek/inverse-image adjunction satisfies
the absolute total-derived pair condition. -/
instance lisseEtaleModuleLowerShriek.derived.hasPair
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    HasPair
      (G := (lisseEtaleModuleLowerShriek X).mapHomotopyCategory (up ℤ))
      (F := (lisseEtaleModuleInverseImage X).mapHomotopyCategory (up ℤ))
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))
      (HomotopyCategory.quasiIso (etaleModules X) (up ℤ))
      (L1 := DerivedCategory.Qh)
      (L2 := DerivedCategory.Qh) :=
  sorry

/-- The total-right-derived lisse-étale inverse image agrees with exact
derived inverse image. -/
def lisseEtaleModuleInverseImage.totalDerivedIso
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ((lisseEtaleModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (etaleModules X) (up ℤ)) ≅
      lisseEtaleModuleInverseImage.derived X :=
  Functor.rightDerivedNatIso
    (((lisseEtaleModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (etaleModules X) (up ℤ)))
    (lisseEtaleModuleInverseImage.derived X)
    (((lisseEtaleModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (etaleModules X) (up ℤ)))
    (lisseEtaleModuleInverseImage X).mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso (etaleModules X) (up ℤ))
    (Iso.refl _)

/-- Derived lisse-étale `Lg_!` is left adjoint to exact derived inverse
image. -/
def lisseEtaleModuleLowerShriek.derived.adjunction
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    lisseEtaleModuleLowerShriek.derived X hL ⊣
      lisseEtaleModuleInverseImage.derived X :=
  (letI := hL
   HasPair.derived
      (Adjunction.mapHomotopyCategoryAdjunction
        (lisseEtaleModuleLowerShriek.adjunction X))
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))
      (HomotopyCategory.quasiIso (etaleModules X) (up ℤ))).ofNatIsoRight
    (lisseEtaleModuleInverseImage.totalDerivedIso X)

/-- Restricted derived lisse-étale `Lg_!` is left adjoint to restricted
derived inverse image. -/
def lisseEtaleLowerShriekDerivedQCoh.adjunction
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    lisseEtaleLowerShriekDerivedQCoh X hL ⊣
      lisseEtaleInverseImageDerivedLQCohFbc X :=
  FullSubcategory.adjunction
    (lisseEtaleModuleLowerShriek.derived X hL)
    (lisseEtaleModuleInverseImage.derived X)
    (lisseEtaleModuleLowerShriek.derived.adjunction X hL)
    (lisseEtaleLowerShriekDerived_maps_lqcohFbc X hL)
    (lisseEtaleInverseImageDerived_maps_qcoh X)

/-- Restricted derived lisse-étale `g^*` inverts the étale parasitic Verdier
system. -/
theorem lisseEtaleInverseImageDerivedLQCohFbc_inverts
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derivedParasiticEtale X).trW.IsInvertedBy
      (lisseEtaleInverseImageDerivedLQCohFbc X) :=
  sorry

/-- Induced functor on the étale Verdier quotient
`g^* : D_{LQCoh^{fbc}}(X_étale, 𝒪_X) / D_{P_X} ⥤ D_QCoh(𝒪_{X_lisse,étale})`. -/
abbrev lisseEtaleDerivedQCohEtaleInverseImage (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedQCohEtale X ⥤ DerivedQCohLisseEtale X :=
  VerdierQuotient.Exact.factor (derivedParasiticEtale X)
    (lisseEtaleInverseImageDerivedLQCohFbc X)
    (lisseEtaleInverseImageDerivedLQCohFbc_inverts X)

/-- Canonical comparison from the étale quotient functor followed by induced
étale `g^*` to restricted derived inverse image. -/
abbrev lisseEtaleDerivedQCohEtaleInverseImage_facIso
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derivedParasiticEtale X).trW.Q ⋙
        lisseEtaleDerivedQCohEtaleInverseImage X ≅
      lisseEtaleInverseImageDerivedLQCohFbc X :=
  VerdierQuotient.Exact.factor.facIso (derivedParasiticEtale X)
    (lisseEtaleInverseImageDerivedLQCohFbc X)
    (lisseEtaleInverseImageDerivedLQCohFbc_inverts X)

/-- Induced étale `g^*` commutes with shifts. -/
instance lisseEtaleDerivedQCohEtaleInverseImage.instCommShift
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleDerivedQCohEtaleInverseImage X).CommShift ℤ :=
  VerdierQuotient.Exact.factor.commShift (derivedParasiticEtale X)
    (lisseEtaleInverseImageDerivedLQCohFbc X)
    (lisseEtaleInverseImageDerivedLQCohFbc_inverts X)

/-- Induced étale `g^*` is triangulated. -/
instance lisseEtaleDerivedQCohEtaleInverseImage.instIsTriangulated
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleDerivedQCohEtaleInverseImage X).IsTriangulated :=
  VerdierQuotient.Exact.factor.isTriangulated (derivedParasiticEtale X)
    (lisseEtaleInverseImageDerivedLQCohFbc X)
    (lisseEtaleInverseImageDerivedLQCohFbc_inverts X)

/-- The étale Verdier factor of derived `g^*` is an equivalence. -/
instance lisseEtaleDerivedQCohEtaleInverseImage.instIsEquivalence
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleDerivedQCohEtaleInverseImage X).IsEquivalence :=
  sorry

/-- Quasi-inverse `Lg_!` from lisse-étale `D_QCoh` to the étale Verdier
quotient, as restricted `Lg_!` followed by the étale quotient functor. -/
abbrev lisseEtaleDerivedQCohEtaleLowerShriek (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    DerivedQCohLisseEtale X ⥤ DerivedQCohEtale X :=
  lisseEtaleLowerShriekDerivedQCoh X hL ⋙
    DerivedQCohEtale.quotientFunctor X

/-- Restricted `Lg_!` commutes with the étale quotient functor. -/
instance lisseEtaleDerivedQCohEtale_catCommSq_lowerShriek
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    CatCommSq (lisseEtaleLowerShriekDerivedQCoh X hL)
      (𝟭 (DerivedQCohLisseEtale X))
      (DerivedQCohEtale.quotientFunctor X)
      (lisseEtaleDerivedQCohEtaleLowerShriek X hL) where
  iso := (Functor.leftUnitor _).symm

/-- Restricted `g^*` commutes with the étale quotient functor. -/
instance lisseEtaleDerivedQCohEtale_catCommSq_inverseImage
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    CatCommSq (lisseEtaleInverseImageDerivedLQCohFbc X)
      (DerivedQCohEtale.quotientFunctor X)
      (𝟭 (DerivedQCohLisseEtale X))
      (lisseEtaleDerivedQCohEtaleInverseImage X) where
  iso := Functor.rightUnitor _ ≪≫
    (lisseEtaleDerivedQCohEtaleInverseImage_facIso X).symm

/-- Induced adjunction on the étale Verdier quotient
`Lg_! ⊣ g^*` between lisse-étale `D_QCoh` and `D_QCoh` of the associated
étale site. -/
def lisseEtaleDerivedQCohEtaleLowerShriek.adjunction
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    lisseEtaleDerivedQCohEtaleLowerShriek X hL ⊣
      lisseEtaleDerivedQCohEtaleInverseImage X :=
  (lisseEtaleLowerShriekDerivedQCoh.adjunction X hL).localization
    (𝟭 (DerivedQCohLisseEtale X))
    (MorphismProperty.isomorphisms (DerivedQCohLisseEtale X))
    (DerivedQCohEtale.quotientFunctor X)
    (derivedParasiticEtale X).trW
    (lisseEtaleDerivedQCohEtaleLowerShriek X hL)
    (lisseEtaleDerivedQCohEtaleInverseImage X)

/-- Derived inverse image `g^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_{X_lisse,étale})`,
obtained by transporting the étale Verdier factor along
`etaleFppfInverseImageDerivedQCoh`. -/
abbrev lisseEtaleDerivedQCohInverseImage (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedQCoh X ⥤ DerivedQCohLisseEtale X :=
  (etaleFppfInverseImageDerivedQCoh X).inv ⋙
    lisseEtaleDerivedQCohEtaleInverseImage X

/-- `asEquivalence` of étale–fppf derived `ε^*` inherits shift commutation. -/
instance etaleFppfInverseImageDerivedQCoh_equivalenceFunctor_commShift
    (X : GroupoidsOver S) [AlgebraicStack X] :
    (Functor.asEquivalence (etaleFppfInverseImageDerivedQCoh X)).functor.CommShift ℤ :=
  inferInstanceAs ((etaleFppfInverseImageDerivedQCoh X).CommShift ℤ)

/-- Inverse of étale–fppf derived `ε^*` on `D_QCoh` commutes with shifts. -/
instance etaleFppfInverseImageDerivedQCoh_inv_commShift
    (X : GroupoidsOver S) [AlgebraicStack X] :
    ((etaleFppfInverseImageDerivedQCoh X).inv).CommShift ℤ :=
  Equivalence.commShiftInverse
    (Functor.asEquivalence (etaleFppfInverseImageDerivedQCoh X)) ℤ

/-- Transported derived `g^*` commutes with shifts. -/
instance lisseEtaleDerivedQCohInverseImage.instCommShift
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleDerivedQCohInverseImage X).CommShift ℤ :=
  inferInstance

/-- Transported derived `g^*` is triangulated. -/
instance lisseEtaleDerivedQCohInverseImage.instIsTriangulated
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleDerivedQCohInverseImage X).IsTriangulated :=
  sorry

/-- Quasi-inverse `Lg_! : D_QCoh(𝒪_{X_lisse,étale}) ⥤ D_QCoh(𝒪_X)`, as
restricted `Lg_!` followed by the étale quotient functor and then
`etaleFppfInverseImageDerivedQCoh`. -/
abbrev lisseEtaleDerivedQCohLowerShriek (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    DerivedQCohLisseEtale X ⥤ DerivedQCoh X :=
  lisseEtaleDerivedQCohEtaleLowerShriek X hL ⋙
    etaleFppfInverseImageDerivedQCoh X

/-- Transported adjunction `Lg_! ⊣ g^*` between `D_QCoh(𝒪_X)` and lisse-étale
`D_QCoh`, conjugating the étale pair by `etaleFppfInverseImageDerivedQCoh`. -/
def lisseEtaleDerivedQCohLowerShriek.adjunction
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    lisseEtaleDerivedQCohLowerShriek X hL ⊣
      lisseEtaleDerivedQCohInverseImage X :=
  (lisseEtaleDerivedQCohEtaleLowerShriek.adjunction X hL).comp
    (Functor.asEquivalence (etaleFppfInverseImageDerivedQCoh X)).toAdjunction

/-- The unit `id ⟶ Lg_! ⋙ g^*` is an isomorphism on lisse-étale `D_QCoh`. -/
instance lisseEtaleDerivedQCohLowerShriek_unit_app_isIso
    {X : GroupoidsOver S} [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ)))
    (H : DerivedQCohLisseEtale X) :
    IsIso ((lisseEtaleDerivedQCohLowerShriek.adjunction X hL).unit.app H) :=
  sorry

/-- The counit `g^* ⋙ Lg_! ⟶ id` is an isomorphism on `D_QCoh(𝒪_X)`. -/
instance lisseEtaleDerivedQCohLowerShriek_counit_app_isIso
    {X : GroupoidsOver S} [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ)))
    (E : DerivedQCoh X) :
    IsIso ((lisseEtaleDerivedQCohLowerShriek.adjunction X hL).counit.app E) :=
  sorry

/-- Composite of induced `g^*` with the `Lg_!` quasi-inverse is naturally
isomorphic to the identity on `D_QCoh(𝒪_X)`. -/
def lisseEtaleDerivedQCohInverseImage_comp_lowerShriek
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    lisseEtaleDerivedQCohInverseImage X ⋙
        lisseEtaleDerivedQCohLowerShriek X hL ≅
      𝟭 (DerivedQCoh X) :=
  NatIso.ofComponents
    (fun E ↦ asIso
      ((lisseEtaleDerivedQCohLowerShriek.adjunction X hL).counit.app E))
    (fun f ↦ (lisseEtaleDerivedQCohLowerShriek.adjunction X hL).counit.naturality f)

/-- Composite of the `Lg_!` quasi-inverse with induced `g^*` is naturally
isomorphic to the identity on lisse-étale `D_QCoh`. -/
def lisseEtaleDerivedQCohLowerShriek_comp_inverseImage
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    lisseEtaleDerivedQCohLowerShriek X hL ⋙
        lisseEtaleDerivedQCohInverseImage X ≅
      𝟭 (DerivedQCohLisseEtale X) :=
  (NatIso.ofComponents
    (fun H ↦ asIso
      ((lisseEtaleDerivedQCohLowerShriek.adjunction X hL).unit.app H))
    (fun f ↦ (lisseEtaleDerivedQCohLowerShriek.adjunction X hL).unit.naturality f)).symm

/-- The functors `g^*` and `Lg_!` are mutually inverse between `D_QCoh(𝒪_X)`
and lisse-étale `D_QCoh`. -/
instance lisseEtaleDerivedQCohInverseImage.instIsEquivalence
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))] :
    (lisseEtaleDerivedQCohInverseImage X).IsEquivalence :=
  Functor.IsEquivalence.mk'
    (lisseEtaleDerivedQCohLowerShriek X hL)
    (lisseEtaleDerivedQCohInverseImage_comp_lowerShriek X hL).symm
    (lisseEtaleDerivedQCohLowerShriek_comp_inverseImage X hL)

/-- Flat-fppf module inverse image is additive. -/
instance flatFppfModuleInverseImage.instAdditive (X : GroupoidsOver S)
    [AlgebraicStack X] :
    (flatFppfModuleInverseImage X).Additive :=
  sorry

/-- Flat-fppf module inverse image preserves finite limits. -/
instance flatFppfModuleInverseImage.preservesFiniteLimits
    (X : GroupoidsOver S) [AlgebraicStack X] :
    PreservesFiniteLimits (flatFppfModuleInverseImage X) :=
  sorry

/-- Flat-fppf module inverse image preserves finite colimits. -/
instance flatFppfModuleInverseImage.preservesFiniteColimits
    (X : GroupoidsOver S) [AlgebraicStack X] :
    PreservesFiniteColimits (flatFppfModuleInverseImage X) :=
  sorry

/-- Bundled exact underived inverse image along the flat-fppf inclusion. -/
abbrev flatFppfModuleInverseImage.exact (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    fppfModules X ⥤ₑ SheafOfModules.{u} (flatFppfStructureSheaf X) :=
  ExactFunctor.of (flatFppfModuleInverseImage X)

namespace flatFppfModuleInverseImage

/-- Derived inverse image `g^* : D(𝒪_X) ⥤ D(𝒪_{X_flat,fppf})`. -/
abbrev derived (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ModuleDerived X ⥤ ModuleDerivedFlatFppf X :=
  ExactFunctor.mapDerivedCategory (exact X)

/-- Derived flat-fppf inverse image commutes with shifts. -/
instance derived.instCommShift (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derived X).CommShift ℤ :=
  inferInstance

/-- Derived flat-fppf inverse image is a triangulated functor. -/
instance derived.instIsTriangulated (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derived X).IsTriangulated :=
  inferInstance

section ShiftFactors

variable (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The specified cochain factorization of exact derived inverse image. -/
abbrev derived.factors :
    DerivedCategory.Q ⋙ derived X ≅
      (flatFppfModuleInverseImage X).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q :=
  (flatFppfModuleInverseImage X).mapDerivedCategoryFactors

/-- The specified factorization commutes with every integer shift. -/
instance derived.factors_hom_commShift :
    NatTrans.CommShift (derived.factors X).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (flatFppfModuleInverseImage X).mapDerivedCategoryFactors.hom ℤ)

/-- The inverse of the specified factorization also commutes with shifts. -/
instance derived.factors_inv_commShift :
    NatTrans.CommShift (derived.factors X).inv ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (flatFppfModuleInverseImage X).mapDerivedCategoryFactors.inv ℤ)

/-- Integer shift on a localization object, expressed using the original
cochain factorization (and the shift of the cochain functor followed by `Q`). -/
theorem derived.commShiftIso_hom_app_Q (n : ℤ)
    (K : CochainComplex (fppfModules X) ℤ) :
    ((derived X).commShiftIso n).hom.app (DerivedCategory.Q.obj K) =
      (derived X).map ((DerivedCategory.Q.commShiftIso n).inv.app K) ≫
        (derived.factors X).hom.app (K⟦n⟧) ≫
          (((flatFppfModuleInverseImage X).mapHomologicalComplex (up ℤ) ⋙
            DerivedCategory.Q).commShiftIso n).hom.app K ≫
              ((derived.factors X).inv.app K)⟦n⟧' :=
  commShiftIso_hom_app_of_factors _ _ _ (derived.factors X) n K

/-- Inverse integer-shift comparison on a localization object. -/
theorem derived.commShiftIso_inv_app_Q (n : ℤ)
    (K : CochainComplex (fppfModules X) ℤ) :
    ((derived X).commShiftIso n).inv.app (DerivedCategory.Q.obj K) =
      ((derived.factors X).hom.app K)⟦n⟧' ≫
        (((flatFppfModuleInverseImage X).mapHomologicalComplex (up ℤ) ⋙
          DerivedCategory.Q).commShiftIso n).inv.app K ≫
            (derived.factors X).inv.app (K⟦n⟧) ≫
              (derived X).map ((DerivedCategory.Q.commShiftIso n).hom.app K) :=
  commShiftIso_inv_app_of_factors _ _ _ (derived.factors X) n K

end ShiftFactors

end flatFppfModuleInverseImage

/-- Derived `g^*` sends fppf `LQCoh^{fbc}` cohomology into flat-fppf
quasi-coherent cohomology. -/
theorem flatFppfInverseImageDerived_maps_qcoh (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedCategory.cohomologyIn (FppfModules.lqcohFbc X) ≤
      (DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (flatFppfStructureSheaf X))).inverseImage
        (flatFppfModuleInverseImage.derived X) :=
  sorry

/-- Restricted derived inverse image
`g^* : D_{LQCoh^{fbc}}(𝒪_X) ⥤ D_QCoh(𝒪_{X_flat,fppf})`. -/
abbrev flatFppfInverseImageDerivedLQCohFbc (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedLQCohFbc X ⥤ DerivedQCohFlatFppf X :=
  FullSubcategory.restrict (flatFppfModuleInverseImage.derived X)
    (flatFppfInverseImageDerived_maps_qcoh X)

/-- Restriction of derived flat-fppf `g^*` whiskers with the inclusions to the
unrestricted derived functor. -/
abbrev flatFppfInverseImageDerivedLQCohFbc_comp_inclusion
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    flatFppfInverseImageDerivedLQCohFbc X ⋙ DerivedQCohFlatFppf.inclusion X ≅
      DerivedLQCohFbc.inclusion X ⋙ flatFppfModuleInverseImage.derived X :=
  FullSubcategory.restrict.compιIso (flatFppfModuleInverseImage.derived X)
    (flatFppfInverseImageDerived_maps_qcoh X)

/-- Restricted derived flat-fppf `g^*` commutes with shifts. -/
instance flatFppfInverseImageDerivedLQCohFbc.instCommShift
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (flatFppfInverseImageDerivedLQCohFbc X).CommShift ℤ :=
  Functor.CommShift.ofComp
    (flatFppfInverseImageDerivedLQCohFbc_comp_inclusion X) ℤ

/-- Restricted derived flat-fppf `g^*` is triangulated. -/
instance flatFppfInverseImageDerivedLQCohFbc.instIsTriangulated
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (flatFppfInverseImageDerivedLQCohFbc X).IsTriangulated :=
  sorry

/-- Derived `g^*` of an fppf `D_{LQCoh^{fbc}}` object vanishes iff the object
has parasitic cohomology. Here `P_X` is `derivedParasitic`. -/
theorem flatFppfInverseImageDerived_isZero_iff_derivedParasitic
    {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] (F : DerivedLQCohFbc X) :
    IsZero ((flatFppfModuleInverseImage.derived X).obj
        ((DerivedLQCohFbc.inclusion X).obj F)) ↔
      derivedParasitic X F :=
  sorry

/-- Derived `Lg_!` sends flat-fppf quasi-coherent cohomology into fppf
`LQCoh^{fbc}` cohomology. -/
theorem flatFppfLowerShriekDerived_maps_lqcohFbc (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (flatFppfStructureSheaf X)) ≤
      (DerivedCategory.cohomologyIn (FppfModules.lqcohFbc X)).inverseImage
        (flatFppfModuleLowerShriek.derived X hL) :=
  sorry

/-- Restricted derived lower shriek
`Lg_! : D_QCoh(𝒪_{X_flat,fppf}) ⥤ D_{LQCoh^{fbc}}(𝒪_X)`. -/
abbrev flatFppfLowerShriekDerivedQCoh (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    DerivedQCohFlatFppf X ⥤ DerivedLQCohFbc X :=
  FullSubcategory.restrict (flatFppfModuleLowerShriek.derived X hL)
    (flatFppfLowerShriekDerived_maps_lqcohFbc X hL)

/-- Restriction of derived flat-fppf `Lg_!` whiskers with the inclusions to
the unrestricted derived functor. -/
abbrev flatFppfLowerShriekDerivedQCoh_comp_inclusion
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    flatFppfLowerShriekDerivedQCoh X hL ⋙ DerivedLQCohFbc.inclusion X ≅
      DerivedQCohFlatFppf.inclusion X ⋙
        flatFppfModuleLowerShriek.derived X hL :=
  FullSubcategory.restrict.compιIso (flatFppfModuleLowerShriek.derived X hL)
    (flatFppfLowerShriekDerived_maps_lqcohFbc X hL)

/-- Homotopy-to-derived flat-fppf inverse image has a total right-derived
functor. -/
instance flatFppfModuleInverseImage.toDerived.hasRightDerived
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ((flatFppfModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (fppfModules X) (up ℤ)) :=
  sorry

/-- Exact derived flat-fppf inverse image is a right-derived functor of its
homotopy presentation. -/
instance flatFppfModuleInverseImage.derived.isRightDerived
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (flatFppfModuleInverseImage.derived X).IsRightDerivedFunctor
      (flatFppfModuleInverseImage X).mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso (fppfModules X) (up ℤ)) :=
  sorry

/-- The homotopy flat-fppf lower-shriek/inverse-image adjunction satisfies the
absolute total-derived pair condition. -/
instance flatFppfModuleLowerShriek.derived.hasPair
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    HasPair
      (G := (flatFppfModuleLowerShriek X).mapHomotopyCategory (up ℤ))
      (F := (flatFppfModuleInverseImage X).mapHomotopyCategory (up ℤ))
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))
      (HomotopyCategory.quasiIso (fppfModules X) (up ℤ))
      (L1 := DerivedCategory.Qh)
      (L2 := DerivedCategory.Qh) :=
  sorry

/-- The total-right-derived flat-fppf inverse image agrees with exact derived
inverse image. -/
def flatFppfModuleInverseImage.totalDerivedIso
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ((flatFppfModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (fppfModules X) (up ℤ)) ≅
      flatFppfModuleInverseImage.derived X :=
  Functor.rightDerivedNatIso
    (((flatFppfModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (fppfModules X) (up ℤ)))
    (flatFppfModuleInverseImage.derived X)
    (((flatFppfModuleInverseImage X).mapHomotopyCategory (up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (fppfModules X) (up ℤ)))
    (flatFppfModuleInverseImage X).mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso (fppfModules X) (up ℤ))
    (Iso.refl _)

/-- Derived flat-fppf `Lg_!` is left adjoint to exact derived inverse image. -/
def flatFppfModuleLowerShriek.derived.adjunction
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    flatFppfModuleLowerShriek.derived X hL ⊣
      flatFppfModuleInverseImage.derived X :=
  (letI := hL
   HasPair.derived
      (Adjunction.mapHomotopyCategoryAdjunction
        (flatFppfModuleLowerShriek.adjunction X))
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))
      (HomotopyCategory.quasiIso (fppfModules X) (up ℤ))).ofNatIsoRight
    (flatFppfModuleInverseImage.totalDerivedIso X)

/-- Restricted derived flat-fppf `Lg_!` is left adjoint to restricted derived
inverse image. -/
def flatFppfLowerShriekDerivedQCoh.adjunction
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    flatFppfLowerShriekDerivedQCoh X hL ⊣
      flatFppfInverseImageDerivedLQCohFbc X :=
  FullSubcategory.adjunction
    (flatFppfModuleLowerShriek.derived X hL)
    (flatFppfModuleInverseImage.derived X)
    (flatFppfModuleLowerShriek.derived.adjunction X hL)
    (flatFppfLowerShriekDerived_maps_lqcohFbc X hL)
    (flatFppfInverseImageDerived_maps_qcoh X)

/-- Restricted derived flat-fppf `g^*` inverts the parasitic Verdier system. -/
theorem flatFppfInverseImageDerivedLQCohFbc_inverts
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derivedParasitic X).trW.IsInvertedBy
      (flatFppfInverseImageDerivedLQCohFbc X) :=
  sorry

/-- Induced functor on the fppf Verdier quotient
`g^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_{X_flat,fppf})`. -/
abbrev flatFppfDerivedQCohInverseImage (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedQCoh X ⥤ DerivedQCohFlatFppf X :=
  VerdierQuotient.Exact.factor (derivedParasitic X)
    (flatFppfInverseImageDerivedLQCohFbc X)
    (flatFppfInverseImageDerivedLQCohFbc_inverts X)

/-- Canonical comparison from the fppf quotient functor followed by induced
`g^*` to restricted derived inverse image. -/
abbrev flatFppfDerivedQCohInverseImage_facIso (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (derivedParasitic X).trW.Q ⋙ flatFppfDerivedQCohInverseImage X ≅
      flatFppfInverseImageDerivedLQCohFbc X :=
  VerdierQuotient.Exact.factor.facIso (derivedParasitic X)
    (flatFppfInverseImageDerivedLQCohFbc X)
    (flatFppfInverseImageDerivedLQCohFbc_inverts X)

/-- Induced flat-fppf `g^*` commutes with shifts. -/
instance flatFppfDerivedQCohInverseImage.instCommShift
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (flatFppfDerivedQCohInverseImage X).CommShift ℤ :=
  VerdierQuotient.Exact.factor.commShift (derivedParasitic X)
    (flatFppfInverseImageDerivedLQCohFbc X)
    (flatFppfInverseImageDerivedLQCohFbc_inverts X)

/-- Induced flat-fppf `g^*` is triangulated. -/
instance flatFppfDerivedQCohInverseImage.instIsTriangulated
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (flatFppfDerivedQCohInverseImage X).IsTriangulated :=
  VerdierQuotient.Exact.factor.isTriangulated (derivedParasitic X)
    (flatFppfInverseImageDerivedLQCohFbc X)
    (flatFppfInverseImageDerivedLQCohFbc_inverts X)

/-- Quasi-inverse `Lg_!` from flat-fppf `D_QCoh` to `D_QCoh(𝒪_X)`, as
restricted `Lg_!` followed by the fppf quotient functor. -/
abbrev flatFppfDerivedQCohLowerShriek (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    DerivedQCohFlatFppf X ⥤ DerivedQCoh X :=
  flatFppfLowerShriekDerivedQCoh X hL ⋙ DerivedQCoh.quotientFunctor X

/-- Restricted `Lg_!` commutes with the fppf quotient functor. -/
instance flatFppfDerivedQCoh_catCommSq_lowerShriek
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    CatCommSq (flatFppfLowerShriekDerivedQCoh X hL)
      (𝟭 (DerivedQCohFlatFppf X))
      (DerivedQCoh.quotientFunctor X)
      (flatFppfDerivedQCohLowerShriek X hL) where
  iso := (Functor.leftUnitor _).symm

/-- Restricted `g^*` commutes with the fppf quotient functor. -/
instance flatFppfDerivedQCoh_catCommSq_inverseImage
    (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    CatCommSq (flatFppfInverseImageDerivedLQCohFbc X)
      (DerivedQCoh.quotientFunctor X)
      (𝟭 (DerivedQCohFlatFppf X))
      (flatFppfDerivedQCohInverseImage X) where
  iso := Functor.rightUnitor _ ≪≫
    (flatFppfDerivedQCohInverseImage_facIso X).symm

/-- Induced adjunction `Lg_! ⊣ g^*` between flat-fppf `D_QCoh` and
`D_QCoh(𝒪_X)`. -/
def flatFppfDerivedQCohLowerShriek.adjunction
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    flatFppfDerivedQCohLowerShriek X hL ⊣
      flatFppfDerivedQCohInverseImage X :=
  (flatFppfLowerShriekDerivedQCoh.adjunction X hL).localization
    (𝟭 (DerivedQCohFlatFppf X))
    (MorphismProperty.isomorphisms (DerivedQCohFlatFppf X))
    (DerivedQCoh.quotientFunctor X)
    (derivedParasitic X).trW
    (flatFppfDerivedQCohLowerShriek X hL)
    (flatFppfDerivedQCohInverseImage X)

/-- The unit `id ⟶ Lg_! ⋙ g^*` is an isomorphism on flat-fppf `D_QCoh`. -/
instance flatFppfDerivedQCohLowerShriek_unit_app_isIso
    {X : GroupoidsOver S} [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    (H : DerivedQCohFlatFppf X) :
    IsIso ((flatFppfDerivedQCohLowerShriek.adjunction X hL).unit.app H) :=
  sorry

/-- The counit `g^* ⋙ Lg_! ⟶ id` is an isomorphism on `D_QCoh(𝒪_X)`. -/
instance flatFppfDerivedQCohLowerShriek_counit_app_isIso
    {X : GroupoidsOver S} [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    (E : DerivedQCoh X) :
    IsIso ((flatFppfDerivedQCohLowerShriek.adjunction X hL).counit.app E) :=
  sorry

/-- Composite of induced `g^*` with the `Lg_!` quasi-inverse is naturally
isomorphic to the identity on `D_QCoh(𝒪_X)`. -/
def flatFppfDerivedQCohInverseImage_comp_lowerShriek
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    flatFppfDerivedQCohInverseImage X ⋙
        flatFppfDerivedQCohLowerShriek X hL ≅
      𝟭 (DerivedQCoh X) :=
  NatIso.ofComponents
    (fun E ↦ asIso
      ((flatFppfDerivedQCohLowerShriek.adjunction X hL).counit.app E))
    (fun f ↦ (flatFppfDerivedQCohLowerShriek.adjunction X hL).counit.naturality f)

/-- Composite of the `Lg_!` quasi-inverse with induced `g^*` is naturally
isomorphic to the identity on flat-fppf `D_QCoh`. -/
def flatFppfDerivedQCohLowerShriek_comp_inverseImage
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    flatFppfDerivedQCohLowerShriek X hL ⋙
        flatFppfDerivedQCohInverseImage X ≅
      𝟭 (DerivedQCohFlatFppf X) :=
  (NatIso.ofComponents
    (fun H ↦ asIso
      ((flatFppfDerivedQCohLowerShriek.adjunction X hL).unit.app H))
    (fun f ↦ (flatFppfDerivedQCohLowerShriek.adjunction X hL).unit.naturality f)).symm

/-- The functors `g^*` and `Lg_!` are mutually inverse between `D_QCoh(𝒪_X)`
and flat-fppf `D_QCoh`. -/
instance flatFppfDerivedQCohInverseImage.instIsEquivalence
    (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))] :
    (flatFppfDerivedQCohInverseImage X).IsEquivalence :=
  Functor.IsEquivalence.mk'
    (flatFppfDerivedQCohLowerShriek X hL)
    (flatFppfDerivedQCohInverseImage_comp_lowerShriek X hL).symm
    (flatFppfDerivedQCohLowerShriek_comp_inverseImage X hL)

end AlgebraicGeometry.AlgebraicStack
