module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.KFlat.Pullback
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Isomorphism
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Complex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat complexes and a closed-subspace pushforward

The direct image of a closed subspace is exact and is computed stalkwise by the identity on the
closed support and by the zero module away from it.  This file is the public owner for the
corresponding K-flat model interface.  The statement is kept separate from derived base change so
that model constructions can depend on it without importing any mate or localization machinery.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape TopologicalSpace
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.CochainComplex.IsKFlat

/-- Scalar restriction along a ring isomorphism preserves K-flatness: extension is exact,
and the unbounded change-of-rings projection formula compares the tensor tests. -/
private theorem restrictScalars_isKFlat {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {K : CochainComplex (ModuleCat S) ℤ} (hK : K.IsKFlat) :
    (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (up ℤ)).obj K).IsKFlat := by
  letI : (ModuleCat.extendScalars e.toRingHom).IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  intro M _ hM
  let N := ((ModuleCat.extendScalars e.toRingHom).mapHomologicalComplex (up ℤ)).obj M
  have hN : N.Acyclic := fun n => (hM n).map (ModuleCat.extendScalars e.toRingHom)
  have hT : (HomologicalComplex.tensorObj K N).Acyclic :=
    fun n => (hK hN n).of_iso (β_ N K)
  have hR := (ModuleCat.restrictScalars_acyclic_iff e.toRingHom _).mpr hT
  have hP := fun n => (hR n).of_iso
    (ModuleCat.RestrictScalars.tensorObjExtendIso e.toRingHom K M)
  exact fun n => (hP n).of_iso (β_ _ M)

/-- The exact monoidal inverse of the point-module equivalence preserves K-flatness. -/
private theorem pointSections_isKFlat (R : Type u) [CommRing R]
    {K : CochainComplex (RingedPoint.of R).Modules ℤ} (hK : K.IsKFlat) :
    (((RingedPoint.Module.topSectionsFunctor R).mapHomologicalComplex (up ℤ)).obj K).IsKFlat := by
  let e := (RingedPoint.Module.equivalence R).symm
  letI : e.functor.Monoidal := (RingedPoint.Module.equivalence R).inverseMonoidal
  let F := e.functor
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  intro M _ hM
  let N := (e.inverse.mapHomologicalComplex (up ℤ)).obj M
  have hN : N.Acyclic := fun n => (hM n).map e.inverse
  have hT : (HomologicalComplex.tensorObj N K).Acyclic := hK hN
  have hFT : ((F.mapHomologicalComplex (up ℤ)).obj
      (HomologicalComplex.tensorObj N K)).Acyclic := fun n => (hT n).map F
  letI : IsIso (Functor.Cochain.tensorComparison F N K) :=
    Functor.Cochain.tensorComparison_isIso_of_preservesColimits F N K
  let i := (e.mapHomologicalComplex (up ℤ)).counitIso.app M
  exact fun n => (hFT n).of_iso
    ((asIso (Functor.Cochain.tensorComparison F N K)).symm ≪≫
      tensorIso i (Iso.refl _))

/-- On a ringed point, the explicit point-module stalk comparison identifies the stalk
with scalar extension of the top-section model. -/
private theorem pointStalk_isKFlat (R : Type u) [CommRing R]
    {K : CochainComplex (RingedPoint.of R).Modules ℤ} (hK : K.IsKFlat) :
    (RingedSpace.stalkComplex K RingedPoint.point).IsKFlat := by
  letI : (RingedPoint.Module.functor R).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI : (RingedSpace.stalkModuleFunctor (X := RingedPoint.of R) RingedPoint.point).Additive :=
    SheafOfModules.stalkFunctorOfCommRing_additive (RingedPoint.of R).sheaf RingedPoint.point
  letI : (RingedPoint.Module.stalkFunctor R).PreservesZeroMorphisms :=
    inferInstanceAs (RingedPoint.Module.functor R ⋙
      RingedSpace.stalkModuleFunctor (X := RingedPoint.of R) RingedPoint.point).PreservesZeroMorphisms
  let e := RingedPoint.Module.equivalence R
  let N := (e.inverse.mapHomologicalComplex (up ℤ)).obj K
  have hN : N.IsKFlat := pointSections_isKFlat R hK
  let i := (RingedSpace.stalkComplexFunctor (up ℤ) RingedPoint.point).mapIso
    ((e.mapHomologicalComplex (up ℤ)).counitIso.app K)
  exact _root_.CochainComplex.IsKFlat.of_iso
    (_root_.CochainComplex.IsKFlat.extendScalars hN (RingedPoint.stalkIso R).inv.hom)
    ((NatIso.mapHomologicalComplex (RingedPoint.Module.stalkFunctorIso R) (up ℤ)).app N ≪≫ i)

/-- K-flatness passes to classical stalk complexes, using pullback to the ringed point
and the canonical identity of its coefficient ring with the original stalk ring. -/
private theorem stalk_isKFlat {X : RingedSpace.{u}} {K : CochainComplex X.Modules ℤ}
    (hK : K.IsKFlat) (x : X) : (RingedSpace.stalkComplex K x).IsKFlat := by
  let L := ((RingedSpace.Hom.pullback (pointInclusion x)).mapHomologicalComplex (up ℤ)).obj K
  have hL : L.IsKFlat := RingedSpace.CochainComplex.IsKFlat.pullback (pointInclusion x) hK
  have hs := pointStalk_isKFlat (X.presheaf.stalk x) hL
  let i := (NatIso.mapHomologicalComplex
    (RingedSpace.Hom.pullbackStalkNatIso (pointInclusion x) PUnit.unit) (up ℤ)).app K
  have hE := _root_.CochainComplex.IsKFlat.of_iso hs i.symm
  rw [RingedSpace.pointInclusion_stalkMap_eq_stalkIso_inv x] at hE
  let e := (PointRingedSpace.stalkIso x).symm.commRingCatIsoToRingEquiv
  have hR := restrictScalars_isKFlat e hE
  letI : (ModuleCat.extendScalars e.toRingHom).IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right
  let j := (NatIso.mapHomologicalComplex
    (asIso (ModuleCat.extendRestrictScalarsAdj e.toRingHom).unit) (up ℤ)).app
      (RingedSpace.stalkComplex K x)
  exact _root_.CochainComplex.IsKFlat.of_iso hR j.symm

/-- The specified linear comparison is invertible because its underlying additive map
is the inducing-map stalk comparison. -/
private theorem linearComparison_isIso {X : RingedSpace.{u}} (Z : Closeds X)
    (F : (RingedSpace.ClosedSubset.ringedSpace X Z).Modules)
    (z : RingedSpace.ClosedSubset.ringedSpace X Z) :
    IsIso (RingedSpace.ClosedSubset.Inclusion.pushforwardStalkLinearComparison X Z F z) := by
  let U := forget₂ (ModuleCat (X.presheaf.stalk z.1)) AddCommGrpCat
  haveI : IsIso (U.map
      (RingedSpace.ClosedSubset.Inclusion.pushforwardStalkLinearComparison X Z F z)) := by
    change IsIso (RingedSpace.ClosedSubset.Inclusion.pushforwardStalkComparison X Z F z)
    exact RingedSpace.ClosedSubset.Inclusion.pushforwardStalkComparison_isIso X Z F z
  exact isIso_of_reflects_iso _ U

/-- Lift the canonical linear stalk comparison and its naturality to actual complexes. -/
private def pushforwardComplexIso {X : RingedSpace.{u}} (Z : Closeds X)
    (K : CochainComplex (RingedSpace.ClosedSubset.ringedSpace X Z).Modules ℤ)
    (z : RingedSpace.ClosedSubset.ringedSpace X Z) :
    RingedSpace.stalkComplex
      (((RingedSpace.Hom.pushforward (RingedSpace.ClosedSubset.inclusionHom X Z)).mapHomologicalComplex
        (up ℤ)).obj K) z.1 ≅
      ((ModuleCat.restrictScalars (RingedSpace.ClosedSubset.stalkRingIso X Z z).hom.hom).mapHomologicalComplex
        (up ℤ)).obj (RingedSpace.stalkComplex K z) := by
  let i : RingedSpace.Hom.pushforward (RingedSpace.ClosedSubset.inclusionHom X Z) ⋙
        RingedSpace.stalkModuleFunctor z.1 ≅
      RingedSpace.stalkModuleFunctor z ⋙
        ModuleCat.restrictScalars (RingedSpace.ClosedSubset.stalkRingIso X Z z).hom.hom :=
    NatIso.ofComponents
      (fun F => @asIso _ _ _ _
        (RingedSpace.ClosedSubset.Inclusion.pushforwardStalkLinearComparison X Z F z)
        (linearComparison_isIso Z F z)) (by
          intro F G φ
          ext m
          exact RingedSpace.ClosedSubset.Inclusion.pushforwardStalkComparison_naturality X Z φ z m)
  exact (NatIso.mapHomologicalComplex i (up ℤ)).app K

private abbrev tensorBicomplex {X : RingedSpace.{u}} (M K : CochainComplex X.Modules ℤ) :=
  (((curriedTensor X.Modules).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj M).obj K

set_option backward.isDefEq.respectTransparency false in
/-- The tensor-stalk comparison in every bidegree; both differential equations follow
from the naturality of the module-level comparison. -/
private def stalkTensorBicomplexComparison {X : RingedSpace.{u}}
    (M K : CochainComplex X.Modules ℤ) (x : X) :
    ((RingedSpace.stalkModuleFunctor x).mapHomologicalComplex₂ (up ℤ) (up ℤ)).obj
        (tensorBicomplex M K) ⟶
      ((((curriedTensor (ModuleCat (X.presheaf.stalk x))).mapBifunctorHomologicalComplex
        (up ℤ) (up ℤ)).obj (RingedSpace.stalkComplex M x)).obj
          (RingedSpace.stalkComplex K x)) :=
  HomologicalComplex₂.homMk
    (fun pq => RingedSpace.Tensor.Stalk.comparison (M.X pq.1) (K.X pq.2) x)
    (by
      intro p p' q h
      change RingedSpace.Tensor.Stalk.comparison (M.X p) (K.X q) x ≫
          (RingedSpace.moduleStalkHom x (M.d p p') ▷ RingedSpace.stalkModuleCat (K.X q) x) =
        RingedSpace.moduleStalkHom x (M.d p p' ▷ K.X q) ≫
          RingedSpace.Tensor.Stalk.comparison (M.X p') (K.X q) x
      simpa using (RingedSpace.Tensor.Stalk.comparison_naturality
        (M.d p p') (𝟙 (K.X q)) x).w.symm)
    (by
      intro p q q' h
      change RingedSpace.Tensor.Stalk.comparison (M.X p) (K.X q) x ≫
          (RingedSpace.stalkModuleCat (M.X p) x ◁ RingedSpace.moduleStalkHom x (K.d q q')) =
        RingedSpace.moduleStalkHom x (M.X p ◁ K.d q q') ≫
          RingedSpace.Tensor.Stalk.comparison (M.X p) (K.X q') x
      simpa using (RingedSpace.Tensor.Stalk.comparison_naturality
        (𝟙 (M.X p)) (K.d q q') x).w.symm)

/-- Invertibility is checked on the specified comparison in each bidegree. -/
private theorem stalkTensorBicomplexComparison_isIso {X : RingedSpace.{u}}
    (M K : CochainComplex X.Modules ℤ) (x : X) :
    IsIso (stalkTensorBicomplexComparison M K x) := by
  letI (p q : ℤ) : IsIso (((stalkTensorBicomplexComparison M K x).f p).f q) :=
    RingedSpace.Tensor.Stalk.comparison_isIso (M.X p) (K.X q) x
  haveI (p : ℤ) : IsIso ((stalkTensorBicomplexComparison M K x).f p) :=
    HomologicalComplex.Hom.isIso_of_components _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Stalks commute with the unbounded tensor totalization. The inverse comes from the
canonical total comparison, whose invertibility follows from preservation of all coproducts. -/
private def tensorStalkIso {X : RingedSpace.{u}} (M K : CochainComplex X.Modules ℤ) (x : X) :
    RingedSpace.stalkComplex (HomologicalComplex.tensorObj M K) x ≅
      HomologicalComplex.tensorObj (RingedSpace.stalkComplex M x) (RingedSpace.stalkComplex K x) := by
  let F := RingedSpace.stalkModuleFunctor x
  let B := tensorBicomplex M K
  letI : F.Additive := SheafOfModules.stalkFunctorOfCommRing_additive X.sheaf x
  let e := @asIso _ _ _ _ (stalkTensorBicomplexComparison M K x)
    (stalkTensorBicomplexComparison_isIso M K x)
  letI : ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).obj B).HasTotal (up ℤ) :=
    HomologicalComplex₂.hasTotal_of_iso e.symm (up ℤ)
  letI : PreservesColimits F :=
    (PresheafOfModules.Skyscraper.sheafAdjunctionOfCommRing X.sheaf x).leftAdjoint_preservesColimits
  letI := preservesSmallestColimits_of_preservesColimits F
  letI : IsIso (HomologicalComplex₂.Total.Map.Comparison.hom F B (up ℤ)) :=
    HomologicalComplex₂.Total.Map.Comparison.isIso_of_preservesColimits F B (up ℤ)
  exact (asIso (HomologicalComplex₂.Total.Map.Comparison.hom F B (up ℤ))).symm ≪≫
    HomologicalComplex₂.total.mapIso e (up ℤ)

/-- Transport the additive zero stalk away from the closed support to the intrinsic
module-valued pushforward. -/
private theorem pushforwardStalk_isZero {X : RingedSpace.{u}} (Z : Closeds X)
    (F : (RingedSpace.ClosedSubset.ringedSpace X Z).Modules) (x : X)
    (hx : x ∉ (Z : Set X)) :
    IsZero (RingedSpace.stalkModuleCat
      ((RingedSpace.Hom.pushforward (RingedSpace.ClosedSubset.inclusionHom X Z)).obj F) x) := by
  let E := RingedSpace.ClosedSubset.moduleEquivalence X Z
  have h := RingedSpace.ClosedSubset.pushforwardStalk_isZero_of_not_mem X Z
    (E.functor.obj F) x hx
  have hz : IsZero (RingedSpace.stalkModuleCat
      ((RingedSpace.ClosedSubset.pushforward X (Z : Set X)).obj (E.functor.obj F)) x) :=
    ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h)
  exact hz.of_iso ((RingedSpace.stalkModuleFunctor x).mapIso
    (((RingedSpace.ClosedSubset.Inclusion.pushforwardIso X Z).app F).symm))

variable {X : RingedSpace.{u}} (Z : TopologicalSpace.Closeds X)

/-- The exact direct image from a closed subspace preserves K-flat cochain models.

The proof uses the canonical linear comparison on the closed support and zero stalks away from
it, commutes totalized tensor products with stalks, and detects acyclicity on stalks. -/
@[stacks 0G78 "closed-subspace pushforward preserves K-flat models"]
theorem pushforward {K : CochainComplex (ClosedSubset.ringedSpace X Z).Modules ℤ}
    (hK : K.IsKFlat) :
    (((RingedSpace.Hom.pushforward (ClosedSubset.inclusionHom X Z)).mapHomologicalComplex
      (up ℤ)).obj K).IsKFlat := by
  let P := (RingedSpace.Hom.pushforward (RingedSpace.ClosedSubset.inclusionHom X Z)).mapHomologicalComplex
    (up ℤ)
  intro M _ hM
  change (HomologicalComplex.tensorObj M (P.obj K)).Acyclic
  have hst (x : X) :
      (RingedSpace.stalkComplex (HomologicalComplex.tensorObj M (P.obj K)) x).Acyclic := by
    have ht : (HomologicalComplex.tensorObj
        (RingedSpace.stalkComplex M x) (RingedSpace.stalkComplex (P.obj K) x)).Acyclic := by
      by_cases hx : x ∈ (Z : Set X)
      · let z : RingedSpace.ClosedSubset.ringedSpace X Z := ⟨x, hx⟩
        have hKz := restrictScalars_isKFlat
          (RingedSpace.ClosedSubset.stalkRingIso X Z z).commRingCatIsoToRingEquiv
          (stalk_isKFlat hK z)
        have hPz : (RingedSpace.stalkComplex (P.obj K) x).IsKFlat :=
          _root_.CochainComplex.IsKFlat.of_iso hKz (pushforwardComplexIso Z K z).symm
        exact hPz (fun n => RingedSpace.moduleStalkShortComplex_exact (M.sc n) x (hM n))
      · intro n
        apply HomologicalComplex.ExactAt.of_isZero
        apply (IsZero.iff_id_eq_zero _).mpr
        apply HomologicalComplex₂.total.hom_ext
        intro p q hpq
        exact ((tensorLeft (RingedSpace.stalkModuleCat (M.X p) x)).map_isZero
          (pushforwardStalk_isZero Z (K.X q) x hx)).eq_of_src _ _
    exact fun n => (ht n).of_iso (tensorStalkIso M (P.obj K) x).symm
  intro n
  apply (RingedSpace.exact_iff_moduleStalkShortComplex_exact _).mpr
  intro x
  exact hst x n

end AlgebraicGeometry.RingedSpace.ClosedSubset.CochainComplex.IsKFlat

end
