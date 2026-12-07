module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Topology.Sheaf.Cohomology.Cech
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech comparison under finite-intersection acyclicity

The acyclicity condition is an object property of a module sheaf and an indexed open family.  The
comparison theorem concerns the specified augmentation `cechToTotal` into the injective-resolution
Čech total complex. Its quasi-isomorphism property implies invertibility of the resolution-normalized
derived comparison and the usual cohomology comparison.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} {ι : Type u}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

/-- A module is acyclic on the nonempty finite intersections of an indexed family of opens when
its positive-degree module cohomology vanishes on each such intersection. -/
@[stacks 01ET "acyclicity on finite Cech intersections"]
def IsAcyclicOnIntersections (𝒰 : ι → Opens X.carrier) (F : X.Modules) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (n : ℕ) (σ : Fin (n + 1) → ι),
    IsZero (moduleCohomologyAtOpen
      (TopCat.Presheaf.Cech.intersection 𝒰 σ) F q)

/-- A module is underlying-acyclic on the nonempty finite intersections of an indexed family of
opens when the positive-degree cohomology of its underlying additive sheaf vanishes there. -/
@[stacks 01ET "underlying additive acyclicity on finite Cech intersections"]
def IsUnderlyingAcyclicOnIntersections
    (𝒰 : ι → Opens X.carrier) (F : X.Modules) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (n : ℕ) (σ : Fin (n + 1) → ι),
    IsZero (((moduleUnderlyingSheaf X).obj F).H' q
      (TopCat.Presheaf.Cech.intersection 𝒰 σ))

namespace IsAcyclicOnIntersections

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})] in
/-- Unpack module-valued acyclicity at one finite intersection. -/
@[stacks 01ET "module-valued finite-intersection vanishing"]
theorem isZero
    {𝒰 : ι → Opens X.carrier} {F : X.Modules}
    (hF : IsAcyclicOnIntersections 𝒰 F) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (σ : Fin (n + 1) → ι) :
    IsZero (moduleCohomologyAtOpen
      (TopCat.Presheaf.Cech.intersection 𝒰 σ) F q) := sorry

/-- The module and underlying-additive formulations are canonically equivalent. -/
@[stacks 01ET "module/additive finite-intersection acyclicity bridge"]
theorem iff_underlying
    (𝒰 : ι → Opens X.carrier) (F : X.Modules) :
    IsAcyclicOnIntersections 𝒰 F ↔
      IsUnderlyingAcyclicOnIntersections 𝒰 F := sorry

/-- Underlying additive acyclicity on finite intersections implies module-valued acyclicity. -/
@[stacks 01ET "underlying-to-module finite-intersection acyclicity"]
theorem of_underlying
    {𝒰 : ι → Opens X.carrier} {F : X.Modules}
    (hF : IsUnderlyingAcyclicOnIntersections 𝒰 F) :
    IsAcyclicOnIntersections 𝒰 F := sorry

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})] in
/-- Under finite-intersection acyclicity, the specified augmentation β from the Čech complex
into the total complex of the chosen injective resolution is a quasi-isomorphism. -/
@[stacks 01ET "the Cech-to-total augmentation is a quasi-isomorphism on an acyclic cover"]
theorem cechToTotal_quasiIso
    {U : Opens X.carrier} (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)
    {F : X.Modules} (hF : IsAcyclicOnIntersections 𝒰 F) :
    QuasiIso (cechToTotal U (Opens.Cover.overFamily U 𝒰 h𝒰) F) := sorry

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})] in
/-- Extension by zero and derived localization preserve the quasi-isomorphism β. -/
theorem cechToTotalDerived_isIso
    {U : Opens X.carrier} (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)
    {F : X.Modules} (hF : IsAcyclicOnIntersections 𝒰 F) :
    IsIso (cechToTotalDerived U (Opens.Cover.overFamily U 𝒰 h𝒰) F) := by
  let C := ModuleCat.{u} (sectionsRingOnOpen X U)
  let f := (CochainComplex.Plus.extendNat C).map
    (cechToTotal U (Opens.Cover.overFamily U 𝒰 h𝒰) F)
  letI := cechToTotal_quasiIso 𝒰 h𝒰 hF
  have hf : QuasiIso f.hom := by
    change QuasiIso (HomologicalComplex.extendMap
      (cechToTotal U (Opens.Cover.overFamily U 𝒰 h𝒰) F) ComplexShape.embeddingUpNat)
    infer_instance
  have hQ : IsIso (DerivedCategory.Q.map f.hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C f.hom).mpr hf
  haveI : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map f)) :=
    (NatIso.isIso_map_iff (DerivedCategory.Plus.Qh.compInclusionIso C) f).mpr hQ
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι (DerivedCategory.Plus.Q.map f)

/-- Finite-intersection acyclicity makes every resolution-normalized comparison invertible.
The normalization identifies its roof with the specified maps α and β. -/
theorem isIsoAt_comparison
    {U : Opens X.carrier} (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)
    {comparison : Comparison U (Opens.Cover.overFamily U 𝒰 h𝒰)}
    (hc : Comparison.IsNormalized U (Opens.Cover.overFamily U 𝒰 h𝒰) comparison)
    {F : X.Modules} (hF : IsAcyclicOnIntersections 𝒰 F) :
    Comparison.IsIsoAt U (Opens.Cover.overFamily U 𝒰 h𝒰) comparison F := by
  let cover := Opens.Cover.overFamily U 𝒰 h𝒰
  letI : IsIso (cechToTotalDerived U cover F) := cechToTotalDerived_isIso 𝒰 h𝒰 hF
  letI := Comparison.IsNormalized.sectionsToTotal_isIso U cover hc F
  haveI : IsIso (NatTrans.app comparison F ≫
      (derivedTargetResolutionIso U F).hom ≫ sectionsToTotalDerived U cover F) := by
    rw [Comparison.IsNormalized.resolution U cover hc F]
    exact cechToTotalDerived_isIso 𝒰 h𝒰 hF
  haveI : IsIso (NatTrans.app comparison F) :=
    IsIso.of_isIso_comp_right _
      ((derivedTargetResolutionIso U F).hom ≫ sectionsToTotalDerived U cover F)
  intro p
  let H := DerivedCategory.Plus.homologyFunctor
    (ModuleCat.{u} (sectionsRingOnOpen X U)) (p : ℤ)
  have hH : IsIso (H.map (NatTrans.app comparison F)) := by infer_instance
  have hS : IsIso ((derivedSourceHomologyIso U cover p).inv.app F) := by infer_instance
  change IsIso ((derivedSourceHomologyIso U cover p).inv.app F ≫
    H.map (NatTrans.app comparison F))
  exact IsIso.comp_isIso' hS hH

/-- On an acyclic cover it is the fixed canonical comparison, independent of the coefficient
sheaf, whose maps are invertible in every nonnegative degree. -/
theorem isIsoAt_canonical
    {U : Opens X.carrier} (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)
    {F : X.Modules} (hF : IsAcyclicOnIntersections 𝒰 F) :
    Comparison.IsIsoAt U (Opens.Cover.overFamily U 𝒰 h𝒰)
      (Comparison.canonical U (Opens.Cover.overFamily U 𝒰 h𝒰)
        (Opens.Cover.coversTop_overFamily U 𝒰 h𝒰)) F :=
  isIsoAt_comparison 𝒰 h𝒰 (Comparison.canonical_isNormalized U
    (Opens.Cover.overFamily U 𝒰 h𝒰) (Opens.Cover.coversTop_overFamily U 𝒰 h𝒰)) hF

/-- The canonical resolution comparison supplies the existential formulation as a corollary. -/
theorem exists_comparison
    {U : Opens X.carrier} (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)
    {F : X.Modules} (hF : IsAcyclicOnIntersections 𝒰 F) :
    ∃ comparison : Comparison U (Opens.Cover.overFamily U 𝒰 h𝒰),
      Comparison.IsNormalized U (Opens.Cover.overFamily U 𝒰 h𝒰) comparison ∧
        Comparison.IsIsoAt U (Opens.Cover.overFamily U 𝒰 h𝒰) comparison F := by
  exact ⟨Comparison.canonical U (Opens.Cover.overFamily U 𝒰 h𝒰)
      (Opens.Cover.coversTop_overFamily U 𝒰 h𝒰),
    Comparison.canonical_isNormalized U (Opens.Cover.overFamily U 𝒰 h𝒰)
      (Opens.Cover.coversTop_overFamily U 𝒰 h𝒰), isIsoAt_canonical 𝒰 h𝒰 hF⟩

/-- If a module is acyclic on every nonempty finite intersection of an open cover, then its Čech
cohomology is isomorphic to its cohomology on the covered open. -/
@[stacks 01ET "Cech cohomology and sheaf cohomology on an acyclic cover"]
theorem isIsomorphic_cohomology
    {U : Opens X.carrier} (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)
    {F : X.Modules} (hF : IsAcyclicOnIntersections 𝒰 F) (p : ℕ) :
    IsIsomorphic
      (cohomology U (Opens.Cover.overFamily U 𝒰 h𝒰) F p)
      (moduleCohomologyAtOpen U F p) := by
  exact Comparison.IsIsoAt.isIsomorphic_rightDerived U
    (Opens.Cover.overFamily U 𝒰 h𝒰) (isIsoAt_canonical 𝒰 h𝒰 hF) p

end IsAcyclicOnIntersections

end AlgebraicGeometry.RingedSpace.ModuleCech
