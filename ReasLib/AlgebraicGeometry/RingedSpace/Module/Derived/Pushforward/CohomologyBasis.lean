module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Preadditive.HomCongr
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basis-local criteria for derived pushforward cohomology

Negative cohomology vanishing is recorded first as a reusable predicate on the canonical preimage
cohomology presheaf.  The internal-Hom specialization is a separate bridge, so the cohomological
local-to-global API does not require a closed monoidal structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.MonoidalClosed
open scoped CartesianClosed DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.CohomologyBasis

attribute [local instance] RingedSpace.Modules.isGrothendieckAbelian

variable {X Y : RingedSpace.{u}}

/-- A presheaf which is zero on a topological basis has zero associated sheaf.
The zero endomorphism is locally bijective, including over the empty open. -/
theorem sheafificationIsZeroOfBasis
    (P : (Opens Y.carrier)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {𝓑 : Set (Opens Y.carrier)} (h𝓑 : Opens.IsBasis 𝓑)
    (hP : ∀ V ∈ 𝓑, IsZero (P.obj (op V))) :
    IsZero ((presheafToSheaf (Opens.grothendieckTopology Y.carrier)
      AddCommGrpCat.{u}).obj P) := by
  let J := Opens.grothendieckTopology Y.carrier
  let z : P ⟶ P := 0
  letI : Presheaf.IsLocallyInjective J z := ⟨by
    intro U x y _
    intro t ht
    obtain ⟨V, hV, htV, hVU⟩ := Opens.isBasis_iff_nbhd.mp h𝓑 ht
    refine ⟨V, homOfLE hVU, ?_, htV⟩
    exact (ConcreteCategory.congr_hom ((hP V hV).eq_of_tgt
      (𝟙 (P.obj (op V))) 0) (P.map (homOfLE hVU).op x)).trans
      (ConcreteCategory.congr_hom ((hP V hV).eq_of_tgt
        (𝟙 (P.obj (op V))) 0) (P.map (homOfLE hVU).op y)).symm⟩
  letI : Presheaf.IsLocallySurjective J z := ⟨by
    intro U x t ht
    obtain ⟨V, hV, htV, hVU⟩ := Opens.isBasis_iff_nbhd.mp h𝓑 ht
    refine ⟨V, homOfLE hVU, ⟨0, ?_⟩, htV⟩
    exact (ConcreteCategory.congr_hom ((hP V hV).eq_of_tgt
      (𝟙 (P.obj (op V))) 0) (P.map (homOfLE hVU).op x)).symm⟩
  have hz := (J.W_iff z).mp (J.W_of_isLocallyBijective z)
  haveI : IsIso (0 : (presheafToSheaf J AddCommGrpCat.{u}).obj P ⟶
      (presheafToSheaf J AddCommGrpCat.{u}).obj P) := by
    simpa only [z, Functor.map_zero] using hz
  exact ((isIsoZero_iff_source_target_isZero
    ((presheafToSheaf J AddCommGrpCat.{u}).obj P)
    ((presheafToSheaf J AddCommGrpCat.{u}).obj P)).mp inferInstance).1

/-- Basiswise vanishing in every negative degree for hypercohomology over inverse-image opens. -/
@[stacks 0D66 "basiswise negative preimage cohomology vanishing"]
def Negative (f : X ⟶ Y) (𝓑 : Set (Opens Y.carrier)) (K : ModuleDerived X) : Prop :=
  ∀ ⦃V : Opens Y.carrier⦄, V ∈ 𝓑 → ∀ i : ℤ, i < 0 →
    IsZero (moduleOpenHypercohomology X (preimageOpen f V) K i)

/-- The basiswise hypercohomology hypothesis also vanishes objectwise in the canonical preimage
cohomology presheaf model. -/
@[stacks 0D66 "basiswise preimage cohomology presheaf vanishing"]
theorem Negative.presheafObjIsZero
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) {V : Opens Y.carrier} (hV : V ∈ 𝓑)
    (i : ℤ) (hi : i < 0) :
    IsZero ((Pushforward.Cohomology.preimagePresheaf f K i).obj (op V)) := by
  obtain ⟨e⟩ := Pushforward.Cohomology.preimagePresheaf_obj_isomorphic_openHypercohomology
    f K i V
  exact (hK hV i hi).of_iso e

/-- Stacks 0D66 (1): basiswise negative preimage cohomology forces the negative cohomology
objects of the derived pushforward to vanish. -/
@[stacks 0D66 "negative cohomology of a derived pushforward"]
theorem Negative.pushforwardIsZero
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) (h𝓑 : Opens.IsBasis 𝓑) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((moduleDerivedPushforward f).obj K)) := by
  obtain ⟨e⟩ := Pushforward.Cohomology.sheafification_isomorphic_pushforwardCohomology f K i
  have h := (sheafificationIsZeroOfBasis (Pushforward.Cohomology.preimagePresheaf f K i)
    h𝓑 (fun V hV => hK.presheafObjIsZero hV i hi)).of_iso e.symm
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (RingedSite.Hom.ModuleDerived.underlyingSheafFunctor Y.opensRingedSite).map_injective
  simpa using (IsZero.iff_id_eq_zero _).mp h

/-- Under the same hypothesis, the underlying additive negative cohomology sheaf of the derived
pushforward is zero. -/
@[stacks 0D66 "underlying negative cohomology sheaf of a derived pushforward"]
theorem Negative.underlyingPushforwardIsZero
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) (h𝓑 : Opens.IsBasis 𝓑) (i : ℤ) (hi : i < 0) :
    IsZero (RingedSite.Hom.ModuleDerived.underlyingCohomologySheaf Y.opensRingedSite
      ((moduleDerivedPushforward f).obj K) i) := by
  exact Functor.map_isZero
    (RingedSite.Hom.ModuleDerived.underlyingSheafFunctor Y.opensRingedSite)
    (hK.pushforwardIsZero h𝓑 i hi)

/-- Stacks 0D66 (2): basiswise negative vanishing extends to every open subset. -/
@[stacks 0D66 "negative preimage cohomology on every open"]
theorem Negative.allOpens
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) (h𝓑 : Opens.IsBasis 𝓑)
    (V : Opens Y.carrier) (i : ℤ) (hi : i < 0) :
    IsZero (moduleOpenHypercohomology X (preimageOpen f V) K i) := by
  have h := RingedSite.Hom.ModuleDerived.cohomologyPresheaf_isZero_of_neg
    Y.opensRingedSite ((moduleDerivedPushforward f).obj K)
    (fun j hj => hK.pushforwardIsZero h𝓑 j hj) i hi
  have hV := Functor.map_isZero ((evaluation _ AddCommGrpCat.{u}).obj (op V)) h
  exact hV.of_iso ((Pushforward.Cohomology.pushforwardOpenHypercohomologyIso
    f K i).app (op V)).symm

/-- Presheaf-model companion to `Negative.allOpens`. -/
@[stacks 0D66 "negative preimage cohomology presheaf on every open"]
theorem Negative.presheafAllOpens
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) (h𝓑 : Opens.IsBasis 𝓑)
    (V : Opens Y.carrier) (i : ℤ) (hi : i < 0) :
    IsZero ((Pushforward.Cohomology.preimagePresheaf f K i).obj (op V)) := by
  exact (hK.allOpens h𝓑 V i hi).of_iso
    ((Pushforward.Cohomology.preimageOpenHypercohomologyIso f K i).app (op V))

/-- The actual degree-zero map to sections of the cohomology sheaf of `Rf_*K`:
Leray followed by the cocycle-class comparison on the specified replacement. -/
def zeroComparison (f : X ⟶ Y) (K : ModuleDerived X) :
    Pushforward.Cohomology.preimagePresheaf f K 0 ⟶
      (RingedSite.Hom.ModuleDerived.underlyingCohomologySheaf Y.opensRingedSite
        ((moduleDerivedPushforward f).obj K) 0).obj :=
  Pushforward.Cohomology.preimagePushforwardComparison f K 0 ≫
    RingedSite.Hom.ModuleDerived.cohomologyPresheafComparison Y.opensRingedSite
      ((moduleDerivedPushforward f).obj K) 0

set_option backward.isDefEq.respectTransparency false in
/-- Computation of the zero comparison on the canonical K-injective model. -/
theorem zeroComparison_model (f : X ⟶ Y) (K : ModuleDerived X) :
    zeroComparison f K =
      Pushforward.Cohomology.preimagePushforwardComparison f K 0 ≫
      (RingedSite.Hom.ModuleDerived.cohomologyPresheafModelIso Y.opensRingedSite
        ((moduleDerivedPushforward f).obj K) 0).hom ≫
      Functor.Derived.CohomologyComparison.homologyComparison
        (RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor Y.opensRingedSite)
        ((RingedSite.Hom.ModuleDerived.cohomologyPresheafModel Y.opensRingedSite
          ((moduleDerivedPushforward f).obj K)).sc 0) ≫
      (RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor Y.opensRingedSite).map
        (RingedSite.Hom.ModuleDerived.cohomologyPresheafModelHomologyIso Y.opensRingedSite
          ((moduleDerivedPushforward f).obj K) 0).hom := by
  simp only [zeroComparison, RingedSite.Hom.ModuleDerived.cohomologyPresheafComparison]

/-- The H0 calculation commutes with every open restriction. -/
@[reassoc]
theorem zeroComparison_restriction (f : X ⟶ Y) (K : ModuleDerived X)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (Pushforward.Cohomology.preimagePresheaf f K 0).map (homOfLE i).op ≫
        (zeroComparison f K).app (op U) =
      (zeroComparison f K).app (op V) ≫
        (RingedSite.Hom.ModuleDerived.underlyingCohomologySheaf Y.opensRingedSite
          ((moduleDerivedPushforward f).obj K) 0).obj.map (homOfLE i).op :=
  (zeroComparison f K).naturality (homOfLE i).op

/-- Basiswise negative vanishing makes the specified H0 map invertible. -/
theorem Negative.zeroComparison_isIso
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) (h𝓑 : Opens.IsBasis 𝓑) :
    IsIso (zeroComparison f K) := by
  letI := RingedSite.Hom.ModuleDerived.cohomologyPresheafComparison_zero_isIso
    Y.opensRingedSite ((moduleDerivedPushforward f).obj K)
    (fun i hi => hK.pushforwardIsZero h𝓑 i hi)
  unfold zeroComparison
  rw [← Pushforward.Cohomology.preimagePushforwardIso_hom]
  infer_instance

/-- On each open the H0 calculation is bijective, including the empty open. -/
theorem Negative.zeroComparison_bijective
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) (h𝓑 : Opens.IsBasis 𝓑) (V : Opens Y.carrier) :
    Function.Bijective ((zeroComparison f K).app (op V)) := by
  letI := hK.zeroComparison_isIso h𝓑
  exact ConcreteCategory.bijective_of_isIso _

/-- Stacks 0D66 (3): degree-zero preimage cohomology is already a sheaf when negative cohomology
vanishes on a basis. -/
@[stacks 0D66 "sheafness of degree-zero preimage cohomology"]
theorem Negative.zeroIsSheaf
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K : ModuleDerived X}
    (hK : Negative f 𝓑 K) (h𝓑 : Opens.IsBasis 𝓑) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y.carrier)
      (Pushforward.Cohomology.preimagePresheaf f K 0) := by
  letI := hK.zeroComparison_isIso h𝓑
  exact (Presheaf.isSheaf_of_iso_iff (asIso (zeroComparison f K))).mpr
    (RingedSite.Hom.ModuleDerived.underlyingCohomologySheaf Y.opensRingedSite
      ((moduleDerivedPushforward f).obj K) 0).property

/-- Basiswise vanishing of negative shifted morphisms after canonical derived restriction to the
inverse-image opens. -/
@[stacks 0D66 "basiswise negative Ext vanishing on inverse-image opens"]
def NegativeExt (f : X ⟶ Y) (𝓑 : Set (Opens Y.carrier))
    (K L : ModuleDerived X) : Prop :=
  ∀ ⦃V : Opens Y.carrier⦄, V ∈ 𝓑 → ∀ i : ℤ, i < 0 →
    IsZero (AddCommGrpCat.of
      (Ext⁽i⁾((moduleRestrictionToOpenDerived X (preimageOpen f V)).obj K,
        (moduleRestrictionToOpenDerived X (preimageOpen f V)).obj L)))

/-- Chosen restricted-complex representatives give the same basiswise negative Ext condition as
canonical derived restriction. -/
@[stacks 0D66 "negative Ext for restricted representatives"]
theorem NegativeExt.iffRepresentative
    (f : X ⟶ Y) (𝓑 : Set (Opens Y.carrier)) (K L : ModuleDerived X) :
    NegativeExt f 𝓑 K L ↔
      ∀ ⦃V : Opens Y.carrier⦄, V ∈ 𝓑 → ∀ i : ℤ, i < 0 →
        IsZero (AddCommGrpCat.of
          (Ext⁽i⁾(restrictedModuleDerivedOnOpen X (preimageOpen f V) K,
            restrictedModuleDerivedOnOpen X (preimageOpen f V) L))) := by
  constructor
  · intro h V hV i hi
    exact (h hV i hi).of_iso
      (Iso.homCongrAddEquiv
        (OpenSubspace.Restriction.derivedObjIsoRestricted X (preimageOpen f V) K)
        ((shiftFunctor _ i).mapIso
          (OpenSubspace.Restriction.derivedObjIsoRestricted X (preimageOpen f V) L))).toAddCommGrpIso.symm
  · intro h V hV i hi
    exact (h hV i hi).of_iso
      (Iso.homCongrAddEquiv
        (OpenSubspace.Restriction.derivedObjIsoRestricted X (preimageOpen f V) K)
        ((shiftFunctor _ i).mapIso
          (OpenSubspace.Restriction.derivedObjIsoRestricted X (preimageOpen f V) L))).toAddCommGrpIso

/-- Stacks 0D66 (4): basiswise negative Ext vanishing extends to every inverse-image open. -/
@[stacks 0D66 "negative Ext vanishing on every inverse-image open"]
theorem NegativeExt.allOpens
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K L : ModuleDerived X}
    (hKL : NegativeExt f 𝓑 K L) (h𝓑 : Opens.IsBasis 𝓑)
    (V : Opens Y.carrier) (i : ℤ) (hi : i < 0) :
    IsZero (AddCommGrpCat.of
      (Ext⁽i⁾((moduleRestrictionToOpenDerived X (preimageOpen f V)).obj K,
        (moduleRestrictionToOpenDerived X (preimageOpen f V)).obj L))) := sorry

/-- Negative local Ext vanishing is the negative preimage-cohomology condition for the derived
internal Hom, right adjoint to the canonical K-flat derived tensor product. -/
@[stacks 0D66 "negative Ext as negative internal-Hom cohomology"]
theorem NegativeExt.toInternalHom
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] [MonoidalClosed (ModuleDerived X)]
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K L : ModuleDerived X}
    (hKL : NegativeExt f 𝓑 K L) : Negative f 𝓑 (K ⟹ L) := sorry

/-- Stacks 0D66 (5): the degree-zero preimage internal-Hom presheaf is a sheaf under basiswise
negative Ext vanishing. The tensor product is the canonical K-flat derived tensor; only its
closed structure may be chosen. -/
@[stacks 0D66 "sheafness of the local derived-Hom presheaf"]
theorem NegativeExt.zeroInternalHomIsSheaf
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] [MonoidalClosed (ModuleDerived X)]
    {f : X ⟶ Y} {𝓑 : Set (Opens Y.carrier)} {K L : ModuleDerived X}
    (hKL : NegativeExt f 𝓑 K L) (h𝓑 : Opens.IsBasis 𝓑) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y.carrier)
      (Pushforward.Cohomology.preimagePresheaf f (K ⟹ L) 0) := by
  exact (hKL.toInternalHom).zeroIsSheaf h𝓑

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.CohomologyBasis

end
