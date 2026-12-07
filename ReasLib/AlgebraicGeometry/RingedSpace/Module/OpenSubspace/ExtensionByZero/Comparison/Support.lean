module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk

@[expose] public section

/-!
# Comparing extension by zero with open pushforward under support conditions

The canonical comparison from derived extension by zero to derived open pushforward is invertible
when the cohomology of the input is supported on the inverse image of a closed subset contained in
the open subspace.
-/

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

variable {X : RingedSpace.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- At a point of an open subspace, restriction preserves and reflects support. -/
theorem mem_support_restriction_iff (V : Opens X.carrier) (M : X.Modules) (x : V) :
    x ∈ moduleSupport ((moduleRestrictionToOpen X V).obj M) ↔
      x.1 ∈ moduleSupport M := by
  letI := OpenSubspace.preservesSheafificationForgetCommRing X V
  let G := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let S := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of V) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let e := TopCat.Sheaf.stalkPullbackIso V.inclusion' G x ≪≫
    S.mapIso ((V.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).app G) ≪≫
      S.mapIso ((OpenSubspace.restrictionToSheafIso X V).app M).symm
  rw [SheafOfModules.mem_support_iff, SheafOfModules.mem_support_iff]
  exact not_congr ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

/-- A derived module with empty cohomological support is zero. -/
theorem isZero_of_isSupportedOn_empty (K : ModuleDerived X)
    (hK : IsSupportedOn K ∅) : Limits.IsZero K := by
  have hH (q : ℤ) : Limits.IsZero ((DerivedCategory.homologyFunctor X.Modules q).obj K) := by
    apply (isZero_iff_stalkModuleCat_isZero _).mpr
    intro x
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun a b ↦ ?_⟩
    have hz (m : stalkModuleCat ((DerivedCategory.homologyFunctor X.Modules q).obj K) x) :
        m = 0 := by
      by_contra hm
      exact (isSupportedOn_iff K ∅).mp hK q
        ((mem_moduleSupport_iff _ x).mpr ⟨m, hm⟩)
    exact (hz a).trans (hz b).symm
  have hIso : IsIso (0 : K ⟶ K) := by
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro q
    rw [Functor.map_zero]
    exact (Limits.isIsoZero_iff_source_target_isZero _ _).mpr ⟨hH q, hH q⟩
  exact ((Limits.isIsoZero_iff_source_target_isZero K K).mp hIso).1

/-- Restriction to an open disjoint from the cohomological support is zero. -/
theorem restrict_isZero_of_isSupportedOn (K : ModuleDerived X) (T : Set X)
    (hK : IsSupportedOn K T) (V : Opens X.carrier)
    (hTV : Disjoint T (V : Set X)) :
    Limits.IsZero ((moduleRestrictionToOpenDerived X V).obj K) := by
  apply isZero_of_isSupportedOn_empty
  have h := OpenSubspace.Restriction.derived_isSupportedOn X V K T hK
  have he : (X.ofRestrict V.isOpenEmbedding).hom.base ⁻¹' T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hTV hx x.2
  rwa [he] at h

set_option backward.isDefEq.respectTransparency false in
/-- Restrictions to a covering family detect zero derived modules. -/
theorem isZero_of_restrict_isZero
    {I : Type v} (V : I → Opens X.carrier) (hV : IsOpenCover V)
    (K : ModuleDerived X)
    (hK : ∀ i, Limits.IsZero ((moduleRestrictionToOpenDerived X (V i)).obj K)) :
    Limits.IsZero K := by
  apply isZero_of_isSupportedOn_empty
  apply (isSupportedOn_iff K ∅).mpr
  intro q x hx
  obtain ⟨i, hi⟩ := hV.exists_mem x
  have hz := (DerivedCategory.homologyFunctor _ q).map_isZero (hK i)
  have hM := hz.of_iso ((OpenSubspace.Restriction.exact X (V i)).homologyIso K q).symm
  have hx' : (⟨x, hi⟩ : V i) ∈
      moduleSupport ((moduleRestrictionToOpen X (V i)).obj
        ((DerivedCategory.homologyFunctor X.Modules q).obj K)) :=
    (OpenSubspace.Restriction.mem_support_restriction_iff (V i) _ ⟨x, hi⟩).mpr hx
  have hz' := (isZero_iff_stalkModuleCat_isZero _).mp hM (⟨x, hi⟩ : V i)
  obtain ⟨m, hm⟩ := (mem_moduleSupport_iff
    (X := X.restrict (V i).isOpenEmbedding) _ (⟨x, hi⟩ : V i)).mp hx'
  exact hm (@Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp hz') m 0)

/-- Restrictions to a covering family jointly reflect invertibility. -/
theorem isIso_of_restrict_isIso
    {I : Type v} (V : I → Opens X.carrier) (hV : IsOpenCover V)
    {K L : ModuleDerived X} (f : K ⟶ L)
    (hf : ∀ i, IsIso ((moduleRestrictionToOpenDerived X (V i)).map f)) :
    IsIso f := by
  obtain ⟨N, b, c, hT⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle f
  apply (CategoryTheory.Pretriangulated.Triangle.isZero₃_iff_isIso₁
    (CategoryTheory.Pretriangulated.Triangle.mk f b c) hT).mp
  apply isZero_of_restrict_isZero V hV N
  intro i
  let R := moduleRestrictionToOpenDerived X (V i)
  exact CategoryTheory.Pretriangulated.Triangle.isZero₃_of_isIso₁
    (R.mapTriangle.obj (CategoryTheory.Pretriangulated.Triangle.mk f b c))
    (R.map_distinguished _ hT) (hf i)

/-- Open direct image restricts to zero on any open missing the input support. -/
theorem pushforward_restrict_isZero_of_isSupportedOn
    (U V : Opens X.carrier) (K : moduleDerivedOnOpen X U) (T : Set U)
    (hK : IsSupportedOn K T) (hTV : Disjoint (Subtype.val '' T) (V : Set X)) :
    Limits.IsZero ((moduleRestrictionToOpenDerived X V).obj
      ((modulePushforwardFromOpenDerived U).obj K)) := by
  let W := preimageOpen (X.ofRestrict U.isOpenEmbedding) V
  have hTW : Disjoint T (W : Set (X.restrict U.isOpenEmbedding)) := by
    apply Set.disjoint_left.mpr
    intro x hx hxW
    exact Set.disjoint_left.mp hTV ⟨x, hx, rfl⟩ hxW
  have hz := restrict_isZero_of_isSupportedOn K T hK W hTW
  exact ((moduleDerivedPushforward
    (restrictedMorphismToOpen (X.ofRestrict U.isOpenEmbedding) V)).map_isZero hz).of_iso
      ((OpenSubspace.BaseChange.derivedOpenBaseChangeIso U V).app K)

end AlgebraicGeometry.RingedSpace.ModuleDerived

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero

variable {X : RingedSpace.{u}}

/-- The mate defining the specified comparison is the inverse open-pushforward counit.
This identifies the map itself on `U`, rather than only its source and target. -/
theorem derivedToPushforward_restrict_unit
    (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : moduleDerivedOnOpen X U) :
    (derivedAdjunction X U).unit.app F ≫
        (moduleRestrictionToOpenDerived X U).map ((derivedToPushforward X U).app F) =
      (OpenSubspace.Pushforward.derivedCounitIso X U).inv.app F := by
  change (derivedAdjunction X U).homEquiv _ _
    (((derivedAdjunction X U).homEquiv _ _).symm _) = _
  exact Equiv.apply_symm_apply _ _

/-- After the explicit extension-restriction unit identifies `j^*j_!F` with `F`,
the specified comparison is the inverse counit `F ⟶ j^*Rj_*F`. -/
theorem derivedToPushforward_restrict_eq
    (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : moduleDerivedOnOpen X U) :
    (moduleRestrictionToOpenDerived X U).map ((derivedToPushforward X U).app F) =
      (derivedUnitIso X U).inv.app F ≫
        (OpenSubspace.Pushforward.derivedCounitIso X U).inv.app F := by
  rw [← derivedToPushforward_restrict_unit U F]
  exact ((derivedUnitIso X U).inv_hom_id_app_assoc F _).symm

/-- The specified comparison is invertible after restriction to the original open,
without any support or closedness assumption. -/
theorem derivedToPushforward_restrict_isIso
    (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (F : moduleDerivedOnOpen X U) :
    IsIso ((moduleRestrictionToOpenDerived X U).map ((derivedToPushforward X U).app F)) := by
  rw [derivedToPushforward_restrict_eq U F]
  exact (((derivedUnitIso X U).app F).symm ≪≫
    ((OpenSubspace.Pushforward.derivedCounitIso X U).app F).symm).isIso_hom

/-- Extension by zero sends cohomological support in `U` to the same ambient subset. -/
theorem derived_isSupportedOn
    (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (T : Set X) (F : moduleDerivedOnOpen X U)
    (hF : ModuleDerived.IsSupportedOn F (Subtype.val ⁻¹' T)) :
    ModuleDerived.IsSupportedOn ((moduleExtensionByZeroFromOpenDerived X U).obj F) T := by
  have hModule (M : openSubspaceModuleCategory X U)
      (hM : moduleSupportedOn (Subtype.val ⁻¹' T) M) :
      moduleSupportedOn T ((moduleExtensionByZeroFromOpen X U).obj M) := by
    intro x hx
    by_cases hxU : x ∈ U
    · have hres := SheafOfModules.supportedOn.of_iso (unitIso X U M)
        (Subtype.val ⁻¹' T) hM
      exact hres ((OpenSubspace.Restriction.mem_support_restriction_iff U _ ⟨x, hxU⟩).mpr hx)
    · have hz := stalk_isZero_of_not_mem X U M hxU
      have ha := (forget₂ (ModuleCat (X.ringCatSheaf.presheaf.stalk x))
        AddCommGrpCat.{u}).map_isZero hz
      exact False.elim ((SheafOfModules.mem_support_iff _ x).mp hx ha)
  let J := moduleExtensionByZeroFromOpen X U
  letI := preservesFiniteLimits X U
  letI := preservesFiniteColimits X U
  apply (ModuleDerived.isSupportedOn_iff _ T).mpr
  intro q
  exact (moduleSupportedOn T).prop_of_iso
    ((Functor.MapDerivedCategory.homologyFunctorIso J q).app F).symm
    (hModule _ ((ModuleDerived.isSupportedOn_iff F _).mp hF q))

/-- The canonical comparison from derived extension by zero to derived open pushforward is an
isomorphism when the input is supported on the inverse image of a closed subset contained in the
open subspace. -/
theorem derivedToPushforward_app_isIso_of_isSupportedOn
    (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    {T : Set X} (hT_closed : IsClosed T) (hTU : T ⊆ U)
    (F : moduleDerivedOnOpen X U)
    (hF : ModuleDerived.IsSupportedOn F (Subtype.val ⁻¹' T)) :
    IsIso ((derivedToPushforward X U).app F) := by
  let V : Opens X.carrier := ⟨Tᶜ, hT_closed.isOpen_compl⟩
  let cover : Bool → Opens X.carrier := fun b ↦ if b then U else V
  have hcover : IsOpenCover cover := by
    apply IsOpenCover.mk
    apply top_unique
    intro x _
    rw [Opens.mem_iSup]
    by_cases hx : x ∈ T
    · exact ⟨true, hTU hx⟩
    · exact ⟨false, hx⟩
  apply ModuleDerived.isIso_of_restrict_isIso cover hcover
  intro b
  cases b
  · have hTV : Disjoint T (V : Set X) :=
      Set.disjoint_left.mpr (fun _ hx hxV ↦ hxV hx)
    have hleft := ModuleDerived.restrict_isZero_of_isSupportedOn
      _ T (derived_isSupportedOn U T F hF) V hTV
    have hright := ModuleDerived.pushforward_restrict_isZero_of_isSupportedOn U V F
      (Subtype.val ⁻¹' T) hF (by
        apply Set.disjoint_left.mpr
        rintro x ⟨y, hy, rfl⟩ hx
        exact hx hy)
    exact Limits.IsZero.isIso hleft hright _
  · exact derivedToPushforward_restrict_isIso U F

/-- Derived extension by zero and derived open pushforward are isomorphic when the input is
supported on the inverse image of a closed subset contained in the open subspace. -/
theorem isIsomorphic_derivedExtensionByZero_pushforward_of_isSupportedOn
    (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    {T : Set X} (hT_closed : IsClosed T) (hTU : T ⊆ U)
    (F : moduleDerivedOnOpen X U)
    (hF : ModuleDerived.IsSupportedOn F (Subtype.val ⁻¹' T)) :
    IsIsomorphic ((moduleExtensionByZeroFromOpenDerived X U).obj F)
      ((modulePushforwardFromOpenDerived U).obj F) := by
  letI := derivedToPushforward_app_isIso_of_isSupportedOn U hT_closed hTU F hF
  exact ⟨asIso ((derivedToPushforward X U).app F)⟩

end AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero
